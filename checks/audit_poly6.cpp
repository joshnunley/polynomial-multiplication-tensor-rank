// Standalone second check for the full six-coefficient binary product.
// Set -DLEFT_SIZE=4 for the four-by-eight case.
// No compiler inputs, displacement coordinates, graph filter or search library.
// c++ -O3 -std=c++17 checks/audit_poly6.cpp -o /tmp/check6 && /tmp/check6
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>

namespace {
#ifndef LEFT_SIZE
#define LEFT_SIZE 6
#endif
constexpr int a_size = LEFT_SIZE, b_size = 12 - LEFT_SIZE;
static_assert(a_size == 4 || a_size == 6);
using Word = std::uint64_t;
struct Basis {
    Word pivot[36]{};
    int rank = 0;
    Word reduce(Word x) const {
        for (int i = 35; i >= 0; --i)
            if ((x >> i) & 1)
                x ^= pivot[i];
        return x;
    }
    void add(Word x) {
        while (x) {
            int i = 63 - __builtin_clzll(x);
            if (pivot[i])
                x ^= pivot[i];
            else {
                pivot[i] = x;
                ++rank;
                return;
            }
        }
    }
};

Basis target, fixed_space;
std::vector<Word> products, residues;
std::map<Word, std::vector<Word>> over;
std::array<std::uint64_t, 20> visits[6]{};

void require(bool p) {
    if (!p) {
        std::cerr << "Check failed.\n";
        std::exit(2);
    }
}

// Reduce in the order of insertion. Each later row is zero at every earlier pivot.
struct Quotient {
    Word row[5]{};
    int col[5]{};
    int size = 0;
    Word operator()(Word x) const {
        for (int j = 0; j < size; ++j)
            x ^= row[j] * ((x >> col[j]) & 1);
        return x;
    }
    void adjoin(Word x) {
        x = (*this)(x);
        require(x != 0 && size < 5);
        row[size] = x;
        col[size] = 63 - __builtin_clzll(x);
        ++size;
    }
};

// Assign every actual product to its coset. Hash collisions are resolved
// by comparing the entire 36-bit key. No rank-one candidates are pruned.
struct Bins {
    static constexpr int modulus = 8192;
    struct Cell {
        Word key;
        int n, head;
    };
    Cell slot[modulus]{};
    int previous[4096], used[4096], count = 0;
    void add(Word key, int i) {
        if (!key)
            return;
        int j = (key * 0x9e3779b97f4a7c15ULL) >> (64 - 13);
        while (slot[j].key && slot[j].key != key)
            j = (j + 1) % modulus;
        Cell &c = slot[j];
        if (!c.key) {
            used[count++] = j;
            c = {key, 0, -1};
        }
        previous[i] = c.head;
        c.head = i;
        ++c.n;
    }
} bins[5];

void extend(const Quotient &q, const Basis &span) {
    const int h = q.size;
    ++visits[h][span.rank];
    if (span.rank >= 16) {
        std::cout << "Candidate found, no exclusion.\n";
        std::exit(1);
    }
    if (h == 5)
        return;
    const int classes = (1 << (5 - h)) - 1;
    const int need = (16 - span.rank + classes - 1) / classes;
    Bins &b = bins[h];
    require(b.count == 0);
    for (int i = 0; i < int(products.size()); ++i)
        b.add(q(residues[i]), i);
    while (b.count) {
        const auto c = b.slot[b.used[--b.count]];
        b.slot[b.used[b.count]].key = 0;
        if (c.n < need)
            continue;
        Basis enlarged = span;
        for (int j = c.head; j != -1; j = b.previous[j])
            enlarged.add(products[j]);
        if (enlarged.rank < span.rank + need)
            continue;
        Quotient next = q;
        next.adjoin(c.key);
        extend(next, enlarged);
    }
}

void start2() {
    std::vector<Word> keys;
    for (const auto &item : over)
        keys.push_back(item.first);
    for (Word a : keys)
        for (Word b : keys)
            if (a < b) {
                auto pos = over.find(a ^ b);
                if (pos != over.end() && (a ^ b) < b)
                    continue;
                Basis span = fixed_space;
                for (Word c : {a, b, a ^ b}) {
                    auto it = over.find(c);
                    if (it != over.end())
                        for (Word p : it->second)
                            span.add(p);
                }
                if (span.rank < 6)
                    continue;
                Quotient q;
                q.adjoin(a);
                q.adjoin(b);
                extend(q, span);
            }
}

// With no eligible two-dimensional start, all projections are distinct
// and any independent four products summing into H give a 3-space start.
// Sort all pairs by the residue of the sum and try equal keys.
void start3() {
    struct Pair {
        Word key;
        int i, j;
    };
    std::vector<Pair> pairs;
    for (int i = 0; i < int(products.size()); ++i) {
        if (over.at(residues[i]).size() != 1)
            continue;
        for (int j = i + 1; j < int(products.size()); ++j)
            if (over.at(residues[j]).size() == 1)
                pairs.push_back({residues[i] ^ residues[j], i, j});
    }
    std::sort(pairs.begin(), pairs.end(), [](auto x, auto y) { return x.key < y.key; });
    for (std::size_t low = 0, high; low < pairs.size(); low = high) {
        high = low + 1;
        while (high < pairs.size() && pairs[high].key == pairs[low].key)
            ++high;
        if (high == low + 1)
            continue;
        for (auto i = low; i < high; ++i)
            for (auto j = low; j < high; ++j) {
                auto a = pairs[i], b = pairs[j];
                if (a.j >= b.i)
                    continue;
                Basis span = fixed_space;
                for (int t : {a.i, a.j, b.i, b.j})
                    span.add(products[t]);
                if (span.rank != 7)
                    continue;
                // If any pair sum is also represented, one of the two
                // complementary triples has rank three modulo the fixed space.
                Word x = residues[a.i], y = residues[a.j], z = residues[b.i];
                if (over.count(x ^ y) || over.count(x ^ z) || over.count(y ^ z))
                    continue;
                Quotient q;
                q.adjoin(x);
                q.adjoin(y);
                q.adjoin(z);
                extend(q, span);
            }
    }
}

void report() {
    for (int h = 2; h <= 5; ++h) {
        std::cout << "Dimension " << h;
        for (int r = 0; r <= 16; r++)
            if (visits[h][r])
                std::cout << "   rank " << r << ": " << visits[h][r];
        std::cout << std::endl;
    }
}
} // namespace

int main() {
    for (int d = 0; d < 11; ++d) {
        Word slice = 0;
        for (int i = 0; i < a_size; ++i)
            for (int j = 0; j < b_size; ++j)
                if (i + j == d)
                    slice |= Word(1) << (b_size * i + j);
        target.add(slice);
    }
    std::vector<Word> outside;
    for (int x = 1; x < (1 << a_size); ++x)
        for (int y = 1; y < (1 << b_size); ++y) {
            Word p = 0;
            for (int i = 0; i < a_size; ++i)
                if ((x >> i) & 1)
                    p |= Word(y) << (b_size * i);
            if (!target.reduce(p))
                fixed_space.add(p);
            else
                outside.push_back(p);
        }
    require(target.rank == 11 && fixed_space.rank == 3);
    std::set<Word> seen;
    for (Word p : outside)
        if (seen.insert(fixed_space.reduce(p)).second) {
            products.push_back(p);
            Word d = target.reduce(p);
            residues.push_back(d);
            over[d].push_back(p);
        }
    if (a_size == 6)
        require(products.size() == 3780 && over.size() == 3765);
    else
        require(products.size() == 3420 && over.size() == 3405);
    std::cout << a_size << " by " << b_size << std::endl;
    std::cout << products.size() << " distinct classes above the three fixed matrices\n";
    start2();
    report();
    start3();
    report();
    std::cout << "Excluded all ranks through 16.\n";
}
