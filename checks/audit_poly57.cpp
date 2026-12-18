// Full binary multiplication of lengths 5 and 7. Exclude 17 products.
// A second implementation. Work on the original 35-bit products, using
// adjacent antidiagonal differences only to index quotient directions.
// c++ -std=c++17 -O3 checks/audit_poly57.cpp -o /tmp/verify57 && /tmp/verify57
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
using Matrix = std::uint64_t;
using Key = std::uint32_t;
using Id = std::uint16_t;
constexpr Key sizeQ = 1u << 24;
void require(bool test) {
    if (!test) {
        std::cerr << "Consistency check failed or candidate span found\n";
        std::exit(1);
    }
}
struct Basis {
    Matrix row[35]{};
    int rank = 0;
    Matrix residue(Matrix x) const {
        for (int j = 34; j >= 0; --j)
            if ((x >> j) & 1)
                x ^= row[j];
        return x;
    }
    void add(Matrix x) {
        while (x) {
            int j = 63 - __builtin_clzll(x);
            if (!row[j]) {
                row[j] = x;
                ++rank;
                break;
            }
            x ^= row[j];
        }
    }
} anchors;
Key defect(Matrix t) {
    Key result = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 6; ++j)
            result |= Key(((t >> (7 * i + j + 1)) ^ (t >> (7 * i + j + 7))) & 1) << (6 * i + j);
    return result;
}

struct Product {
    Key key;
    Matrix value;
};
std::vector<Product> products(1);
std::vector<Id> first(sizeQ), multiple;
int count;
std::vector<Key> offsets(sizeQ + 1);
std::vector<Id> smaller;
std::vector<Id> directions;
std::vector<bool> heavy(sizeQ);
std::uint64_t visits[7][18]{};

void include(Basis &b, Key d) {
    for (int j = first[d]; j && products[j].key == d; ++j)
        b.add(products[j].value);
}
void setup() {
    for (Matrix x = 1; x < 32; x++)
        for (Matrix y = 1; y < 128; y++) {
            Matrix t = 0;
            for (int i = 0; i < 5; i++)
                if ((x >> i) & 1)
                    t |= y << (7 * i);
            if (!defect(t))
                anchors.add(t);
            else
                products.push_back({defect(t), t});
        }
    require(anchors.rank == 3);
    count = int(products.size()) - 1;
    require(count == 3934);
    std::sort(products.begin() + 1, products.end(), [](auto x, auto y) { return x.key < y.key; });
    products.push_back({});
    for (int i = count; i >= 1; --i)
        first[products[i].key] = i;
    for (int i = 1; i <= count; ++i) {
        Key x = products[i].key;
        if (i == first[x]) {
            directions.push_back(i);
            Basis b = anchors;
            include(b, x);
            require(b.rank >= 4 && b.rank <= 6);
            if (b.rank >= 5) {
                multiple.push_back(i);
                heavy[x] = true;
            }
        }
    }
    require(directions.size() == 3685 && multiple.size() == 12);
    // Keep every actual product, even when two differ by an anchor.
    for (int i = 1; i <= count; ++i)
        for (int j = i + 1; j <= count; ++j)
            ++offsets[products[i].key ^ products[j].key];
    for (Key x = 1; x <= sizeQ; ++x)
        offsets[x] += offsets[x - 1];
    smaller.resize(offsets.back());
    for (int i = 1; i <= count; ++i)
        for (int j = i + 1; j <= count; ++j)
            smaller[--offsets[products[i].key ^ products[j].key]] = i;
}

struct Counters {
    int frequency[4096]{};
    Id pass[4096]{};
} scratch[6];

// The least product index outside U in a qualifying coset must have
// at least need-1 greater partners with difference projecting into U.
void extend(std::array<Key, 64> &U, int h, const Basis &b) {
    require(b.rank < 17);
    ++visits[h][b.rank];
    if (h == 6)
        return;
    const int n = 1 << h, bins = (1 << (6 - h)) - 1, need = (17 - b.rank + bins - 1) / bins;
    auto &s = scratch[h];
    int num = 0;
    if (need <= 1) {
        for (int i : directions)
            s.pass[num++] = i;
    } else {
        std::fill_n(s.frequency, count + 1, 0);
        for (int i = 0; i < n; ++i) {
            Key x = U[i];
            for (Key j = offsets[x]; j < offsets[x + 1]; ++j) {
                Id z = smaller[j];
                if (++s.frequency[z] == need - 1)
                    s.pass[num++] = z;
            }
        }
    }
    for (int i = 0; i < num; ++i) {
        int j = s.pass[i];
        Key x = products[j].key;
        if (j != first[x])
            continue;
        bool leader = true;
        for (int k = 0; k < n; ++k) {
            Key d = U[k] ^ x;
            if (!d || (first[d] && first[d] < j)) {
                leader = false;
                break;
            }
            U[k + n] = d;
        }
        if (!leader)
            continue;
        Basis next = b;
        for (int k = n; k < 2 * n; ++k)
            include(next, U[k]);
        if (next.rank - b.rank >= need)
            extend(U, h + 1, next);
    }
}
void begin(Key a, Key b, Key c) {
    require(a && b && c && a != b && b != c && a != c && (a ^ b ^ c));
    std::array<Key, 64> U{0, a, b, a ^ b, c, c ^ a, c ^ b, c ^ a ^ b};
    Basis s = anchors;
    for (int j = 1; j < 8; ++j)
        include(s, U[j]);
    require(s.rank >= 7);
    extend(U, 3, s);
}
void repeats() {
    // Every represented binary line has rank <=5 modulo the anchors
    // if it contains two multiple points. This suffices for the case
    // of at least four repeated projections in a basis of lifts.
    int starts = 0;
    for (int x : multiple)
        for (int y : multiple)
            if (x < y) {
                Key a = products[x].key, b = products[y].key;
                Basis s = anchors;
                for (Key d : {a, b, a ^ b})
                    include(s, d);
                require(s.rank <= 8);
                for (int z : multiple)
                    if (y < z && (a ^ b) != products[z].key) {
                        begin(a, b, products[z].key);
                        ++starts;
                    }
            }
    std::cout << "Independent triples of multiple points: " << starts << std::endl;
}
void four() {
    // Enumerate the first three of four strictly increasing directions
    // via two equal pair sums. Differences in A cannot affect independence.
    struct Pair {
        Key sum;
        Id a, b;
    };
    std::vector<Pair> pairs;
    for (Id i : directions)
        for (Id j : directions)
            if (i < j)
                pairs.push_back({products[i].key ^ products[j].key, i, j});
    std::sort(pairs.begin(), pairs.end(), [](auto p, auto q) { return p.sum < q.sum; });
    long long starts = 0;
    for (std::size_t lo = 0, hi; lo < pairs.size(); lo = hi) {
        hi = lo + 1;
        while (hi < pairs.size() && pairs[hi].sum == pairs[lo].sum)
            ++hi;
        for (auto i = lo; i < hi; ++i)
            for (auto j = lo; j < hi; ++j) {
                if (pairs[i].b >= pairs[j].a)
                    continue;
                auto a = products[pairs[i].a], b = products[pairs[i].b];
                auto c = products[pairs[j].a], d = products[pairs[j].b];
                if (!heavy[a.key] && !heavy[b.key] && !heavy[c.key] && !heavy[d.key] &&
                    !anchors.residue(a.value ^ b.value ^ c.value ^ d.value))
                    continue;
                begin(a.key, b.key, c.key);
                ++starts;
            }
    }
    std::cout << "Four-point starts: " << starts << std::endl;
}
void report() {
    for (int h = 3; h <= 6; ++h) {
        std::cout << "Dimension " << h;
        for (int c = 0; c <= 14; c++)
            if (visits[h][c + 3])
                std::cout << "  c=" << c << " count " << visits[h][c + 3];
        std::cout << std::endl;
    }
}
} // namespace
int main() {
    setup();
    repeats();
    report();
    four();
    report();
    std::cout << "Excluded all ranks through 17 for five by seven.\n";
}
