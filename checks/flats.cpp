// Evaluate the binary product-span criterion in the paper for either input
// split and for the three hyperplanes. All arithmetic is over F_2.
// c++ -std=c++17 -O3 checks/flats.cpp -o flats
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <initializer_list>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
using Key = std::uint32_t;
using Id = std::uint16_t;
using namespace std;

void require(bool ok) {
    if (!ok) { cerr << "invalid input, failed invariant or unexpected cover\n"; exit(2); }
}

struct Basis {
    Word pivot[36]{};
    int rank = 0;
    bool add(Word x) {
        while (x) {
            int i = 63 - __builtin_clzll(x);
            if (!pivot[i]) { pivot[i] = x; ++rank; return true; }
            x ^= pivot[i];
        }
        return false;
    }
    Word reduce(Word x) const {
        for (int i = 35; i >= 0; --i) if ((x >> i) & 1) x ^= pivot[i];
        return x;
    }
    Key project(Word x, int bits) const {
        x = reduce(x);
        Key out = 0;
        for (int i = bits-1; i >= 0; --i) if (!pivot[i]) out = 2*out + ((x >> i) & 1);
        return out;
    }
};

struct Product { Key key; Word value; Id id; };
struct Pair { Id i, j; };
vector<Product> atoms(1);
vector<Id> first;
vector<Key> offsets;
vector<Id> partners;
vector<Pair> pairs;
int cut, goal, k, count;
uint64_t visits[7][18]{};
set<array<Id,5>> answers;
// At depth h, U[0..2^h) contains the whole current flat, including 0.
// A recursive call changes only the suffix, leaving this prefix intact.
Key U[64]{};

// Original coefficient maps (a,b), possibly restricted to ker(cut) on the left.
void setup(int a, int b, int cost, int q) {
    cut = q;
    k = cost - 11;
    int rows = a - (q != 0), drop = q ? __builtin_ctz(q) : -1;
    Word slice[11]{};
    int r = 0;
    for (int i = 0; i < a; ++i) if (i != drop) {
        for (int j = 0; j < b; ++j) {
            Word x = Word(1) << (r*b+j);
            slice[i+j] ^= x;
            if ((q >> i) & 1) slice[drop+j] ^= x;
        }
        ++r;
    }
    Basis H, A;
    for (Word x : slice) H.add(x);
    require(H.rank == 11);
    Key size = Key(1) << (rows*b-H.rank);
    vector<Product> all;
    for (int x = 1; x < (1<<rows); ++x) for (int y = 1; y < (1<<b); ++y) {
        Word z = 0;
        for (int i = 0; i < rows; ++i) if ((x>>i)&1) z |= Word(y) << (b*i);
        Key t = H.project(z,rows*b);
        if (!t) A.add(z);
        else all.push_back({t,z,Id((x<<b)|y)});
    }
    goal = cost - A.rank;
    require(A.rank == (q == 3 ? 4 : 3));
    // ProductSums.starts with r = 4. If there are d distinct keys,
    // their triples force two disjoint pairs with the same sum.
    int d = goal-3;
    require(d*(d-1)*(d-2)/6 > ((1<<k)-d)*(d/3));
    for (auto &p : all) p.value = A.reduce(p.value);
    sort(all.begin(), all.end(), [](auto x, auto y) {
        if (x.key != y.key) return x.key < y.key;
        if (x.value != y.value) return x.value < y.value;
        return x.id < y.id;
    });
    // Equal lifts modulo A also have equal keys. Keep the least ID.
    for (auto p : all) if (p.value != atoms.back().value) atoms.push_back(p);
    count = int(atoms.size())-1;
    require(atoms.size() <= 4096);
    atoms.push_back({});
    first.resize(size);
    for (int i = count; i >= 1; --i) first[atoms[i].key] = i;
    // Bucket all unordered pairs by the sum of their keys. Counting
    // and writing backwards puts bucket t in [offsets[t],offsets[t+1]).
    offsets.resize(size+1);
    for (int i = 1; i <= count; ++i) for (int j = i+1; j <= count; ++j)
        ++offsets[atoms[i].key ^ atoms[j].key];
    for (Key t = 1; t <= size; ++t) offsets[t] += offsets[t-1];
    pairs.resize(offsets.back());
    for (int i = 1; i <= count; ++i) for (int j = i+1; j <= count; ++j)
        pairs[--offsets[atoms[i].key ^ atoms[j].key]] = {Id(i),Id(j)};
    // The sum of two classes in one coset projects into U. If this
    // sum is a product class, it is already in B(U), so the two classes
    // cannot both be in a basis modulo B(U).
    // Put all possible partners of coset leaders first in each bucket.
    // Keep the entire bucket for the initial collision search.
    partners.resize(size);
    for (Key t = 0; t < size; ++t) {
        Key m = offsets[t];
        for (Key j = offsets[t]; j < offsets[t+1]; ++j) {
            auto [x,y] = pairs[j];
            if (first[atoms[x].key] != x) continue;
            Word z = atoms[x].value ^ atoms[y].value;
            bool present = false;
            for (int i = first[t]; i && atoms[i].key == t; ++i)
                if (atoms[i].value == z) { present = true; break; }
            if (!present) swap(pairs[m++],pairs[j]);
        }
        require(m - offsets[t] < 65536);
        partners[t] = m - offsets[t];
    }
    cerr << "a=" << a << " b=" << b << " cut=" << q << " products=" << all.size()
         << " classes=" << count << " target=" << goal << '\n';
}

void include(Basis &B, Key x) {
    for (int i = first[x]; i && atoms[i].key == x; ++i) B.add(atoms[i].value);
}

void record(int h) {
    require(cut && h == 5);  // A direct hit would refute the claimed exclusion.
    vector<pair<Id,Key>> ids;
    for (int j = 1; j < 32; ++j) {
        Key x = U[j];
        for (int i = first[x]; i && atoms[i].key == x; ++i) ids.emplace_back(atoms[i].id,x);
    }
    sort(ids.begin(),ids.end());
    Basis B;
    array<Id,5> key{};
    for (auto [id,x] : ids) if (B.add(x)) key[B.rank-1] = id;
    require(B.rank == 5);
    answers.insert(key);
}

// The first class in a qualifying coset extends to a basis of the gain.
// Each of the other basis classes is a later partner whose sum with
// the first lies outside B(U). The count is only a necessary test.
// include() always computes the actual rank from the full coset.
void extend(int h, const Basis &B) {
    ++visits[h][B.rank];
    if (B.rank >= goal) { require(B.rank == goal); record(h); return; }
    if (h == k) return;
    int n = 1 << h, bins = (1 << (k-h))-1, need = (goal-B.rank+bins-1)/bins;
    Id pass[4096], freq[4096];
    int num = 0;
    if (need == 1) {
        for (int i = 1; i <= count; ++i) pass[num++] = i;
    } else {
        fill_n(freq,count+1,0);
        for (int i = 0; i < n; ++i) {
            Key t = U[i];
            for (Key j = offsets[t]; j < offsets[t]+partners[t]; ++j) {
                Id a = pairs[j].i;
                if (++freq[a] == need-1) pass[num++] = a;
            }
        }
    }
    for (int j = 0; j < num; ++j) {
        Id a = pass[j];
        Key x = atoms[a].key;
        if (a != first[x]) continue;
        bool leader = true;
        for (int i = 0; i < n; ++i) {
            Key t = x ^ U[i];
            if (!t || (first[t] && first[t] < a)) { leader = false; break; }
            U[n+i] = t;
        }
        if (!leader) continue;
        Basis next = B;
        for (int i = n; i < 2*n; ++i) include(next,U[i]);
        if (next.rank-B.rank >= need) extend(h+1,next);
    }
}

// Build a subspace from at most four keys. Its excess is c(U)-dim U.
void start(initializer_list<Key> keys, int excess) {
    int n = 1, h = 0;
    for (Key t : keys) {
        if (find(U,U+n,t) != U+n) continue;
        for (int j = 0; j < n; ++j) U[n+j] = t ^ U[j];
        n *= 2;
        ++h;
    }
    Basis B;
    for (int j = 1; j < n; ++j) include(B,U[j]);
    if (B.rank >= h + excess) extend(h,B);
}

void search() {
    // Four independent differences over at most four repeated keys.
    vector<Key> multi;
    for (int i = 1; i <= count; ++i)
        if (i == first[atoms[i].key] && atoms[i].key == atoms[i+1].key)
            multi.push_back(atoms[i].key);
    for (Key x : multi) for (Key y : multi) if (x <= y)
        for (Key z : multi) if (y <= z)
            for (Key w : multi) if (z <= w) {
                // Pad a shorter list of distinct keys by repeating only its last key.
                if ((x == y && y < z) || (y == z && z < w)) continue;
                start({x,y,z,w},4);
            }

    // Four distinct keys with zero xor. Only the first class over each
    // key is needed here, as start() always includes the full fibers.
    auto key = [](Id i) { return atoms[i].key; };
    auto rep = [&](Id i) { return i == first[key(i)]; };
    for (Key t = 1; t+1 < offsets.size(); ++t) {
        for (Key p = offsets[t]; p < offsets[t+1]; ++p) {
            auto [i,j] = pairs[p];
            if (!rep(i) || !rep(j)) continue;
            for (Key q = offsets[t]; q < offsets[t+1]; ++q) {
                auto [l,m] = pairs[q];
                if (j < l && rep(l) && rep(m)) start({key(i),key(j),key(l)},1);
            }
        }
    }
    for (int h = 1; h <= k; ++h) {
        cerr << "dim " << h;
        for (int j = 4; j <= goal; ++j) if (visits[h][j]) cerr << " rank " << j << "=" << visits[h][j];
        cerr << '\n';
    }
    if (cut) {
        for (auto key : answers) {
            cout << cut;
            for (Id id : key) cout << " " << id;
            cout << '\n';
        }
        cerr << "spaces=" << answers.size() << '\n';
    } else cerr << "Excluded through " << k+11 << " products.\n";
}
}

int main(int argc, char **argv) {
    require(argc == 2);
    string s = argv[1];
    if (s == "square") setup(6,6,16,0);
    else if (s == "rectangle") setup(5,7,17,0);
    else {
        require(s == "3" || s == "4" || s == "9");
        setup(5,7,16,stoi(s));
    }
    search();
}
