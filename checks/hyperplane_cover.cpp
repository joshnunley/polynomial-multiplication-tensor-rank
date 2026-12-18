// Reconstruct the catalogue of 16-spaces for the three hyperplane cuts.
// C++17. No input files. Diagnostics on stderr, sorted keys on stdout.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;

namespace {
using V = uint32_t;
constexpr int sizeD = 1 << 17;
void require(bool ok) { if (!ok) { cerr << "failed invariant\n"; exit(2); } }

struct Basis {
    V b[28] = {};
    int n = 0;
    bool add(V x) {
        while (x) {
            int i = __builtin_ctz(x);
            if (!b[i]) { b[i] = x; ++n; return true; }
            x ^= b[i];
        }
        return false;
    }
    bool outside(V x) const {
        while (x) {
            int i = __builtin_ctz(x);
            if (!b[i]) return true;
            x ^= b[i];
        }
        return false;
    }
    V reduce(V x) const {
        for (int i = 0; i < 28; ++i) if ((x >> i) & 1) x ^= b[i];
        return x;
    }
    V project(V x) const {
        x = reduce(x);
        V d = 0;
        for (int i = 27; i >= 0; --i) if (!b[i]) d = 2*d + ((x >> i) & 1);
        return d;
    }
};
struct Fiber {
    vector<V> ids, rows, indices;
    int count = 0;
};
Fiber at[sizeD];
vector<V> points;
vector<pair<V,V>> pairsBySum[sizeD];
struct Pair {uint16_t i,j; V diff;};
vector<Pair> edges[sizeD];
vector<V> position, representative;
long long visited[6] = {}, qualified[6] = {}, cubes = 0;
int target, cut;
set<array<V,5>> answers;

V atom(V id) {
    V x = 0;
    for (int i = 0; i < 4; ++i) if (id >> (7+i) & 1) x |= (id & 127) << (7*i);
    return x;
}
// Delete the lowest set bit of q, correcting the other monomials at that bit.
void setup(int q) {
    cut = q;
    V h[11] = {};
    int p = __builtin_ctz(q), row = 0;
    for (int i = 0; i < 5; ++i) if (i != p) {
        for (int j = 0; j < 7; ++j) {
            V x = V(1) << (7*row+j);
            h[i+j] ^= x;
            if (q >> i & 1) h[p+j] ^= x;
        }
        ++row;
    }
    Basis H, A;
    for (V x : h) H.add(x);
    require(H.n == 11);
    for (V a = 1; a <= 15; ++a)
        for (V b = 1; b <= 127; ++b) {
            V id = 128*a+b;
            V d = H.project(atom(id));
            at[d].ids.push_back(id);
            if (!d) A.add(atom(id));
        }
    target = 16 - A.n;
    require(target == 12 || target == 13);
    // Keep all original ids for output, but count a residue mod A only once.
    for (V d = 1; d < sizeD; ++d) if (!at[d].ids.empty()) {
        auto &f = at[d];
        for (auto id : f.ids) {
            V x = A.reduce(atom(id));
            if (find(f.rows.begin(),f.rows.end(),x)==f.rows.end()) f.rows.push_back(x);
        }
        for (V x : f.rows) {
            V i = V(position.size());
            require(i < 2048);
            for (V j=0; j<i; ++j) {
                V e = position[j];
                edges[d^e].push_back({uint16_t(i),uint16_t(j),x ^ representative[j]});
            }
            position.push_back(d);
            representative.push_back(x);
            f.indices.push_back(i);
        }
        f.count = int(f.rows.size());
        for (auto e : points) pairsBySum[d^e].emplace_back(d,e);
        points.push_back(d);
    }
}

struct Flat {
    // All members of the current defect subspace.
    int size = 1;
    V key[32] = {};
    void extend(V a) {
        for (int j = 0; j < size; ++j) key[size+j] = key[j]^a;
        size *= 2;
    }
    void record() const {
        // Lexicographically first product basis modulo H.
        vector<pair<V,V>> ps;
        for (int j = 1; j < 32; ++j)
            for (V id : at[key[j]].ids) ps.emplace_back(id,key[j]);
        sort(ps.begin(),ps.end());
        array<V,5> out{};
        Basis span;
        for (auto [id,d] : ps) if (span.add(d)) {
            require(span.n <= 5);
            out[span.n-1] = id;
        }
        require(span.n == 5);
        answers.insert(out);
    }
};

// If a coset gains g dimensions, it has at least g rows with
// at least g-1 partners in distinct classes modulo the current span.
struct Scratch {
    int score[2048] = {};
    V touched[2048];
    bool visited[2048] = {};
    int n = 0;
    void add(V i) {
        if (!score[i]++) touched[n++] = i;
    }
} space[5];

void visit(const Flat &f, int h) {
    ++visited[h];
    Basis span;
    for (int j = 1; j < f.size; ++j)
        for (V x : at[f.key[j]].rows) span.add(x);
    int c = span.n;
    const int lower[] = {0,0,3,5,8,target};
    if (c < lower[h]) return;
    ++qualified[h];
    if (h == 5) { f.record(); return; }
    // The remaining rank is subadditive across the nonzero cosets.
    int bins = (1 << (5-h))-1;
    int need = (target-c+bins-1)/bins;
    auto try_point = [&](V d) {
        // Visit this coset only at its least occupied point. Skip the zero coset.
        for (int i = 1; i < f.size; ++i) {
            V e = d^f.key[i];
            if (e == 0 || (e < d && at[e].count)) return;
        }
        auto z = f;
        z.extend(d);
        visit(z,h+1);
    };
    if (need <= 1) {
        for (V d : points) try_point(d);
        return;
    }
    auto &s = space[h];
    // A pair above the zero coset never scores, since both rows
    // are already in span. Pairs of distinct rows over one defect
    // do count, via edges[0].
    for (int j = 0; j < f.size; ++j)
        for (auto [a,b,x] : edges[f.key[j]])
            if (span.outside(x)) { s.add(a); s.add(b); }
    for (int j = 0; j < s.n; ++j) {
        V i = s.touched[j];
        if (s.score[i] < need-1 || s.visited[i]) continue;
        int n = 0;
        for (int k = 0; k < f.size; ++k)
            for (V t : at[position[i]^f.key[k]].indices) {
                if (s.score[t]) s.visited[t] = true;
                n += s.score[t] >= need-1;
            }
        if (n >= need) {
            auto z = f;
            z.extend(position[i]);
            visit(z,h+1);
        }
    }
    while (s.n) {
        V i = s.touched[--s.n];
        s.score[i] = 0;
        s.visited[i] = false;
    }
}

void dense_lines() {
    for (V a : points) for (V b : points) if (a < b) {
        V c = a^b;
        if (at[c].count && c < b) continue;
        if (at[a].count+at[b].count+at[c].count < 3) continue;
        Flat f;
        f.extend(a); f.extend(b);
        visit(f,2);
    }
}

void affine_cubes() {
    // Two parallel affine squares give a cube. Pick the smallest two
    // nonzero differences d,e in their common plane of directions.
    for (V d = 1; d < sizeD; ++d) {
        map<V,vector<V>> squares;
        const auto &pairs = pairsBySum[d];
        for (size_t i = 0; i < pairs.size(); ++i)
            for (size_t j = 0; j < i; ++j) {
                auto [a,b] = pairs[i];
                V c = pairs[j].first;
                V e = min(c^a,c^b);
                if (d >= e) continue;
                // Discard the direction plane itself.
                if (!a || a==d || a==e || a==(d^e)) continue;
                for (V t : squares[e]) {
                    // Use only the split with d,e the least two nonzero
                    // vectors in the three-dimensional direction space.
                    V z = t^a;
                    if (min({z,z^d,z^e,z^d^e}) <= e) continue;
                    ++cubes;
                    Flat f;
                    f.extend(d); f.extend(e); f.extend(a); f.extend(t);
                    visit(f,4);
                }
                squares[e].push_back(a);
            }
    }
}
}

int main(int argc,char**argv) {
    require(argc==2);
    string s=argv[1];
    require(s=="3" || s=="4" || s=="9");
    setup(stoi(s));
    dense_lines();
    cerr << "line spaces=" << answers.size() << endl;
    affine_cubes();
    for (auto a : answers) {
        cout << cut;
        for (auto x : a) cout << ' ' << x;
        cout << '\n';
    }
    for (int h=2; h<=5; ++h) cerr << " h" << h << "=" << qualified[h] << "/" << visited[h];
    cerr << " cubes=" << cubes << " q=" << cut << " spaces=" << answers.size() << '\n';
}
