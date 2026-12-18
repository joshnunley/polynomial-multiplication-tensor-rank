// Read the independent product-space keys from flats.cpp or hyperplane_cover.cpp.
// Check projection minimality and lift every possible projected basis.
// No search headers or libraries. Requires C++17. See Section 7 of paper/paper.md.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

namespace {
long long spaces, bases, drops, lifts;
bool control;
int pivot, which[4], slices[11];

void require(bool ok) { if (!ok) { cerr << "bad key or invariant\n"; exit(2); } }

struct Echelon {
    int vec[28] = {}, coeff[28] = {};
    // Reduce x in the current basis. With label != 0, insert if new.
    int reduce(int x, int label = 0) {
        bool insert = label != 0;
        for (int j = 27; j >= 0; --j) if ((x >> j) & 1) {
            if (!vec[j]) {
                if (insert) { vec[j] = x; coeff[j] = label; }
                return -1;
            }
            x ^= vec[j]; label ^= coeff[j];
        }
        return label;
    }
};

int matrix(int id) {
    int m = 0;
    for (int i = 0; i < 4; ++i) if ((id >> (7+i)) & 1) m += (id % 128) << (7*i);
    return m;
}
vector<int> atoms;
int chosen[16];
int target[7], active[7], order[7], out[16];

// Assign just the bits used by column j that are still free. Over
// F2 a matrix of rank at most one has only one type of nonzero column.
void check(int depth, int used, int on, int common) {
    if (depth == 7) { ++lifts; return; }
    int j = order[depth], todo = active[j] & ~used;
    for (int s = todo; ; s = (s-1) & todo) {
        int col = target[j];
        for (int m = (on|s) & active[j]; m; m &= m-1)
            col ^= out[__builtin_ctz(m)];
        if (!common || !col || common == col)
            check(depth+1,used|todo,on|s,common|col);
        if (!s) break;
    }
}

void lift(Echelon &B) {
    ++bases;
    for (int &w : out) w = 0;
    for (int k = 0; k < 11; ++k) {
        int mask = B.reduce(slices[k]);
        require(mask >= 0);
        for (int i = 0; i < 16; ++i) if ((mask>>i)&1) out[i] |= 1<<k;
    }
    // Deleting a zero output vector gives a shorter projected formula.
    for (int x : out) if (!x) { ++drops; return; }
    for (int j = 0; j < 7; ++j) {
        order[j] = j;
        active[j] = 0;
        for (int i = 0; i < 16; ++i) if ((chosen[i]>>j)&1) active[j] |= 1<<i;
        target[j] = control ? (j == 0) : (1 << (j+pivot));
    }
    // Order affects only speed. Start with columns using few new bits.
    int seen = 0;
    for (int k = 0; k < 7; ++k) {
        for (int t = k+1; t < 7; ++t)
            if (__builtin_popcount(active[order[t]] & ~seen) <
                __builtin_popcount(active[order[k]] & ~seen)) swap(order[k],order[t]);
        seen |= active[order[k]];
    }
    require(seen == 65535);
    check(0,0,0,0);
}

void choose(Echelon B, int start, int r) {
    if (r == 16) { lift(B); return; }
    for (int j = start; j+16-r <= int(atoms.size()); ++j) {
        auto C = B;
        if (C.reduce(matrix(atoms[j]),1 << r) < 0) {
            chosen[r] = atoms[j];
            choose(C,j+1,r+1);
        }
    }
}

void verify(int q, array<int,5> key) {
    require(q == 3 || q == 4 || q == 9);
    pivot = __builtin_ctz(unsigned(q));
    int m = 0;
    for (int i = 0; i < 5; ++i) if (i != pivot)
        which[m++] = (1 << i) + (((q>>i)&1) << pivot);
    Echelon space;
    for (int k = 0; k < 11; ++k) {
        int h = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 7; ++j)
                if (((which[i]<<j)>>k)&1) h += 1 << (7*i+j);
        slices[k] = h;
        require(space.reduce(h,1<<k)<0);
    }
    int i = 11;
    for (int id : key) {
        require(id >= 129 && id <= 2047 && (id%128));
        require(space.reduce(matrix(id),1<<i++)<0);
    }
    atoms.clear();
    for (int id = 129; id <= 2047; ++id)
        if (id%128 && space.reduce(matrix(id))>=0) atoms.push_back(id);
    auto before = bases;
    choose({},0,0);
    require(bases > before);
    ++spaces;
}
}

int main(int argc,char**argv) {
    control = argc==2 && string(argv[1])=="--control";
    require(argc==1 || control);
    cin >> ws;
    while (!cin.eof()) {
        int q;
        array<int,5> ids;
        cin >> q;
        for (auto &x : ids) cin >> x;
        require(bool(cin));
        verify(q,ids);
        cin >> ws;
    }
    require(spaces > 0);
    cout << "spaces=" << spaces << " bases=" << bases << " drops=" << drops
         << " lifts=" << lifts << (control ? " control\n" : "\n");
    return drops || (control ? lifts < bases : lifts != 0);
}
