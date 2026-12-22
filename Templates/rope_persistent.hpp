#pragma once
/*
 * Persistent implicit treap (rope) for cut/paste operations on sequences.
 *
 * Operations:
 *   SUB x l r   -> new version = a_x[l .. r-1]
 *   APP x y     -> new version = a_x followed by a_y
 *   (prints sum of the last version)
 */

#include <bits/stdc++.h>
using namespace std;

typedef long long ll;

const ll rope_mod = 1000000007LL;

struct Node {
    char c;
    int pr, l, r, rope_size;
    ll sum;
    Node(char c_ = 0, int pr_ = 0) : c(c_), pr(pr_), l(0), r(0), rope_size(1), sum(c_) {}
};

vector<Node> treap;

inline int new_node(char c, int pr) {
    treap.emplace_back(c, pr);
    return (int)treap.size() - 1;
}

inline int rope_size(int id) { return id ? treap[id].rope_size : 0; }
inline ll sm(int id)  { return id ? treap[id].sum : 0; }

inline void upd(int id) {
    if (!id) return;
    treap[id].rope_size = 1 + rope_size(treap[id].l) + rope_size(treap[id].r);
    treap[id].sum = treap[id].c + sm(treap[id].l) + sm(treap[id].r);
    if (treap[id].sum >= rope_mod) treap[id].sum -= rope_mod;
}

/* persistent split: root -> (left with k nodes, right with the rest) */
void split(int root, int k, int &l, int &r) {
    if (!root) { l = r = 0; return; }
    int nd = (int)treap.size();
    treap.push_back(treap[root]);
    if (rope_size(treap[nd].l) >= k) {
        // everything we need is in the left child
        int ll, rr;
        split(treap[nd].l, k, ll, rr);
        treap[nd].l = rr;
        upd(nd);
        l = ll;
        r = nd;
    } else {
        int ll, rr;
        split(treap[nd].r, k - rope_size(treap[nd].l) - 1, ll, rr);
        treap[nd].r = ll;
        upd(nd);
        l = nd;
        r = rr;
    }
}

/* persistent merge */
int merge(int l, int r) {
    if (!l || !r) return l ? l : r;
    int nd;
    if (treap[l].pr > treap[r].pr) {
        nd = (int)treap.size();
        treap.push_back(treap[l]);
        treap[nd].r = merge(treap[nd].r, r);
    } else {
        nd = (int)treap.size();
        treap.push_back(treap[r]);
        treap[nd].l = merge(l, treap[nd].l);
    }
    upd(nd);
    return nd;
}

/* build treap from string using sequential merge (balanced in expectation) */
int build(const string &s) {
    int root = 0;
    for (char c : s) root = merge(root, new_node(c, rand()));
    return root;
}

int do_sub(int root, int l, int r) {
    int a, bc;
    split(root, l, a, bc);
    int b, c;
    split(bc, r - l, b, c);
    return b;
}

int do_app(int x, int y) {
    return merge(x, y);
}
