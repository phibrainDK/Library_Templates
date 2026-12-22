#pragma once
// ---------------------------------------------------------------------------
// Unified LCT (Top Tree style with 4 children).
// Supports:
//   - link / cut
//   - point add
//   - path sum query
//   - path arithmetic-progression add
//   - subtree uniform add
//   - subtree sum query
// ---------------------------------------------------------------------------
struct LCT {
    struct Node {
        int p;
        int ch[4];
        ll val;
        ll path_sum, path_sub_sum, all_sum;
        ll rsum;                 // reverse path sum (same value as path_sum here)
        int path_sz, path_sub_sz, all_sz;
        ll sl;                   // subtree uniform lazy
        ll la, lb;               // path AP lazy: add la + pos*lb
        bool flip, fake;

        Node() : p(0), ch{0,0,0,0}, val(0), path_sum(0), path_sub_sum(0), all_sum(0),
                 rsum(0), path_sz(0), path_sub_sz(0), all_sz(0), sl(0), la(0), lb(0),
                 flip(false), fake(true) {}

        Node(ll v) : Node() {
            val = v;
            path_sum = rsum = all_sum = v;
            path_sz = all_sz = 1;
            fake = false;
        }
    };

    vector<Node> tr;
    vi freeList;
    int n;

    inline void init(int m, const vector<ll>& vals) {
        n = m;
        int maxNodes = 2 * n + 5;
        tr.assign(maxNodes, Node());
        for (int i = 1; i <= n; i++) tr[i] = Node(vals[i - 1]);
        freeList.clear();
        for (int i = n + 1; i < maxNodes; i++) freeList.pb(i);
    }

    inline bool is_real(int u) { return u && !tr[u].fake; }

    inline void pull(int u) {
        if (!tr[u].fake) {
            tr[u].path_sz = tr[tr[u].ch[0]].path_sz + tr[tr[u].ch[1]].path_sz + 1;
            tr[u].path_sum = tr[tr[u].ch[0]].path_sum + tr[tr[u].ch[1]].path_sum + tr[u].val;
            tr[u].rsum = tr[tr[u].ch[1]].rsum + tr[u].val + tr[tr[u].ch[0]].rsum;
        } else {
            tr[u].path_sz = 0;
            tr[u].path_sum = 0;
            tr[u].rsum = 0;
        }
        tr[u].path_sub_sz = tr[tr[u].ch[0]].path_sub_sz + tr[tr[u].ch[1]].path_sub_sz
                          + tr[tr[u].ch[2]].all_sz + tr[tr[u].ch[3]].all_sz;
        tr[u].path_sub_sum = tr[tr[u].ch[0]].path_sub_sum + tr[tr[u].ch[1]].path_sub_sum
                           + tr[tr[u].ch[2]].all_sum + tr[tr[u].ch[3]].all_sum;
        tr[u].all_sz = tr[u].path_sz + tr[u].path_sub_sz;
        tr[u].all_sum = tr[u].path_sum + tr[u].path_sub_sum;
    }

    // Apply a uniform subtree add to the whole subtree represented by u.
    // If o == true, the preferred path of u (u itself and its ch0/ch1) is also
    // part of the subtree and must receive the addition.
    inline void applySub(int u, bool o, ll a) {
        if (!u) return;
        tr[u].path_sub_sum += a * (ll)tr[u].path_sub_sz;
        tr[u].sl += a;
        if (is_real(u) && o) {
            tr[u].val += a;
            tr[u].path_sum += a * (ll)tr[u].path_sz;
            tr[u].rsum += a * (ll)tr[u].path_sz;
        }
        tr[u].all_sum = tr[u].path_sum + tr[u].path_sub_sum;
    }

    // Apply an arithmetic progression add over the preferred path of u.
    // The leftmost node in the current splay gets 'a', the next one 'a+b', etc.
    inline void apply_path(int u, ll a, ll b) {
        if (!u || tr[u].fake) return;
        ll k = tr[u].path_sz;
        ll sl = tr[tr[u].ch[0]].path_sz;
        tr[u].val += a + sl * b;
        ll add = k * a + (k - 1) * k / 2 * b;
        tr[u].path_sum += add;
        tr[u].rsum += add;
        tr[u].all_sum = tr[u].path_sum + tr[u].path_sub_sum;
        tr[u].la += a;
        tr[u].lb += b;
    }

    // Reverse the preferred path of u.
    inline void apply_rev(int u) {
        if (!u) return;
        swap(tr[u].ch[0], tr[u].ch[1]);
        swap(tr[u].path_sum, tr[u].rsum);
        ll k = tr[u].path_sz;
        if (tr[u].la != 0 || tr[u].lb != 0) {
            tr[u].la += (k - 1) * tr[u].lb;
            tr[u].lb = -tr[u].lb;
        }
        tr[u].flip ^= 1;
    }

    inline void push(int u) {
        if (!u) return;
        if (tr[u].flip) {
            apply_rev(tr[u].ch[0]);
            apply_rev(tr[u].ch[1]);
            tr[u].flip = false;
        }
        if (tr[u].la != 0 || tr[u].lb != 0) {
            ll sl = tr[tr[u].ch[0]].path_sz;
            apply_path(tr[u].ch[0], tr[u].la, tr[u].lb);
            apply_path(tr[u].ch[1], tr[u].la + (sl + 1) * tr[u].lb, tr[u].lb);
            tr[u].la = tr[u].lb = 0;
        }
        if (tr[u].sl != 0) {
            applySub(tr[u].ch[0], true, tr[u].sl);
            applySub(tr[u].ch[1], true, tr[u].sl);
            applySub(tr[u].ch[2], true, tr[u].sl);
            applySub(tr[u].ch[3], true, tr[u].sl);
            tr[u].sl = 0;
        }
    }

    inline void attach(int u, int d, int v) {
        tr[u].ch[d] = v;
        tr[v].p = u;
        pull(u);
    }

    inline int dir(int u, int o) {
        int v = tr[u].p;
        if (tr[v].ch[o] == u) return o;
        if (tr[v].ch[o + 1] == u) return o + 1;
        return -1;
    }

    inline void rotate(int u, int o) {
        int v = tr[u].p, w = tr[v].p;
        int du = dir(u, o), dv = dir(v, o);
        if (dv == -1 && o == 0) dv = dir(v, 2);
        attach(v, du, tr[u].ch[du ^ 1]);
        attach(u, du ^ 1, v);
        if (~dv) attach(w, dv, u);
        else tr[u].p = w;
    }

    inline void splay(int u, int o) {
        push(u);
        while (~dir(u, o) && (o == 0 || tr[tr[u].p].fake)) {
            int v = tr[u].p, w = tr[v].p;
            push(w);
            push(v);
            push(u);
            int du = dir(u, o), dv = dir(v, o);
            if (~dv && (o == 0 || tr[w].fake))
                rotate(du == dv ? v : u, o);
            rotate(u, o);
        }
    }

    inline void add(int u, int v) {
        if (!v) return;
        for (int i = 2; i < 4; i++) {
            if (!tr[u].ch[i]) {
                attach(u, i, v);
                return;
            }
        }
        int w = freeList.back();
        freeList.pop_back();
        tr[w] = Node();
        attach(w, 2, tr[u].ch[2]);
        attach(w, 3, v);
        attach(u, 2, w);
    }

    inline void recPush(int u) {
        if (tr[u].fake) recPush(tr[u].p);
        push(u);
    }

    inline void rem(int u) {
        int v = tr[u].p;
        recPush(v);
        if (tr[v].fake) {
            int w = tr[v].p;
            attach(w, dir(v, 2), tr[v].ch[dir(u, 2) ^ 1]);
            if (tr[w].fake) splay(w, 2);
            freeList.pb(v);
        } else {
            attach(v, dir(u, 2), 0);
        }
        tr[u].p = 0;
    }

    inline int par(int u) {
        int v = tr[u].p;
        if (!tr[v].fake) return v;
        splay(v, 2);
        return tr[v].p;
    }

    inline int access(int u) {
        int v = u;
        splay(u, 0);
        add(u, tr[u].ch[1]);
        attach(u, 1, 0);
        while (tr[u].p) {
            v = par(u);
            splay(v, 0);
            rem(u);
            add(v, tr[v].ch[1]);
            attach(v, 1, u);
            splay(u, 0);
        }
        return v;
    }

    inline void reroot(int u) {
        access(u);
        apply_rev(u);
    }

    inline void link(int u, int v) {
        reroot(u);
        access(v);
        add(v, u);
    }

    inline void cut(int u, int v) {
        reroot(u);
        access(v);
        int w = tr[v].ch[0];
        tr[v].ch[0] = 0;
        if (w) tr[w].p = 0;
        pull(v);
    }

    inline ll query_path(int u, int v) {
        reroot(u);
        access(v);
        return tr[v].path_sum;
    }

    inline void add_path(int u, int v, ll a, ll b) {
        reroot(u);
        access(v);
        apply_path(v, a, b);
    }

    inline ll query_sub(int r, int x) {
        reroot(r);
        access(x);
        ll ans = tr[x].val;
        for (int i = 2; i < 4; i++) ans += tr[tr[x].ch[i]].all_sum;
        return ans;
    }

    inline void add_sub(int r, int x, ll a) {
        reroot(r);
        access(x);
        tr[x].val += a;
        for (int i = 2; i < 4; i++) applySub(tr[x].ch[i], true, a);
        pull(x);
    }

    inline void add_point(int p, ll x) {
        access(p);
        tr[p].val += x;
        tr[p].path_sum += x;
        tr[p].rsum += x;
        tr[p].all_sum += x;
    }
};

LCT lct;
