#pragma once
static inline uint64_t mix64(uint64_t x) {
    static const uint64_t RND = chrono::steady_clock::now().time_since_epoch().count() | 1ULL;
    x += RND;
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 31;
    return x;
}

struct OA {
    static constexpr uint32_t M = 1 << 21;
    static constexpr uint32_t MASK = M - 1;
    ll key[M];
    int cnt[M];
    inline void inc(uint64_t x) {
        uint32_t i = (uint32_t)mix64(x) & MASK;
        while (cnt[i]) {
            if (key[i] == (ll)x) {
                ++cnt[i];
                return;
            }
            i = (i + 1) & MASK;
        }
        key[i] = (ll)x;
        cnt[i] = 1;
    }
    inline ll get(uint64_t x) {
        uint32_t i = (uint32_t)mix64(x) & MASK;
        while (cnt[i]) {
            if (key[i] == (ll)x) return cnt[i];
            i = (i + 1) & MASK;
        }
        return 0;
    }
    inline void setv(uint64_t x, ll v) {
        uint32_t i = (uint32_t)mix64(x) & MASK;
        while (cnt[i]) {
            if (key[i] == (ll)x) {
                cnt[i] = (int)(v + 1);
                return;
            }
            i = (i + 1) & MASK;
        }
        key[i] = (ll)x;
        cnt[i] = (int)(v + 1);
    }
    inline ll getv(uint64_t x) {
        uint32_t i = (uint32_t)mix64(x) & MASK;
        while (cnt[i]) {
            if (key[i] == (ll)x) return (ll)cnt[i] - 1;
            i = (i + 1) & MASK;
        }
        return -1;
    }
    inline void dec(uint64_t x) {
        uint32_t i = (uint32_t)mix64(x) & MASK;
        while (cnt[i]) {
            if (key[i] == (ll)x) {
                if (--cnt[i] == 0) {
                    uint32_t j = i;
                    uint32_t nxt = (j + 1) & MASK;
                    while (cnt[nxt]) {
                        uint32_t orig = (uint32_t)mix64((uint64_t)key[nxt]) & MASK;
                        uint32_t dj = (uint32_t)(orig - j);
                        uint32_t dn = (uint32_t)(nxt - j);
                        if (dj and dj <= dn) {
                            nxt = (nxt + 1) & MASK;
                            continue;
                        }
                        key[j] = key[nxt];
                        cnt[j] = cnt[nxt];
                        j = nxt;
                        nxt = (nxt + 1) & MASK;
                    }
                    cnt[j] = 0;
                }
                return;
            }
            i = (i + 1) & MASK;
        }
    }
};
struct FastMap {
    vector<int> tkey, tcnt;
    int cap = 0, mask = 0, distinct = 0, nused = 0;
    static inline uint32_t hash_key(uint32_t x) {
        x *= 2654435761u;
        x ^= x >> 16;
        return x;
    }
    void init_table(int c) {
        cap = c;
        mask = cap - 1;
        tkey.assign(cap, -1);
        tcnt.assign(cap, 0);
        distinct = 0;
        nused = 0;
    }
    void rehash(int nc) {
        vector<int> ok, oc;
        ok.assign(nc, -1);
        oc.assign(nc, 0);
        int nmask = nc - 1, nd = 0;
        FER(i, 0, cap) {
            int k = tkey[i];
            if (k >= 0 and tcnt[i] > 0) {
                uint32_t h = hash_key((uint32_t)k) & (uint32_t)nmask;
                while (ok[h] != -1) h = (h + 1) & (uint32_t)nmask;
                ok[h] = k;
                oc[h] = tcnt[i];
                nd++;
            }
        }
        tkey.swap(ok);
        tcnt.swap(oc);
        cap = nc;
        mask = nmask;
        distinct = nd;
        nused = nd;
    }
    inline int find_pos(int k) {
        if (cap == 0) return -1;
        uint32_t h = hash_key((uint32_t)k) & (uint32_t)mask;
        while (true) {
            int cur = tkey[h];
            if (cur == -1) return -1;
            if (cur == k) return (int)h;
            h = (h + 1) & (uint32_t)mask;
        }
    }
    inline void add(int k, int v) {
        if (cap == 0) init_table(16);
        if ((nused + 1) * 2 >= cap) rehash(cap << 1);
        uint32_t h = hash_key((uint32_t)k) & (uint32_t)mask;
        int first_del = -1;
        while (true) {
            int cur = tkey[h];
            if (cur == k) {
                tcnt[h] += v;
                return;
            }
            if (cur == -1) {
                int pos = first_del != -1 ? first_del : (int)h;
                tkey[pos] = k;
                tcnt[pos] = v;
                distinct++;
                if (first_del == -1) nused++;
                return;
            }
            if (cur == -2 and first_del == -1) first_del = (int)h;
            h = (h + 1) & (uint32_t)mask;
        }
    }
    inline void inc(int k) { add(k, 1); }
    inline bool has(int k) { return find_pos(k) != -1; }
    inline void dec(int k) {
        int p = find_pos(k);
        if (p == -1) return;
        if (--tcnt[p] == 0) {
            tkey[p] = -2;
            distinct--;
        }
    }
    inline void merge_from(FastMap &o) {
        FER(i, 0, o.cap) {
            int k = o.tkey[i];
            if (k >= 0 and o.tcnt[i] > 0) add(k, o.tcnt[i]);
        }
    }
};
