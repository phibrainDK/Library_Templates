#pragma GCC optimize("O3,unroll-loops")
// #pragma GCC target("avx2,bmi,bmi2,lzcnt,popcnt")
#include <bits/stdc++.h>

#include <chrono>
#include <ext/pb_ds/assoc_container.hpp>
#include <ext/pb_ds/tree_policy.hpp>

using namespace std::chrono;

#define pb push_back
#define ff first
#define ss second
#define tm1 first
#define tm2 second.first
#define tm3 second.second
#define sz(x) ll(x.size())
#define all(v) (v).begin(), (v).end()
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
#define IFR(i, a, b) for (ll i = (a); i >= (b); i--)

#define fastio                    \
    ios_base::sync_with_stdio(0); \
    cin.tie(0)

// #define mod1 998244353
// #define MOD 998244353
// #define MOD2 1000000009
// #define mod1 1000000007
// #define mod2 1000000009
// #define mod1 1000000007
#define bas 987625403
#define sqr(x) 1LL * (x) * (x)
#define INF (long long)1e18

const long long PINF = 1000000000LL;
const long long NINF = -PINF;
const long long NEG = -(1LL << 60);

using namespace std;
using namespace __gnu_pbds;

typedef long long ll;
typedef unsigned long long ull;
typedef pair<ll, ll> ii;
typedef pair<ll, ii> tri;
typedef vector<ll> vi;
typedef vector<ii> vii;
using vvi = vector<vi>;
using int128 = __int128;

template <typename T>
using ordered_set = tree<T, null_type, less<T>, rb_tree_tag, tree_order_statistics_node_update>;

mt19937_64 rng(chrono::steady_clock::now().time_since_epoch().count());
struct CheapHash {
    size_t operator()(uint64_t x) const {
        static const uint64_t RND = chrono::steady_clock::now().time_since_epoch().count() | 1ULL;
        x += RND;
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 31;
        return x;
    }
};
struct CustomHash {
    static uint64_t splitmix64(uint64_t x) {
        x += 0x9e3779b97f4a7c15;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9;
        x = (x ^ (x >> 27)) * 0x94d049bb133111eb;
        return x ^ (x >> 31);
    }
    size_t operator()(uint64_t x) const {
        static const uint64_t FIXED_RANDOM = chrono::steady_clock::now().time_since_epoch().count();
        return splitmix64(x + FIXED_RANDOM);
    }
};
struct PairHash {
    size_t operator()(const pair<ll, ll> &p) const {
        static const uint64_t FIXED_RANDOM = chrono::steady_clock::now().time_since_epoch().count();
        uint64_t a = (uint64_t)(p.ff + FIXED_RANDOM);
        uint64_t b = (uint64_t)(p.ss + 0x9e3779b97f4a7c15ULL);
        a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ULL;
        a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
        b = (b ^ (b >> 30)) * 0xbf58476d1ce4e5b9ULL;
        b = (b ^ (b >> 27)) * 0x94d049bb133111ebULL;
        return a ^ b;
    }
};
typedef __gnu_pbds::gp_hash_table<ll, ll, CheapHash> fast_map;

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
#define trace(...) fff(#__VA_ARGS__, __VA_ARGS__)
template <typename t>
void fff(const char *x, t &&val1) {
    cerr << x << " : " << val1 << "\n";
}
template <typename t1, typename... t2>
void fff(const char *x, t1 &&val1, t2 &&... val2) {
    const char *xd = strchr(x + 1, ',');
    cerr.write(x, xd - x) << " : " << val1 << " | ";
    fff(xd + 1, val2...);
}

inline ll add(ll a, ll b, ll mod) { return a + b < mod ? a + b : a + b - mod; }
inline ll rem(ll a, ll b, ll mod) { return a >= b ? a - b : a - b + mod; }
inline ll mul(ll a, ll b, ll mod) { return (__int128)a * b % mod; }
inline void mul_step(ll &a, ll b, ll mod) { a = (__int128)a * b % mod; }
inline ll bp(ll a, ll p, ll mod) {
    ll ret = 1;
    for (; p; p >>= 1, mul_step(a, a, mod)) (p & 1) and (mul_step(ret, a, mod), 1);
    return ret;
}

static inline int gc() {
    static char buf[1 << 16];
    static int len = 0, pos = 0;
    if (pos == len) {
        len = (int)fread(buf, 1, sizeof(buf), stdin);
        pos = 0;
        if (len <= 0) return -1;
    }
    return buf[pos++];
}
static inline void read(ll &result) {
    bool minus = false;
    char ch;
    result = 0;
    ch = gc();
    while (ch != '-' and (ch < '0' or ch > '9')) {
        if (ch == -1) return;
        ch = gc();
    }
    if (ch == '-') {
        minus = true;
        ch = gc();
    }
    while (ch >= '0' and ch <= '9') {
        result = (result << 3) + (result << 1) + (ch - '0');
        ch = gc();
    }
    if (minus) result = -result;
}
static inline char readChar() {
    char ch = gc();
    while (ch <= ' ') ch = gc();
    return ch;
}

const int OUTSZ = 1 << 20;
static char outbuf[OUTSZ];
static int outpos = 0;
static inline void flushOut() {
    if (outpos) {
        fwrite(outbuf, 1, outpos, stdout);
        outpos = 0;
    }
}
static inline void outInt(ll x, char end) {
    if (outpos + 30 >= OUTSZ) flushOut();
    if (x == 0) {
        outbuf[outpos++] = '0';
        if (end) outbuf[outpos++] = end;
        return;
    }
    char s[32];
    int n = 0;
    while (x > 0) {
        s[n++] = char('0' + x % 10);
        x /= 10;
    }
    while (n--) outbuf[outpos++] = s[n];
    if (end) outbuf[outpos++] = end;
}
static inline void outString(const char *s) {
    while (*s) {
        if (outpos + 1 >= OUTSZ) flushOut();
        outbuf[outpos++] = *s++;
    }
}
static inline void outLL(ll x, char end) {
    if (outpos + 30 >= OUTSZ) flushOut();
    if (x < 0) {
        outbuf[outpos++] = '-';
        ll v = -(ll)x;
        char s[32];
        int n = 0;
        do {
            s[n++] = char('0' + v % 10);
            v /= 10;
        } while (v);
        while (n--) outbuf[outpos++] = s[n];
    } else {
        outInt(x, 0);
    }

    if (end) outbuf[outpos++] = end;
}
inline void handler(int signal) {
    cout << "Error: Segmentation fault detectado (signal " << signal << ")\n";
    exit(1);
}

int main() {
    fastio;
    signal(SIGSEGV, handler);
    return 0;
}
