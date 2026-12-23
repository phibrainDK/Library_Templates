#pragma GCC optimize("O3,unroll-loops")
#include <bits/stdc++.h>
using namespace std;

#define pb push_back
#define ff first
#define ss second
#define sz(x) ll(x.size())
#define all(v) (v).begin(), (v).end()
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
#define IFR(i, a, b) for (ll i = (a); i >= (b); i--)

#define fastio                    \
    ios_base::sync_with_stdio(0); \
    cin.tie(0)

typedef long long ll;
typedef pair<ll, ll> ii;
typedef vector<ll> vi;
typedef vector<ii> vii;
using vvi = vector<vi>;
#define INF (long long)1e18

inline void handler(int signal) {
    cout << "Error: Segmentation fault detectado (signal " << signal << ")\n";
    exit(1);
}

// ── Solución ───────────────────────────────────────────────────────

int main() {
    fastio;
    signal(SIGSEGV, handler);
    return 0;
}
