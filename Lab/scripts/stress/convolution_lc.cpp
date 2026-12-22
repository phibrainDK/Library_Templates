// Un ejecutable para contrastar las plantillas con los hashes de Library Checker.
#define NTT_POLY_MOD 998244353
#include "../../../Templates/subset_convolution.hpp"
#include "../../../Templates/dirichlet.hpp"
#include "../../../Templates/min_plus_convolution.hpp"
#include "../../../Templates/multivariate_convolution.hpp"
#include "../../../Templates/ntt_poly.hpp"
#include "../../../Templates/relaxed_convolution.hpp"

typedef int ll;
#define sz(x) ll((x).size())
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
using Z = Modular<998244353>;

template <class T>
vector<T> read_vec(ll n) {
    vector<T> v(n);
    for (auto &x : v) cin >> x;
    return v;
}

template <class T>
void print_vec(const vector<T> &v, ll l = 0) {
    FER(i, l, sz(v)) cout << v[i] << (i + 1 == sz(v) ? '\n' : ' ');
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc == 2);
    string s = argv[1];
    ll n, m, p;
    cin >> n;
    if (s.find("sqrt_of_formal_power_series") == 0) {
        vector<Z> a(n);
        if (s == "sqrt_of_formal_power_series") a = read_vec<Z>(n);
        else {
            cin >> m;
            FER(i, 0, m) {
                cin >> p;
                cin >> a[p];
            }
        }
        auto c = poly(move(a)).sqrt(n);
        if (!c) cout << "-1\n";
        else {
            c->a.resize(n);
            print_vec(c->a);
        }
    } else if (s == "pow_of_formal_power_series") {
        long long k;
        cin >> k;
        auto c = poly(read_vec<Mint>(n)).pow2(k, n);
        c.a.resize(n);
        print_vec(c.a);
    } else if (s == "kth_term_of_linearly_recurrent_sequence") {
        long long k;
        cin >> k;
        auto a = read_vec<Z>(n), c = read_vec<Z>(n);
        cout << kth_term(a, c, k) << '\n';
    } else if (s.find("min_plus") == 0) {
        cin >> m;
        auto a = read_vec<long long>(n), b = read_vec<long long>(m);
        if (s == "min_plus_convolution_concave_arbitrary") print_vec(min_plus_concave(a, b));
        else print_vec(min_plus(a, b, s == "min_plus_convolution_convex_convex"));
    } else if (s.find("multivariate") == 0) {
        bool cyclic = s == "multivariate_convolution_cyclic";
        if (cyclic) p = n, cin >> n;
        auto dims = read_vec<ll>(n);
        m = accumulate(dims.begin(), dims.end(), 1, multiplies<>());
        if (cyclic) {
            auto a = read_vec<ll>(m), b = read_vec<ll>(m);
            print_vec(multivariate_cyclic(a, b, dims, p));
        } else {
            auto a = read_vec<Z>(m), b = read_vec<Z>(m);
            print_vec(multivariate_convolution(a, b, dims));
        }
    } else if (s.find("composition") == 0) {
        poly f(read_vec<Mint>(n));
        auto g = s.find("compositional") == 0 ? f.revert(n) : f.compose(poly(read_vec<Mint>(n)), n);
        g.a.resize(n);
        print_vec(g.a);
    } else if (s == "lcm_convolution" or s == "gcd_convolution") {
        vector<Z> a(n + 1), b(n + 1);
        FER(i, 1, n + 1) cin >> a[i];
        FER(i, 1, n + 1) cin >> b[i];
        Dirichlet d(n);
        print_vec(s == "gcd_convolution" ? d.gcd_convolution(a, b) : d.lcm_convolution(a, b), 1);
    } else {
        if (s != "mul_modp_convolution") n = 1 << n;
        auto a = read_vec<Z>(n);
        if (s == "exp_of_set_power_series") return print_vec(set_exp(a)), 0;
        auto b = read_vec<Z>(n);
        if (s == "bitwise_xor_convolution") print_vec(xor_convolution(a, b));
        else if (s == "bitwise_and_convolution") print_vec(and_convolution(a, b));
        else if (s == "subset_convolution") print_vec(subset_convolution(a, b));
        else if (s == "mul_modp_convolution") print_vec(mul_modp_convolution(a, b));
        else if (s == "mul_mod2n_convolution") print_vec(mul_mod2n_convolution(a, b));
        else assert(false);
    }
}
