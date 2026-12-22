#include "../../../Templates/dirichlet.hpp"
#include "../../../Templates/number_theory.hpp"

typedef int ll;
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
#define sz(x) ll((x).size())

void check_crt() {
    using nt::i64;
    FER(a, -50, 51) FER(b, -50, 51) {
        auto [g, x, y] = nt::ext_gcd(a, b);
        assert(g == gcd(a, b) and a * x + b * y == g);
        if (b <= 0) continue;
        auto inv = nt::inv_mod(a, b);
        if (g != 1) assert(inv == -1);
        else assert(inv >= 0 and inv < b and (a * inv - 1) % b == 0);
    }
    FER(m, 1, 17) FER(n, 1, 17) FER(a, -m, m) FER(b, -n, n) {
        ll period = lcm(m, n), want = 0;
        while (want < period and ((want - a) % m or (want - b) % n)) ++want;
        auto [x, d] = nt::crt(a, m, b, n);
        if (want == period) assert(!x and !d);
        else assert(x == want and d == period);
        if (gcd(m, n) == 1) assert(nt::garner({a, b}, {m, n}, 12) == want % 12);
    }
    assert(nt::crt({}, {}) == make_pair(0LL, 1LL));
    assert(nt::crt({-1, 5, 2}, {6, 8, 3}) == make_pair(5LL, 24LL));
    assert(nt::crt({1, 2}, {4, 6}).second == 0);
    auto [g, x, y] = nt::ext_gcd(LLONG_MIN, LLONG_MAX);
    assert(g == 1 and __int128(LLONG_MIN) * x + __int128(LLONG_MAX) * y == 1);
    assert(nt::crt(LLONG_MIN, LLONG_MAX, 0, 1).first == LLONG_MAX - 1);
    vector<ll> mods{998244353, 1000000007, 1000000009, 469762049, 167772161};
    vector<i64> r(sz(mods), -1);
    for (auto target : {1LL, 998244353LL, LLONG_MAX}) {
        i64 prod = 1;
        for (auto p : mods) prod = __int128(prod) * p % target;
        assert(nt::garner(r, mods, target) == (prod ? prod - 1 : target - 1));
    }
    try {
        nt::crt(0, LLONG_MAX, 0, 2);
        assert(false);
    } catch (const overflow_error &) {}
    try {
        nt::garner({1, 1}, {6, 9}, 7);
        assert(false);
    } catch (const domain_error &) {}
}

void check_groups() {
    assert(nt::is_prime(998244353) and !nt::is_prime(1));
    assert(nt::factor(1).empty());
    pollard::build();
    pollard::build();
    assert(pollard::ptot == 78498);
    pollard::make(72);
    assert(nt::primitive_root(17) == 3);
    vector<pair<long long, long long>> old;
    pollard::construct(old);
    assert(old == nt::factor(72));
    nt::LinearSieve s(5000);
    FER(n, 2, 5001) {
        assert(nt::is_prime(n) == (s.spf[n] == n));
        assert(nt::euler_phi(n) == s.phi[n]);
        if (n > 300) continue;
        nt::UnitGroup group(n);
        ll first = -1;
        FER(a, 0, n) {
            ll order = -1, x = 1;
            FER(k, 1, n + 1) {
                x = x * a % n;
                if (x == 1) {
                    order = k;
                    break;
                }
            }
            assert(group.order(a) == order and group.order(a - n) == order);
            bool primitive = order == s.phi[n];
            assert(group.is_primitive_root(a) == primitive);
            if (primitive and first < 0) first = a;
            if (s.spf[n] == n and a) {
                auto w = nt::root_of_unity(a, n);
                if ((n - 1) % a) assert(w == -1);
                else assert(group.order(w) == a);
            }
        }
        assert(group.primitive_root() == first);
    }
    assert(nt::primitive_root(998244353) == 3);
    assert(nt::primitive_root(8) == -1 and nt::primitive_root(18) == 5);
    assert(nt::is_primitive_root(3, 17) and nt::multiplicative_order(2, 8) == -1);
    assert(nt::root_of_unity(0, 17) == -1 and nt::root_of_unity(2, 15) == -1);
    auto w = nt::root_of_unity(1 << 23, 998244353);
    assert(nt::multiplicative_order(w, 998244353) == (1 << 23));
    assert(nt::is_prime(4294967291LL));
    assert(nt::mod_pow(-2, 3, 17) == 9);
    assert(nt::mod_pow(LLONG_MAX - 1, 2, LLONG_MAX) == 1);
    for (auto n : {1LL << 40, 1000003LL * 1000033, 1000000007LL * 9}) {
        long long x = n;
        for (auto [p, e] : nt::factor(n)) {
            assert(nt::is_prime(p));
            while (e--) {
                assert(x % p == 0);
                x /= p;
            }
        }
        assert(x == 1);
    }
}

int main() {
    check_crt();
    check_groups();
    const ll n = 2500000;
    Dirichlet ref(n);
    nt::LinearSieve s(n);
    assert(s.primes == ref.primes);
    assert(nt::sieve(n) == ref.primes);
    for (auto x : {-1, 0, 1, 2, 3, 5, 7, 17, 18, 19, 29, 30, 31, 49, 360, 361,
                   362, 1021019, 1021020, 1021021, 2042040}) {
        auto end = upper_bound(ref.primes.begin(), ref.primes.end(), x);
        assert(nt::sieve(x) == vector<ll>(ref.primes.begin(), end));
        assert(nt::prime_pi(x) == end - ref.primes.begin());
    }
    nt::PrimeCounter pc(n);
    ll cnt = 0;
    FER(i, 1, n + 1) {
        if (cnt < sz(ref.primes) and ref.primes[cnt] == i) ++cnt;
        if (i <= 50000 or i % 137 == 0) assert(pc.count(i) == cnt);
        assert(i % s.spf[i] == 0);
    }
    nt::PrimeCounter big(1000000000000LL);
    vector<long long> expected{0, 4, 25, 168, 1229, 9592, 78498, 664579,
                               5761455, 50847534, 455052511, 4118054813LL, 37607912018LL};
    long long x = 1;
    for (auto v : expected) {
        assert(big.count(x) == v);
        x *= 10;
    }
    for (auto r : {2LL, 17LL, 99999LL, 3037000499LL}) {
        assert(nt::isqrt(r * r - 1) == r - 1);
        assert(nt::isqrt(r * r) == r);
    }
    for (auto r : {2LL, 17LL, 99999LL, 2097151LL}) {
        assert(nt::icbrt(r * r * r - 1) == r - 1);
        assert(nt::icbrt(r * r * r) == r);
    }
    assert(nt::isqrt(LLONG_MAX) == 3037000499LL);
    assert(nt::icbrt(LLONG_MAX) == 2097151);
    auto mu = s.mu, phi = s.phi;
    ref.zeta(mu);
    ref.zeta(phi);
    nt::LinearSieve small(512);
    auto m = nt::mertens(small);
    auto sum = nt::totient_sum(small);
    long long a = 0, b = 0;
    FER(i, 1, n + 1) {
        assert(mu[i] == (i == 1) and phi[i] == i);
        a += s.mu[i];
        b += s.phi[i];
        if (i <= 1024 or i % 65537 == 0 or i == n) {
            assert(m(i) == a);
            assert(sum(i) == b);
        }
    }
    auto tau = small.multiplicative<int>([](int, int e, int) { return e + 1; });
    auto sigma = small.multiplicative<long long>([](int p, int, int pe) {
        return (1LL * p * pe - 1) / (p - 1);
    });
    FER(i, 1, 513) {
        ll d = 0, total = 0;
        FER(j, 1, i + 1) if (i % j == 0) ++d, total += j;
        assert(tau[i] == d and sigma[i] == total);
    }
    assert(m(0) == 0 and sum(0) == 0);
    cout << "OK number theory\n";
}
