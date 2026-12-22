#include "../../../Templates/fft.hpp"
#include "../../../Templates/ntt_poly.hpp"
using namespace std;
using FFT::U64;
using FFT::U128;
typedef int ll;
#define sz(x) ll((x).size())
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)

int main() {
    mt19937_64 gen(20261219);
    vector<U64> mods{1, 17, 1000003, 998244353, 1000000007, 1ULL << 48,
                     9223372036854775783ULL, 18446744073709551557ULL, ULLONG_MAX};
    FER(t, 0, 180) {
        ll n = gen() % 96, m = gen() % 96;
        if (t % 9 == 0) n = m = 32;
        U64 p = mods[t % sz(mods)];
        vector<U64> a(n), b(m);
        for (auto &x : a) x = gen();
        for (auto &x : b) x = gen();
        if (t % 9 == 0) b = a;
        vector<U64> c(n and m ? n + m - 1 : 0), d(sz(c));
        FER(i, 0, n) FER(j, 0, m) {
            c[i + j] += a[i] * b[j];
            d[i + j] = (U128(a[i]) * b[j] + d[i + j]) % p;
        }
        assert(FFT::multiply_u64(a, b) == c);
        assert(FFT::multiply_mod(a, b, p) == d);
        assert(FFT::multiply_mod_complex(a, b, p) == d);
        if (a == b) assert(FFT::multiply_u64(a, a) == c);
    }
    long long p = 9223372036854775783LL;
    vector<long long> a{p - 1}, c;
    FFT::multiply_with_big_modulo(a, a, c, p);
    assert(c == vector<long long>{1});
    a.assign(96, p - 1);
    FFT::multiply_with_modulo(a, a, c, p);
    FER(i, 0, sz(c)) assert(c[i] == min(i + 1, sz(c) - i));
    FFT::multiply_big({-2, 3}, {7, -5}, c);
    assert(c == vector<long long>({-14, 31, -15}));
    vector<long long> neg{LLONG_MIN, -1}, one{1};
    assert(FFT::multiply_mod(neg, one, ULLONG_MAX) == vector<U64>({LLONG_MAX, ULLONG_MAX - 1}));
    auto real = FFT::multiply_real({1.5L, -2}, {2, 3});
    assert(abs(real[1] - 0.5L) < 1e-12L);
    auto z = FFT::multiply_complex({{1, 2}}, {{3, -1}});
    assert(abs(z[0] - FFT::base(5, 5)) < 1e-12L);
    vector<U64> v(4097, ULLONG_MAX);
    auto wrap = FFT::multiply_u64(v, v);
    FER(i, 0, sz(wrap)) assert(wrap[i] == U64(min(i + 1, sz(wrap) - i)));
    assert(FFT::multiply_mod_complex(v, v, p) == FFT::multiply_mod(v, v, p));
    cout << "OK\n";
}
