# Teoría de números para concursos

Incluye `lib/number_theory.hpp`. Los límites son inclusivos. Las tablas aritméticas se indexan desde 1.

| Problema | Herramienta | Memoria adicional |
|---|---|---|
| Recorrer primos hasta n | `nt::for_each_prime(n, emit)` | O(√n) y un bloque fijo |
| Guardar esos primos | `nt::sieve(n)` | O(√n + π(n)) |
| Contar primos hasta x ≤ N | `nt::PrimeCounter pc(N)`, `pc.count(x)` | O(√N) y una tabla acotada |
| Calcular μ, φ y menor primo hasta n | `nt::LinearSieve s(n)` | O(n) |
| Consultar un entero positivo aislado | `nt::is_prime(n)`, `nt::factor(n)`, `nt::euler_phi(n)` | Criba compartida al factorizar |
| Trabajar con generadores y órdenes módulo m | `nt::UnitGroup group(m)` | Reutiliza los factores de φ(m) |
| Sumar μ o φ hasta valores grandes | `nt::mertens(s)`, `nt::totient_sum(s)` | Prefijos y caché por consulta |
| Sumar sobre divisores o múltiplos de un arreglo | `Dirichlet::zeta` en [dirichlet.hpp](dirichlet.hpp) | O(n) |

## Congruencias y teorema chino del resto

```cpp
auto [g, x, y] = nt::ext_gcd(30, 18);       // 30*x + 18*y = g = 6
auto inv = nt::inv_mod(-3, 11);            // 7
auto [a, m] = nt::crt(2, 6, 5, 9);         // 14 modulo 18
auto [b, n] = nt::crt({2, 3, 2}, {3, 5, 7}); // 23 modulo 105
auto z = nt::garner({2, 3, 2}, {3, 5, 7}, 10); // 3
```

Usa enteros con signo de hasta 64 bits, módulos positivos y vectores de igual longitud. Los residuos pueden ser negativos. Las multiplicaciones intermedias usan `__int128`.

- `inv_mod` devuelve −1 si no hay inverso. Módulo 1 devuelve 0.
- `crt` admite módulos con factores comunes. Devuelve el menor residuo no negativo y el mcm, o `{0,0}` si las congruencias son incompatibles. El sistema vacío devuelve `{0,1}`. Si el mcm de una fusión compatible supera `LLONG_MAX`, lanza `overflow_error`. La versión por lotes combina en orden y usa memoria adicional constante.
- `garner` devuelve el menor residuo no negativo del sistema reducido al módulo de destino. Los módulos de entrada deben ser coprimos dos a dos o lanza `domain_error`. El destino puede compartir factores con ellos. Para k congruencias usa O(k²) operaciones modulares, hasta k inversas y O(k) memoria, sin formar el producto completo.

## Consultas individuales y raíces primitivas

Solo necesitas [number_theory.hpp](number_theory.hpp). La criba se inicializa al factorizar por primera vez. Los pares de `nt::factor(n)` contienen primo y exponente en orden creciente. La API anterior `pollard::build()`, `pollard::make()` y `pollard::construct()` sigue disponible en la misma cabecera.

```cpp
auto f = nt::factor(72);                   // (2,3), (3,2)
auto phi = nt::euler_phi(72);              // 24
auto g = nt::primitive_root(17);           // 3
auto w = nt::root_of_unity(8, 17);         // 9
auto d = nt::multiplicative_order(w, 17);  // 8
```

Para varias consultas con el mismo módulo m ≥ 2 usa `nt::UnitGroup group(m)`. `group.order(a)` devuelve el menor d positivo con a elevado a d congruente con 1, o −1 cuando a y m no son coprimos.

Una raíz primitiva tiene orden φ(m). Para comprobarlo basta verificar que g es coprimo con m y que $g^{φ(m)/q}$ difiere de 1 módulo m para cada primo q que divide φ(m). Cualquier divisor propio de φ(m) divide al menos uno de esos exponentes.

`group.is_primitive_root(g)` comprueba ese criterio. `group.primitive_root()` devuelve el menor generador positivo o −1. Existen generadores para 2, 4, potencias de primos impares y el doble de esas potencias.

Para una NTT de longitud k en un campo primo usa `nt::root_of_unity(k, p)`. Si k divide a p−1 devuelve $g^{(p-1)/k}$ de orden exacto k. Devuelve −1 si p no es primo, k no es positivo o la longitud no es compatible.

## Listar o contar

La criba segmentada usa un byte por cada 30 números. Cada bit representa un residuo coprimo con 30. El patrón inicial descarta múltiplos de 7, 11, 13 y 17. Los demás primos marcan desde su cuadrado y conservan la posición para el siguiente bloque.

```cpp
int i = 0;
nt::for_each_prime(1000000000, [&](int p) {
    if (i++ % 500 == 0) cout << p << '\n';
});
```

Para una consulta usa `nt::prime_pi(n)`. Para varias, construye una sola tabla con el mayor valor que vas a consultar.

```cpp
nt::PrimeCounter pc(1000000000000LL);
cout << pc.count(1000000000) << '\n';
cout << pc.count(1000000000000LL) << '\n';
```

En Lehmer, la criba parcial cuenta cuántos enteros de 1 a x sobreviven tras quitar los múltiplos de los primeros a primos. Al quitar los primos hasta la raíz cuarta de x, cada compuesto superviviente tiene dos o tres factores primos contando repeticiones. El contador resta ambos grupos y corrige el 1 y los primos iniciales. La memoria crece con la raíz del límite elegido.

## Funciones multiplicativas

La criba lineal calcula `s.spf[i]`, `s.mu[i]`, `s.phi[i]` y `s.primes` en O(n). Para otra función multiplicativa basta especificar su valor sobre potencias de primos.

```cpp
nt::LinearSieve s(1000000);
auto tau = s.multiplicative<int>([](int, int e, int) { return e + 1; });
auto sigma = s.multiplicative<long long>([](int p, int, int pe) {
    return (1LL * p * pe - 1) / (p - 1);
});
```

Aquí `pe` es p elevado a e. Por ejemplo, 12 tiene 6 divisores y su suma es 28.

## Sumatorias por bloques de cocientes

Si g(k) es la suma de f(d) sobre los divisores d de k, y F, G son sus prefijos, al intercambiar las sumas se obtiene

$$G(n)=\sum_{i=1}^n F(\lfloor n/i\rfloor).$$

Aísla el término i = 1 para calcular F(n). Desde l hasta r = n / (n / l) el cociente entero permanece constante. El algoritmo agrupa ese intervalo y memoriza los resultados por encima de la tabla inicial.

- Para Möbius, g solo vale 1 en k = 1, así que G(n) = 1 para n positivo.
- Para Euler, g(k) = k y G(n) = n(n+1)/2.

```cpp
auto m = nt::mertens(s);
auto sum_phi = nt::totient_sum(s);
long long a = m(1000000000);
__int128 b = sum_phi(1000000000);
```

Reutiliza estos objetos entre consultas. Para otros casos, `nt::summatory(tabla_f, total)` toma una tabla de enteros y una función que devuelve G(n). El tipo de retorno de `total` determina el tipo del acumulador. Elige uno que soporte los productos intermedios.

Para verificar la plantilla ejecuta `Lab/scripts/stress/number_theory_test.cpp` con C++17. El script `bash Lab/bench/bench_number_theory.sh` mide tiempo y memoria y guarda los resultados en `/tmp/bench_number_theory`.
