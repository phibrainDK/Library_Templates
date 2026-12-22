# Convoluciones · guía de concurso

**¿Qué determina la casilla de salida?** Escribe primero $C[k]$ para un solo par $(i,j)$. Si sumas productos, busca la fila por la operación entre **índices**. Si minimizas o maximizas costes, ve directo a [Monge](#monge).

| Lo que pide el problema | Llamada | Dónde |
|---|---|---|
| Sumas de dos valores, grados, distancias | `a * b` | [ntt_poly.hpp](ntt_poly.hpp) |
| Polinomios módulo primo leído en la entrada | `DMint::set_mod(p)`, `dpoly` | [ntt_poly.hpp](ntt_poly.hpp) |
| Coeficientes módulo $m$ de hasta 64 bits | `FFT::multiply_mod(a,b,m)` | [fft.hpp](fft.hpp) |
| Coeficientes con overflow natural de 64 bits | `FFT::multiply_u64(a,b)` | [fft.hpp](fft.hpp) |
| Sumatorias de submáscaras o supermáscaras | `zeta(a)`, `zeta(a,false,true)` | [fwht.hpp](fwht.hpp) |
| XOR, unión o intersección de dos máscaras | `xor_convolution`, `or_convolution`, `and_convolution` | [fwht.hpp](fwht.hpp) |
| Partir una máscara en dos partes disjuntas | `subset_convolution(a,b)` | [subset_convolution.hpp](subset_convolution.hpp) |
| Particionar en bloques sin orden, extraer componentes | `set_exp(a)`, `set_log(a)` | [subset_convolution.hpp](subset_convolution.hpp) |
| Pares por MCD, MCM o producto exacto | `d.gcd_convolution`, `d.lcm_convolution`, `d.multiply` | [dirichlet.hpp](dirichlet.hpp) |
| Producto de índices módulo primo o potencia de dos | `mul_modp_convolution`, `mul_mod2n_convolution` | [multivariate_convolution.hpp](multivariate_convolution.hpp) |
| Índices circulares, varias dimensiones o DFT de longitud especial | `cyclic_convolution`, `multivariate_convolution`, `multivariate_cyclic`, `bluestein` | [multivariate_convolution.hpp](multivariate_convolution.hpp) |
| Generar los coeficientes a medida que llegan datos | `SemiRelaxed`, `RelaxedConvolution`, `cdq_convolution` | [relaxed_convolution.hpp](relaxed_convolution.hpp) |
| Un término lejano, por ejemplo $a_{10^{18}}$ | `kth_term`, `bostan_mori`, `kitamasa` | [ntt_poly.hpp](ntt_poly.hpp) |
| Componer, invertir, resolver ecuaciones de series | `f.compose`, `f.revert`, `poly::implicit`, `f.ode` | [ntt_poly.hpp](ntt_poly.hpp) |
| Repartir presupuesto para minimizar o maximizar coste | `min_plus`, `max_plus`, `smawk` | [min_plus_convolution.hpp](min_plus_convolution.hpp) |

[Preparación](#inicio) · [Pares](#pares) · [Máscaras](#mascaras) · [Particiones](#sets) · [Divisores](#divisores) · [Índices modulares](#indices) · [Online](#online) · [Recurrencias](#rec) · [FPS](#fps) · [Monge](#monge) · [Checks](#checks)

<a id="inicio"></a>
## 1. Preparación

```cpp
#define NTT_POLY_MOD 998244353
#include "lib/ntt_poly.hpp"
#include "lib/subset_convolution.hpp"  // incluye fwht.hpp
using V = vector<Mint>;
```

Define `NTT_POLY_MOD` **antes del primer include** que cargue `ntt_poly.hpp`. Sin la macro, `Mint`, `mint` y `poly` usan `1000003`. Si solo quieres vectores, `vector<Modular<998244353>>` funciona sin cambiar el módulo de `poly`.

Para leer el primo en cada caso, configura `DMint` antes de construir los coeficientes.

```cpp
int n, p;
cin >> n >> p;
DMint::set_mod(p);
vector<DMint> a(n + 1);
for (auto &x : a) cin >> x;
dpoly f(move(a));
auto factors = f.factorize();
auto roots = f.roots();
```

`dpoly` es `Poly<DMint>`. Todos los valores dinámicos comparten el mismo módulo. Al cambiarlo, descarta los coeficientes, polinomios y tablas anteriores. Para usar varios primos fijos a la vez puedes declarar `Poly<Modular<17>>` junto a `poly` o `dpoly`.

`factorize()` devuelve pares de irreducible mónico y multiplicidad, omitiendo el coeficiente principal. `roots()` devuelve las raíces distintas en orden arbitrario. Ambas requieren un primo y un polinomio no nulo. Para las series siguen vigentes los límites de grado de cada operación.

- `fwht.hpp`, `dirichlet.hpp`, `min_plus_convolution.hpp` y `fft.hpp` se usan solos. Para usar `Mint` añade `ntt_poly.hpp`.
- `ntt_poly.hpp` ya incluye las recurrencias con `Mint` y `DMint`. [bostan_mori.hpp](bostan_mori.hpp) conserva el include antiguo. Para las variantes de 64 bits, conserva `fft.hpp` al lado de `ntt_poly.hpp`. Si pegas el código en un juez, pega `fft.hpp` primero.
- En un juez de archivo único, pega las dependencias primero y quita los includes locales. Conserva una sola copia de cada header.
- `vector` conserva los ceros finales. `poly` los recorta. Para imprimir exactamente $n$ coeficientes usa `f.coef(i)` o `f.a.resize(n)` al final.
- En lo que sigue $M(n)$ es el coste de multiplicar dos polinomios de longitud $n$. Con NTT directa, $M(n)=O(n\log n)$.

<a id="pares"></a>
## 2. Pares, diferencias y correlación

$$
C[k]=\sum_{i+j=k} A[i]B[j].
$$

Si los valores están en $[0,V]$, haz histogramas de longitud $V+1$. Cada par de valores aporta el producto de sus frecuencias. Para diferencias, invierte el segundo histograma porque $i-j=d$ equivale a $i+(V-j)=V+d$.

```cpp
V a{2, 0, 1}, b{1, 3, 0};
auto sums = a * b;                     // 2 6 1 3 0
reverse(b.begin(), b.end());
auto diff = a * b;                     // diff[2+d] cuenta i-j=d
```

**Dos elementos del mismo arreglo, sin repetir posición y sin orden.** Calcula `c = a * a`. Resta `a[i]` en cada `c[2*i]` para eliminar la diagonal y divide todo por dos. En módulo impar multiplica por `Mint(2).inv()`. Para contar sin módulo comprueba la cota de los coeficientes.

| Datos | Elección y límite |
|---|---|
| Módulo fijo de hasta `INT_MAX` | `vector<Modular<P>>`. Multiplicación directa para el lado corto menor que 30, luego NTT, bloques o CRT. Para `inv()` se exige que el valor sea coprimo con el módulo. Las FPS de esta guía usan módulo primo. |
| Primo $998244353$, entradas enormes | `a*b` particiona si hace falta. Una NTT directa de longitud $L$ exige $L\mid P-1$ y $L$ potencia de dos. Aquí $L\le 2^{23}$. |
| Módulo dinámico de 2 a `INT_MAX` | `DMint::set_mod(m)` y `vector<DMint>`. La multiplicación admite compuestos y usa Barrett. Las inversas requieren coprimalidad. |
| Módulo dinámico entre $1$ y $2^{64}-1$ | `FFT::multiply_mod(a,b,m)` devuelve `vector<FFT::U64>`. Normaliza negativos y admite compuestos. |
| Enteros con signo | `FFT::multiply_big(a,b,c)` usa `vector<long long>`. El resultado matemático debe caber en `long long`. |
| Módulo $2^{64}$ | `FFT::multiply_u64(a,b)`. No intentes escribir `1ULL << 64`. |
| Señales reales o complejas | `FFT::multiply_real`, `FFT::multiply_complex` con `long double` o `FFT::base`. `FFT::multiply_mod_complex` redondea y puede perder exactitud. |

La biblioteca elige NTT directa, bloques o CRT según el módulo y la longitud. Cambiar el módulo de los coeficientes no cambia la operación entre índices.

**Por qué CRT puede fallar.** Para entradas no negativas, $C[k]\le \min(n,m)\max A\max B$. El producto de los primos debe **superar** esa cota para reconstruir el entero en general. Los métodos enteros de `fft.hpp` admiten $n+m-1\le 2^{25}$ y usan hasta cinco primos. `ntt_poly.hpp` usa hasta tres, con la cota comprobada mediante `assert`. Si el tamaño o la cota exceden el contrato, cambia el planteamiento antes de desactivar los asserts.

<a id="mascaras"></a>
## 3. Máscaras de k bits · [fwht.hpp](fwht.hpp)

Usa dos vectores de **la misma longitud** $N=2^k$. Si el máximo valor es 8 necesitas 16 posiciones para incluir la máscara 8. Todas las transformadas de esta sección cuestan $O(k2^k)$.

| Necesito | Llamada | Ejemplo |
|---|---|---|
| $\sum_{t\subseteq s}a[t]$ | `zeta(a)` | Opciones que usan solo permisos disponibles |
| Deshacer esa suma | `zeta(a,true)` | Frecuencia exacta de cada máscara |
| $\sum_{t\supseteq s}a[t]$ | `zeta(a,false,true)` | Opciones con todos los requisitos |
| Deshacer suma de supermáscaras | `zeta(a,true,true)` | Inversión de Möbius superior |
| $i\oplus j=s$ | `xor_convolution(a,b)` | Pares de prefijos con XOR dado |
| $i\lor j=s$ | `or_convolution(a,b)` | Unión, se permite repetir bits |
| $i\land j=s$ | `and_convolution(a,b)` | Intersección exacta |

**Clásico de SOS DP.** Para cada $x$, cuenta los $y$ compatibles con $x\land y=0$. Basta una zeta porque los $y$ válidos son exactamente las submáscaras del complemento.

```cpp
auto sub = freq;
zeta(sub);
auto compatible = sub[((1 << k) - 1) ^ x];
```

**Clásico de prefijos.** Construye las frecuencias de XOR prefijo incluyendo el prefijo vacío. `xor_convolution(freq,freq)` cuenta pares ordenados. Resta $n+1$ en la posición cero y divide por dos para obtener subarreglos no vacíos por XOR.

### Qué cambia en cada mariposa

| Transformada | Directa sobre $(u,v)$ | Inversa sobre $(u,v)$ |
|---|---|---|
| Subconjuntos, OR | $(u,u+v)$ | $(u,v-u)$ |
| Superconjuntos, AND | $(u+v,v)$ | $(u-v,v)$ |
| Walsh–Hadamard, XOR | $(u+v,u-v)$ | $(u+v,u-v)/2$ |

La zeta convierte OR en producto puntual porque $i\lor j\subseteq s$ equivale a $i\subseteq s$ y $j\subseteq s$. Para XOR, el carácter $\chi_s(x)=(-1)^{\mathrm{popcount}(s\land x)}$ cumple $\chi_s(i\oplus j)=\chi_s(i)\chi_s(j)$. Aplicar Hadamard dos veces multiplica por $N$.

**Para repetir muchas veces el mismo kernel**, transforma una vez con `fwht(b)`. Por consulta aplica `fwht(a)`, multiplica punto a punto por `b` y termina con `fwht(a,true)`. Igual para zeta, eligiendo la dirección correspondiente.

**Cuidado con XOR.** En un cuerpo necesitas que $N$ sea invertible. Para módulo $2^{64}$ pasa `vector<unsigned long long>` directamente a `xor_convolution`. Guarda bits extra antes de dividir. La secuencia manual con `fwht` sobre 64 bits puede perder esos bits. En enteros con signo deben caber también los intermedios.

<a id="sets"></a>
## 4. Subconjuntos disjuntos · [subset_convolution.hpp](subset_convolution.hpp)

$$
C[S]=\sum_{T\subseteq S} A[T]B[S\setminus T].
$$

**Decisión rápida.** Si $A[3]=B[3]=1$ y lo demás vale cero, OR aporta 1 a la posición 3. En `subset_convolution` todo vale cero porque ambas partes estaban usando los mismos bits.

Para separar solapamientos agrupa por tamaño. `ranked_zeta(a)` devuelve $F_r(S)=\sum_{T\subseteq S, |T|=r}a[T]$. Multiplica en el eje de rangos, aplica `ranked_mobius(f)` por filas y lee el rango $|S|$. Tras fijar la unión $S$, la igualdad $|U|+|V|=|S|$ exige intersección vacía. Coste $O(k^2 2^k)$ y memoria $O(k2^k)$. Para $k=20$ el producto consumió unos 187 MiB en WSL con `Mint`.

| Operación | Precondición | Uso |
|---|---|---|
| `subset_convolution(a,b)` | Longitud $2^k$ | Asignar cada elemento a uno de dos grupos etiquetados |
| `set_exp(a)` | `a[0] == 0` | Particiones en bloques sin orden, peso de bloque `a[S]` |
| `set_log(f)` | `f[0] == 1` | Recuperar pesos de componentes conexas |
| `set_inverse(f)` | `f[0]` invertible | Deshacer un producto disjunto |

**Ejemplo.** Si `a[S]=1` para toda máscara no vacía, `set_exp(a)[(1<<k)-1]` es el número de Bell $B_k$. Si solo aceptas bloques independientes de un grafo, cuenta particiones en clases independientes. Para distinguir colores hay que introducir las etiquetas.

La recurrencia usa una variable por bit con $x_i^2=0$. Al separar el último bit, $\exp(A+xB)=\exp(A)(1+xB)$. Así se evita enumerar todas las particiones y dividir por factoriales.

<a id="divisores"></a>
## 5. Divisores, múltiplos y Dirichlet · [dirichlet.hpp](dirichlet.hpp)

Vectores de longitud $V+1$, **índices 1 a V**. Deja la posición cero libre. Construye `Dirichlet d(V)` una vez para reutilizar los primos.

| Agrupación | Llamada | Coste |
|---|---|---|
| $\sum_{t\mid i}a[t]$ | `d.zeta(a)` | $O(V\log\log V)$ |
| $\sum_{i\mid t}a[t]$ | `d.zeta(a,false,true)` | $O(V\log\log V)$ |
| Deshacer las dos anteriores | `d.zeta(a,true)`, `d.zeta(a,true,true)` | $O(V\log\log V)$ |
| $\gcd(i,j)=k$ | `d.gcd_convolution(a,b)` | $O(V\log\log V)$ |
| $\mathrm{lcm}(i,j)=k\le V$ | `d.lcm_convolution(a,b)` | $O(V\log\log V)$ |
| $ij=k\le V$ | `d.multiply(a,b)` | $O(V\log V)$ |
| $a*b=\varepsilon$, con $\varepsilon[1]=1$ | `d.inverse(a)` | $O(V\log V)$, requiere `a[1]` invertible |

**Pares coprimos sin orden.** Cada par cuyo MCD es múltiplo de $d$ tiene ambos elementos entre los múltiplos de $d$. Puedes elegir los dos antes de invertir.

```cpp
Dirichlet d(Vmax);
vector<long long> f = freq;
d.zeta(f, false, true);
for (int i = 1; i <= Vmax; ++i) f[i] = f[i] * (f[i] - 1) / 2;
d.zeta(f, true, true);
long long coprimos = f[1];
```

Si hay ceros, sepáralos primero. $\gcd(0,x)=x$. Para MCM el resultado se trunca a $V$, así que dos valores válidos pueden aportar fuera del vector.

**Libro:** cap. 5, pp. 39–44. En CF 1097F, pp. 323–324, la misma suma de múltiplos se guarda módulo dos en bitsets. La intersección de bitsets implementa el producto puntual.

<a id="indices"></a>
## 6. Índices modulares y varias variables · [multivariate_convolution.hpp](multivariate_convolution.hpp)

**Dos módulos distintos.** En `mul_modp_convolution(a,b)` con vectores de cinco `Modular<998244353>`, el par de índices $(3,4)$ aporta a $12\bmod5=2$. La cantidad que acumulas se reduce módulo $998244353$.

| Índice de destino | Función | Condición |
|---|---|---|
| $(i+j)\bmod n$ | `cyclic_convolution(a,b)` | Ambos de tamaño $n$ |
| Igual, con signo negativo al dar la vuelta | `cyclic_convolution(a,b,true)` | Producto módulo $x^n+1$ |
| $ij\bmod p$ | `mul_modp_convolution(a,b)` | Tamaño $p$ primo |
| $ij\bmod 2^k$ | `mul_mod2n_convolution(a,b)` | Tamaño $2^k$ |
| Suma por coordenadas, descartar desbordes | `multivariate_convolution(a,b,dims)` | Vectores de `Modular<P>`, preferible $998244353$ |
| Suma por coordenadas, dar la vuelta en cada eje | `multivariate_cyclic(a,b,dims,p)` | `vector<int>` normalizado, $p$ primo, cada dimensión divide $p-1$ |
| DFT de largo $n$ | `bluestein(a,p)`, `bluestein(a,p,true)` | En sitio, $p$ primo, $n\mid p-1$ |

**Producto modular.** Para un primo, escribe $i=g^u$, $j=g^v$. Multiplicar índices equivale a sumar $u+v\bmod(p-1)$. El cero se trata por separado. Para potencias de dos, separa $i=2^s u$ con $u$ impar. Las valoraciones se suman y los impares módulo $2^r$ para $r\ge 3$ se representan como $\pm5^t$. Por eso son funciones distintas.

**Varias dimensiones.** `dims = {3,4}` usa 12 posiciones. $(x,y)$ ocupa $x+3y$. Si $(2,1)+(1,1)=(3,2)$, la versión truncada descarta el término y la cíclica lo suma en $(0,2)$. Una convolución plana lo llevaría erróneamente a $(0,3)$. La primera variable siempre corre más rápido.

**Bluestein.** Con $\omega$ de orden $n$, la identidad

$$
ij=\binom{i}{2}+\binom{j+1}{2}-\binom{i-j}{2}
$$

convierte $\sum_j a_j\omega^{ij}$ en una convolución por diferencias. No hace falta una raíz de orden $2n$. Útil cuando $n$ divide $p-1$ pero no es potencia de dos.

<a id="online"></a>
## 7. DP online · [relaxed_convolution.hpp](relaxed_convolution.hpp)

| Qué conoces al empezar | Qué usar |
|---|---|
| Ambos arreglos completos | `a*b` |
| El kernel `b` completo y vas recibiendo `a[t]` | `SemiRelaxed<> s(b)`, luego `s.push(x)` |
| Recibes ambos valores en cada paso | `RelaxedConvolution<> r`, luego `r.push(x,y)` |
| Solo quieres resolver la recurrencia de abajo | `cdq_convolution(inicial,g)` |

Cada `push` devuelve $C[t]=\sum_{i=0}^t a[i]b[t-i]$, incluido el dato recién insertado. Para obtener también la cola añade ceros. Las actualizaciones son por inserción al final. No se pueden editar coeficientes pasados. Con NTT directa el coste total de $n$ inserciones es $O(n\log^2 n)$.

**CDQ.** Elige esta ruta para $f[i]=b[i]+\sum_{j<i}f[j]g[i-j]$. Tras resolver la mitad izquierda, una convolución envía todas sus contribuciones a la derecha. `g[0]` se ignora.

```cpp
V b(10), g(10);
b[0] = 1;
g[1] = g[2] = 1;
auto f = cdq_convolution(b, g);  // 1 1 2 3 5 8 ...
```

**Catalan online.** $C_0=1$, $C_{t+1}=\sum_{i=0}^t C_i C_{t-i}$. El resultado de un paso alimenta el siguiente.

```cpp
RelaxedConvolution<> r;
Mint c = 1;
for (int t = 0; t < n; ++t) c = r.push(c, c);  // termina en C_n
```

Libro, §§6.5–6.6. Si conoces toda la ecuación y quieres el prefijo, también puedes resolverla por Newton. Si solo quieres un término remoto de una recurrencia lineal, sigue abajo.

<a id="rec"></a>
## 8. Término lejano · [ntt_poly.hpp](ntt_poly.hpp)

Convención $a_n=c_0a_{n-1}+\cdots+c_{d-1}a_{n-d}$. Entrega exactamente $d$ valores iniciales. El índice arranca en cero.

```cpp
V a{0, 1}, c{1, 1};
long long k = 1000000000000000000LL;
Mint fib = kth_term(a, c, k);
Mint mismo = bostan_mori(V{0, 1}, V{1, -1, -1}, k);
auto w = kitamasa(c, k);
Mint otra = inner_product(w.begin(), w.end(), a.begin(), Mint(0));
```

- `kth_term` construye $Q(x)=1-\sum c_i x^{i+1}$ y $P=(A Q)\bmod x^d$. Úsalo si te dan la recurrencia.
- `bostan_mori(P,Q,k)` devuelve $[x^k]P/Q$. Requiere $Q(0)$ invertible. Al multiplicar por $Q(-x)$ el denominador queda par. Conservas del numerador solo la paridad de $k$ y divides $k$ entre dos.
- `kitamasa(c,k)` devuelve los pesos de $x^k\bmod(x^d-c_0x^{d-1}-\cdots-c_{d-1})$. Reutiliza `w` si cambian los datos iniciales y coinciden `c` y `k`.

### Elegir módulo sin cambiar la recurrencia

| Coeficientes | Término | Fracción | Pesos |
|---|---|---|---|
| `vector<Modular<P>>` | `kth_term(a,c,k)` | `bostan_mori(p,q,k)` | `kitamasa(c,k)` |
| Enteros, módulo leído `m` | `kth_term(a,c,k,m)` | `bostan_mori(p,q,k,m)` | `kitamasa(c,k,m)` |
| Enteros, módulo $2^{64}$ | `kth_term_u64(a,c,k)` | `bostan_mori_u64(p,q,k)` | `kitamasa_u64(c,k)` |

```cpp
vector<long long> ini{0, 1}, coef{1, 1};
vector<long long> num{0, 1}, den{1, -1, -1};
unsigned long long m = 1000000000000000000ULL;
auto f = kth_term(ini, coef, 100, m);          // F_100 mod 10^18
auto g = bostan_mori(num, den, 100, m);       // el mismo resultado
auto h = kth_term_u64(ini, coef, 100);         // 64 bits bajos de F_100
auto pesos = kitamasa_u64(coef, 100);
assert(f == g and h == pesos[1]);
```

- **Módulo fijo.** Usa la ruta NTT si el tamaño lo permite. $Q(-x)$ se obtiene intercambiando frecuencias contiguas. Como $Q(x)Q(-x)$ es par, su inversa usa la mitad de puntos. Para otros tamaños se usa la multiplicación general de la plantilla.
- **Módulo dinámico.** Admite $1 \le m \le 2^{64}-1$, incluso compuestos y entradas negativas. Usa convolución entera exacta de `fft.hpp`. Cada producto intermedio debe tener a lo sumo $2^{25}$ coeficientes. Los resultados son `unsigned long long`. Para combinar los pesos con datos iniciales, normaliza ambos y usa `unsigned __int128` reduciendo tras cada suma de producto.
- **Denominador.** Para $P/Q$ se exige $\gcd(Q(0),m)=1$. Con $2^{64}$ basta que $Q(0)$ sea impar. Si no se cumple, se lanza `invalid_argument`. Se normaliza una vez por Euclides extendido. Para `kth_term` y `kitamasa`, $Q(0)=1$ por construcción, así que tampoco hace falta un primo en esas dos funciones. Esta propiedad no se extiende a todas las operaciones de FPS.

Ambos métodos rápidos cuestan $O(M(d)\log k)$ para $k\ge2$. Libro, cap. 3. Para $n!\bmod p$ con primo grande tienes otro algoritmo en [bostan_gaudry_schots.hpp](bostan_gaudry_schots.hpp).

<a id="fps"></a>
## 9. Series formales · [ntt_poly.hpp](ntt_poly.hpp)

`poly f{3,2,1}` representa $3+2x+x^2$. La precisión $n$ conserva grados $0,\ldots,n-1$. Trabaja sobre un primo y comprueba las divisiones requeridas. Para series que integran o usan factoriales, deja la precisión por debajo de la característica, incluidas las duplicaciones internas.

| Si te piden | Llamada | Condición o truco |
|---|---|---|
| $1/f\bmod x^n$ | `f.inverse(n)` | $f(0)\ne0$ |
| $g$ tal que $f(g(x))=x$ | `f.revert(n)` | $f(0)=0$, $f'(0)\ne0$ |
| $f(g(x))$ | `f.compose(g,n)` | Si $g(0)\ne0$, desplaza primero el polinomio exterior completo |
| Proyectar potencias | `g.power_projection(w)` | Devuelve tantos términos como pesos. Con $g(0)\ne0$ exige $n\le p$ |
| $\log f$, $\exp f$ | `f.log(n)`, `f.exp(n)` | Constante 1 y 0 respectivamente |
| $f^k$ | `f.pow(k,n)`, `f.pow2(k,n)` | Binaria o log/exp. Ambas aceptan `long long` no negativo y toman $0^0=1$ |
| Derivar o integrar | `f.differantiate()`, `f.integrate()` | El nombre de la derivada conserva la ortografía del template |
| Raíz cuadrada | `f.sqrt(n)` | Devuelve `optional<poly>`. Para obtener el resultado usa `*r` o `r->coef(i)` después de comprobar `if (r)` |
| Raíz de orden $k$ de una serie unitaria | `f.root(n,k)` | Rama de constante 1. Requiere $f(0)=1$ y $k$ invertible. Para raíz cuadrada general usa `sqrt`. |
| Cociente y resto | `f.divmod(g)` | $g\ne0$ |
| $f(x+c)$ | `f.shift(c)` | Desplazamiento de Taylor |
| Evaluar en uno o varios puntos | `f.eval(x)`, `f.eval(xs)` | Devuelve los valores en el orden de entrada |
| Recuperar el polinomio de grado menor que $n$ | `poly::interpolate(xs,ys)` | Igual longitud y abscisas distintas módulo el primo. Dos vectores vacíos devuelven el polinomio cero |
| $\sum_{i=0}^{m}\binom{n}{i}$ para cada par $(n,m)$ | `poly::binomial_prefix(queries)` o `dpoly::binomial_prefix(queries)` | Vector de pares de enteros en orden de entrada. Primo $p$, $n\ge 0$, $m<p$. Si $m<0$ devuelve cero |
| $f(1),f(z),\ldots,f(z^{n-1})$ | `f.chirpz(z,n)` | $z\ne0$ |
| $\sum_i\binom{k}{i}a_i b_{k-i}$ | `binomial_convolution(a,b)` | Necesitas factoriales invertibles hasta $\lvert a\rvert+\lvert b\rvert-2$ |
| Un coeficiente de $y=x\phi(y)$ | `phi.lagrange(n)` | $1\le n<p$ |
| $y'=f(x)y+b(x)$ con $y(0)=c$ | `f.ode(b,c,n)` | Ecuación diferencial lineal |
| $F(x,y)=0$ | `poly::implicit(y0,n,eval)` | $F(0,y_0)=0$ y $F_y(0,y_0)\ne0$ |

### Prefijos binomiales por lotes

```cpp
vector<pair<long long, int>> queries = {{5, 2}, {10, 0}, {5, 5}};
auto ans = poly::binomial_prefix(queries); // 16, 1, 32
```

Para elegir el primo en ejecución usa `DMint::set_mod(p)` y llama a `dpoly::binomial_prefix(queries)`. Se admiten puntos repetidos y valores de $n$ mayores que el primo. Como $i<p$, el factorial $i!$ es invertible y basta evaluar cada término en $n\bmod p$.

El método parte de la [evaluación por restos de zhoukangyang](https://www.cnblogs.com/zkyJuruo/p/16995141.html). El árbol intercala cada término con las consultas que lo incluyen como último sumando. Si $D$ es el producto de los factores $X-n$ de un nodo, se propagan los coeficientes de potencias negativas de $F/D$. Al bajar a un hijo basta multiplicar por el divisor del hermano. Así se calcula una sola inversa de series en la raíz.

Para $L=T+1+\max m$, la ruta NTT cuesta $O(L\log^2 L)$ tiempo y $O(L\log L)$ memoria. Si todas las consultas activas usan la misma fila módulo $p$, se calculan sus prefijos en $O(L)$. Para lotes con pocos términos se usa la suma directa.

### Raíz cuadrada y polinomio cero (C++17)

```cpp
auto r = f.sqrt(n);
if (!r) cout << "-1\n";
else for (int i = 0; i < n; ++i) cout << r->coef(i) << (i + 1 == n ? '\n' : ' ');
```

- `nullopt` indica que no hay raíz. `poly{}` dentro del opcional representa una raíz válida igual a cero. No uses el tamaño del vector como indicador de existencia.
- `Mint(x).sqrt()` sigue la misma convención y devuelve `optional<Mint>`. En particular, `Mint(0).sqrt().value()` vale cero.
- Primero se descartan los grados $\ge n$. Si no queda ningún término, una respuesta válida es cero. Para primo impar, sea $d$ el primer grado restante. Hace falta que $d$ sea par y que $a_d$ sea residuo cuadrático. Escribe $f=x^d F$ y calcula $x^{d/2}\sqrt F$ con precisión $n-d$ en la parte interna. En característica dos basta comprobar que todos los grados impares sean cero y copiar los coeficientes pares.
- Para $F$ con hasta 16 términos no constantes y $n-d\le p$, la recurrencia dispersa usa $2Fg'=F'g$ con $g^2=F$. El coeficiente $g_i$ satisface $2iF_0g_i=\sum_{j=1}^i(3j-2i)F_jg_{i-j}$. En el caso denso se usa Newton.
- `inverse`, `log`, `exp` y la división mantienen sus retornos habituales. Si el argumento está fuera del dominio, por ejemplo `inverse(n)` con constante cero para $n>0$, lanzan `domain_error`.

**Potencia con ceros iniciales.** Si $f=x^i a u$ con $u(0)=1$, entonces $f^k=x^{ik}a^k\exp(k\log u)$. Para $k>0$ comprueba primero `i > (n-1)/k`. En ese caso todo desaparece módulo $x^n$. Así evitas desbordar `i*k` y solo calculas los $n-ik$ términos necesarios.

### Kinoshita–Li · composición y proyección de potencias

Fija $g$ y forma mentalmente la matriz $A_{ij}=[x^i]g(x)^j$, con $0\le i,j<n$. Sus columnas son las potencias de $g$. Para $g(0)=0$, componer es calcular $Af$ y proyectar es calcular $A^T w$.

- `f.compose(g,n)` devuelve el polinomio $f(g(x))\bmod x^n$. Si $g(0)=c\ne0$, se usa $f(x+c)$ con $g(x)-c$. **No recortes $f$ antes del desplazamiento**. Por ejemplo, $x^{10}$ evaluado en $1+x$ aporta constante 1 incluso con precisión 2.
- `g.power_projection(w)` devuelve $v_j=\sum_{i=0}^{n-1}w_i[x^i]g(x)^j$ para $0\le j<n$. Para obtener una fila completa de coeficientes fija un solo peso a 1.
- `g.revert(n)` usa la fila de grado $n-1$ y la inversión de Lagrange. Requiere $g(0)=0$ y $g'(0)\ne0$.

```cpp
poly g{0, 1, 1};           // x + x^2
V w(5);
w[4] = 1;
auto v = g.power_projection(w);  // 0 0 1 3 1
auto h = poly{2, 3, 4}.compose(g, 5);  // 2 + 3x + 7x^2 + 8x^3 + 4x^4
```

La identidad $1/(1-yg(x))=\sum_{j\ge0}y^jg(x)^j$ permite trabajar con todas las potencias juntas. En [Kinoshita–Li (2024)](https://arxiv.org/abs/2404.05177) el paso sobre $Q$ multiplica por $Q(-x,y)$. Solo sobreviven grados pares en $x$. La altura en $x$ se divide por dos y la anchura en $y$ se duplica. En el código se empaquetan en una convolución cíclica de longitud $4\cdot 2^{\lceil\log_2 n\rceil}$. Con NTT directa son $O(n\log^2 n)$ operaciones para entradas de longitud $n$.

**Check rápido.** Si $f$ tiene a lo sumo $n$ coeficientes, comprueba $\langle w,f(g)\rangle=\langle g.\mathrm{power\_projection}(w),f\rangle$. El [benchmark](../Lab/bench/bench_fps.sh) usa esta identidad con constante cero y no nula, y comprueba $g(g^{-1}(x))=x\bmod x^n$. Ejecuta `bash Lab/bench/bench_fps.sh 500000 998244353` o cambia el primo a `1000003`.

**Ejemplo de Newton.** Para contar árboles binarios, $Y=1+xY^2$. Pasa la ecuación a un lado y devuelve tanto $F=Y-1-xY^2$ como $F_Y=1-2xY$. En cada paso Newton duplica la precisión con $Y\gets Y-F/F_Y$.

```cpp
auto cat = poly::implicit(1, n, [](poly y, int k) {
    auto f = y - poly{1} - (y*y).mul_xk(1).mod_xk(k);
    auto df = poly{1} - (y*Mint(2)).mul_xk(1);
    return make_pair(f, df);
});
// cat.coef(0..4) = 1, 1, 2, 5, 14
```

Para un solo $C_n$ con $n>0$, toma $Z=Y-1=x(1+Z)^2$. Lagrange da $[x^n]Z=\frac1n[u^{n-1}]\,(1+u)^{2n}$. El código es `poly({1,2,1}).lagrange(n)`. En este ejemplo también puedes usar la fórmula cerrada.

**Dos reducciones frecuentes.** Para convolución binomial divide por $i!$ en cada entrada y multiplica por $k!$ al final. Para la EDO toma $E=\exp(\int f)$ y calcula $Y=E(c+\int b/E)$. Libro, §§6.3–6.7 y 7.5.

<a id="monge"></a>
## 10. DP de costes · [min_plus_convolution.hpp](min_plus_convolution.hpp)

$$
C[k]=\min_{i+j=k}\{A[i]+B[j]\}.
$$

**Ejemplo.** Dos talleres producen $k$ unidades. $A[i]$ y $B[j]$ son los costes totales de encargarles $i$ y $j$. Necesitas el mejor reparto para cada $k$.

| Forma de los costes | Función | Coste |
|---|---|---|
| Arbitrarios | `min_plus_naive(a,b)` | $O(nm)$ |
| Primer vector convexo | `min_plus(a,b)` | $O(n+m)$ con SMAWK |
| Ambos convexos | `min_plus(a,b,true)` | $O(n+m)$ mezclando pendientes |
| Primer vector cóncavo, minimizar | `min_plus_concave(a,b)` | $O(n+m\log m)$ |
| Primer vector cóncavo | `max_plus(a,b)` | $O(n+m)$ |
| Ambos cóncavos | `max_plus(a,b,true)` | $O(n+m)$ |
| Primer vector convexo, maximizar | `max_plus_convex(a,b)` | $O(n+m\log m)$ |
| Matriz totalmente monótona dada por comparador | `smawk(n,m,better)` | $O(n+m)$ comparaciones |

Convexa significa que $A[i+1]-A[i]$ es no decreciente. Si solo $B$ es convexa intercambia los argumentos. Si ambas son convexas, cada paso compra el incremento más barato disponible. Para el caso mixto, la matriz $D[k,j]=A[k-j]+B[j]$ es Monge en las posiciones válidas. SMAWK obtiene la mejor columna por fila. `better(i,j,k)` devuelve si la columna $j$ mejora estrictamente a $k$ en la fila $i$.

**Minimizar con A cóncava o maximizar con A convexa.** Si solo B tiene esa forma, intercambia los argumentos. En cada bloque de columnas $[l,r)$, todas las entradas son válidas para $r-1\le k<l+n$. Invierte las columnas de ese rectángulo para aplicar SMAWK. Al dividir el bloque, la mitad izquierda añade filas por arriba y la derecha por abajo. Así evitas comparar posiciones fuera de la matriz válida.

Caso de prueba propio para [Yosupo](https://judge.yosupo.jp/problem/min_plus_convolution_concave_arbitrary). Para `a = {0,4,0}` y `b = {0,0,0}`, `min_plus_concave(a,b)` devuelve cinco ceros. El argumento `true` de `min_plus(a,b,true)` exige dos secuencias convexas.

Usa `long long` si la suma excede `int`. La plantilla confía en la convexidad que declares. Libro, cap. 10, en especial el algoritmo 10.3.

<a id="checks"></a>
## 11. Antes de enviar o modificar una plantilla

1. Escribe qué representa cada índice, cómo se combinan dos índices y qué valor se acumula. Anota si los pares son ordenados y si permites usar dos veces la misma posición.
2. Fija el dominio. Comprueba el módulo de los coeficientes, el tamaño de las máscaras, el índice inicial y las divisiones. En una FPS comprueba primero el término constante.
3. Prueba vectores con un solo 1 en $i,j$. La única contribución debe caer en la posición prevista, o desaparecer si el par es inválido. Prueba también ceros, último índice, longitudes desiguales y tamaños a ambos lados de una potencia de dos.
4. Compara contra fuerza bruta antes de medir. Una inversa que deshace la directa no basta si ambas usan la misma convención equivocada.
5. En WSL, desde la raíz del repo, ejecuta los checks que correspondan.

```bash
ulimit -s unlimited
g++ -O2 -std=c++17 scripts/stress/convolution_test.cpp -o /tmp/conv_test
timeout 45 /tmp/conv_test
bash Lab/bench/bench_convolution.sh bitwise_xor_convolution subset_convolution
bash Lab/bench/bench_convolution.sh
```

- [Raíces y operaciones de series](../Lab/scripts/stress/ntt_poly_test.cpp). Para las raíces oficiales ejecuta `bash Lab/bench/bench_convolution.sh sqrt_of_formal_power_series sqrt_of_formal_power_series_sparse`.
- [Pruebas diferenciales](../Lab/scripts/stress/convolution_test.cpp) con semilla 42. Repite la compilación con `-DNTT_POLY_MOD=998244353` o `-DNTT_POLY_MOD=1000000007`.
- [Ejemplos de lectura y llamadas](../Lab/scripts/stress/convolution_lc.cpp) para 18 problemas. [Benchmark](../Lab/bench/bench_convolution.sh) genera entradas oficiales seleccionadas y comprueba los SHA-256. Para raíces valida la salida con los checkers oficiales, que admiten varias respuestas. Los casos se conservan en `/tmp/trans/`.
- [FFT de 64 bits](../Lab/scripts/stress/fft_test.cpp) y [comparación NTT/CRT](../Lab/bench/bench_ntt_poly.sh) tienen checks separados.

**Al extender esta guía**, añade una fila por problema clásico, con llamada compilable, precondición y caso que la distingue de la operación más parecida. Si cambia una firma, actualiza también el ejemplo y la prueba.
