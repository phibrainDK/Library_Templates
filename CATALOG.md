# Plantillas de concurso

Generado con tk sync. Cada cabecera contiene una plantilla reutilizable sin main. Usa tk deps para consultar el orden de inserción.

## Grafos

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [biparting_matching_one_custom_weight](Templates/biparting_matching_one_custom_weight.hpp) |  | hashing |
| [dmst](Templates/dmst.hpp) |  |  |
| [dynamic_bipartite_checking](Templates/dynamic_bipartite_checking.hpp) |  |  |
| [extreme_sets_tree](Templates/extreme_sets_tree.hpp) |  |  |
| [gomory_hu](Templates/gomory_hu.hpp) |  |  |
| [mcmf](Templates/mcmf.hpp) |  | min_cost_max_flow |
| [md_contraction_tree](Templates/md_contraction_tree.hpp) |  |  |
| [min_cost_b_flow](Templates/min_cost_b_flow.hpp) | bflow | mcmf |
| [min_cost_max_flow](Templates/min_cost_max_flow.hpp) |  |  |
| [online_bridges](Templates/online_bridges.hpp) |  |  |
| [push_relabel](Templates/push_relabel.hpp) |  |  |
| [tree_interval_connectivity](Templates/tree_interval_connectivity.hpp) |  |  |

## Matemáticas

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [bostan_gaudry_schots](Templates/bostan_gaudry_schots.hpp) | bgs | mod_arithmetic, fft |
| [bostan_mori](Templates/bostan_mori.hpp) | bm | ntt_poly |
| [dirichlet](Templates/dirichlet.hpp) |  |  |
| [fft](Templates/fft.hpp) |  |  |
| [fwht](Templates/fwht.hpp) |  |  |
| [matrix](Templates/matrix.hpp) | mat matmul matpow | matrix_binary |
| [matrix_all](Templates/matrix_all.hpp) | mat_all | matrix, matrix_gauss, matrix_charpoly, matrix_sparse, matrix_arbitrary, matrix_mod2 |
| [matrix_arbitrary](Templates/matrix_arbitrary.hpp) | det_any inverse_any | matrix_rows |
| [matrix_base](Templates/matrix_base.hpp) | mat_base |  |
| [matrix_binary](Templates/matrix_binary.hpp) | mul_mod2 | matrix_base |
| [matrix_charpoly](Templates/matrix_charpoly.hpp) | charpoly characteristic_polynomial hessenberg | matrix_rows |
| [matrix_gauss](Templates/matrix_gauss.hpp) | gauss det rank inverse solve kernel | matrix_rows |
| [matrix_mod2](Templates/matrix_mod2.hpp) | mat2 det_mod2 rank_mod2 inverse_mod2 solve_mod2 kernel_mod2 | matrix_binary |
| [matrix_rows](Templates/matrix_rows.hpp) |  | matrix_base |
| [matrix_sparse](Templates/matrix_sparse.hpp) | det_sparse sparse_matrix_det wiedemann | matrix_gauss |
| [min_plus_convolution](Templates/min_plus_convolution.hpp) |  |  |
| [multivariate_convolution](Templates/multivariate_convolution.hpp) |  | ntt_poly, fft |
| [ntt_poly](Templates/ntt_poly.hpp) | ntt poly | fft |
| [number_theory](Templates/number_theory.hpp) | nt crt |  |
| [relaxed_convolution](Templates/relaxed_convolution.hpp) |  | ntt_poly |
| [subset_convolution](Templates/subset_convolution.hpp) |  | fwht |

## Árboles

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [centroid_decomposition](Templates/centroid_decomposition.hpp) | cd centroid |  |
| [sack_gen](Templates/sack_gen.hpp) |  |  |
| [sack_light](Templates/sack_light.hpp) |  |  |
| [sack_normal](Templates/sack_normal.hpp) |  |  |
| [tree_hash](Templates/tree_hash.hpp) |  |  |

## Geometría y DP

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [cht_dynamic](Templates/cht_dynamic.hpp) |  |  |
| [lichao](Templates/lichao.hpp) | li_chao |  |
| [lichao_rollback](Templates/lichao_rollback.hpp) |  |  |
| [lis_in_range](Templates/lis_in_range.hpp) |  |  |
| [unit_monge_mul](Templates/unit_monge_mul.hpp) |  |  |
| [welzl_mec](Templates/welzl_mec.hpp) | mec |  |

## Utilidades

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [debug_trace](Templates/debug_trace.hpp) | trace |  |
| [fast_io](Templates/fast_io.hpp) | io |  |
| [hash_maps](Templates/hash_maps.hpp) | oa fastmap |  |
| [hashing](Templates/hashing.hpp) | hash |  |
| [mod_arithmetic](Templates/mod_arithmetic.hpp) | mod |  |
| [pbds](Templates/pbds.hpp) | ordered_set | hashing |
| [rng](Templates/rng.hpp) |  |  |

## Estructuras

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [fenwick_treap](Templates/fenwick_treap.hpp) |  |  |
| [lazy](Templates/lazy.hpp) | seg_lazy lazy_propagation |  |
| [lct](Templates/lct.hpp) |  |  |
| [persistent_dynamic_seg](Templates/persistent_dynamic_seg.hpp) | pseg |  |
| [rollback_dsu](Templates/rollback_dsu.hpp) | dsu_rollback dsu |  |
| [rope_persistent](Templates/rope_persistent.hpp) |  |  |
| [seg_beats](Templates/seg_beats.hpp) | beats |  |
| [trie](Templates/trie.hpp) |  |  |
| [trie_opt](Templates/trie_opt.hpp) |  |  |

## Consultas

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [mo](Templates/mo.hpp) |  | mod_arithmetic |
| [mo_on_tree](Templates/mo_on_tree.hpp) | motree |  |

## Cadenas

| Plantilla | Alias | Dependencias directas |
|---|---|---|
| [sa](Templates/sa.hpp) | suffix_array |  |

## Dependencias

~~~mermaid
graph LR
  biparting_matching_one_custom_weight --> hashing
  mcmf --> min_cost_max_flow
  min_cost_b_flow --> mcmf
  bostan_gaudry_schots --> mod_arithmetic
  bostan_gaudry_schots --> fft
  bostan_mori --> ntt_poly
  matrix --> matrix_binary
  matrix_all --> matrix
  matrix_all --> matrix_gauss
  matrix_all --> matrix_charpoly
  matrix_all --> matrix_sparse
  matrix_all --> matrix_arbitrary
  matrix_all --> matrix_mod2
  matrix_arbitrary --> matrix_rows
  matrix_binary --> matrix_base
  matrix_charpoly --> matrix_rows
  matrix_gauss --> matrix_rows
  matrix_mod2 --> matrix_binary
  matrix_rows --> matrix_base
  matrix_sparse --> matrix_gauss
  multivariate_convolution --> ntt_poly
  multivariate_convolution --> fft
  ntt_poly --> fft
  relaxed_convolution --> ntt_poly
  subset_convolution --> fwht
  pbds --> hashing
  mo --> mod_arithmetic
~~~
