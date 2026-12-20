# Conjecture holds

Resolved true: The site and database record 'proved (Lean)' (Bollobas 1977). Bollobas's Theorem
1' gives a vertex x0 with d = k+1 paths of length s into a path P whenever the minimum degree is
>= ((k+1)^s - 1)/k. Pigeonhole on endpoints gives a cycle of length 2s + (multiple of k) for any
modulus k, including even k. Pick k = d (the AP difference) and 2s >= a with 2s ≡ a (mod d):
possible because P contains an even number. That cycle length lies in P, with the length >=
first term handled. High average degree gives a subgraph of high minimum degree. MathlibExt
Set.IsAPOfLength ⊤ forces an infinite AP (difference >= 1). This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: T. F. Bloom, Erdos
Problem #71 (accessed 26 Nov 2026), https://www.erdosproblems.com/71; B. Bollobas, Cycles modulo
k, Bull. London Math. Soc. 9 (1977) 97-98,
https://jayyhk.github.io/papers/bollobas1977/bollobas1977.pdf; formal proof linked from
formal-conjectures erdos_71,
https://github.com/Jayyhk/erdos-lean/blob/110d489ed5c07e5b216453e092e9113127c98c9a/problems/71/Erdos71.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem71`.
