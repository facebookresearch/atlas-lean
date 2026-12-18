# Nisan's pseudorandom generator for constant-depth circuits

Nisan built the first unconditional pseudorandom generator for constant-depth circuits, using parity's average-case hardness for such circuits inside a combinatorial design.

**Theorem (Nisan, 1991).** For every constant $d$ there is a function $G : \{0,1\}^{\ell} \to \{0,1\}^{n}$ with $\ell = (\log n)^{O(d)}$, computable in time $\mathrm{poly}(n)$, such that for every circuit $C$ of size $n$ and depth $d$ with unbounded fan-in $\wedge, \vee$ gates, $|\Pr_{y}[C(G(y)) = 1] - \Pr_{x}[C(x) = 1]| \le 1/n$. Consequently the fraction of satisfying assignments of such circuits can be approximated deterministically in time $2^{(\log n)^{O(d)}}$.

## Expansion

Take a combinatorial design: subsets $S_1, \dots, S_n \subseteq [\ell]$ of size $t$ with pairwise intersections of size $O(\log n)$. Output bit $i$ is the parity of the seed bits indexed by $S_i$. If a depth-$d$ circuit distinguishes the output from uniform, a hybrid argument and fixing of bits outside $S_i$ yield a slightly larger constant-depth circuit computing parity on $t$ bits with advantage $1/n^2$, contradicting Håstad's average-case lower bound for parity once $t = (\log n)^{O(d)}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Combinatorial designs with small pairwise intersections.
- Average-case hardness of parity for constant-depth circuits of quasipolynomial size.

## Depends on

- [Parity is not in AC0](../../circuit-complexity/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md)

## Proof depends on

- [Parity is not in AC0](../../circuit-complexity/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md)
- [Nisan–Wigderson generator](nisanwigderson-generator.md)

## Sources

- N. Nisan, "Pseudorandom bits for constant depth circuits", Combinatorica 11(1) (1991), 63–70, [doi:10.1007/BF01375474](https://doi.org/10.1007/BF01375474) (main theorem, stated in the abstract and Section 1).
