# Natural proofs barrier for strong pseudorandom generators

The *hardness* $H(G_k)$ of a generator $G_k:\{0,1\}^k\to\{0,1\}^{2k}$ is the least $s$ such that some circuit $C$ of size at most $s$ satisfies $|\Pr_{x\in\{0,1\}^k}[C(G_k(x))=1]-\Pr_{y\in\{0,1\}^{2k}}[C(y)=1]|\ge 1/s$, and the generator is *strong* if $H(G_k)>2^{k^{\Omega(1)}}$. A family $(G_k)$ is *in P/poly* when $G_k$ is computed by circuits of size polynomial in $k$.

**Theorem (Razborov–Rudich).** If some property $C = (C_n)$ of Boolean functions is [natural](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/natural-property.md) and [useful against P/poly](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/useful-against-ppoly.md), then there is no strong pseudorandom generator in P/poly: every family of generators $G_k : \{0,1\}^k \to \{0,1\}^{2k}$ in P/poly has hardness $H(G_k) \le 2^{k^{o(1)}}$.

## Remarks

The source's claims beyond the statement above. Razborov and Rudich write: "Call a combinatorial property $C_n$ $\Gamma$-natural with density $\delta_n$ if it contains $C^*_n \subseteq C_n$ with the following two conditions" and "The “default” settings of our parameters will be $\Gamma = P$, $\Lambda = P/poly$, and $\delta_n = 2^{-O(n)}$, as in the initial definition." (Section 2.2), and, after Theorem 4.1: "In particular, if $2^{n^\epsilon}$-hard functions exist then there is no $P/poly$-natural proof (against $P/poly$)." (Section 4).

## Background

- [Razborov-Rudich: the natural proofs barrier](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/razborov-rudich-natural-proofs.md): the form of the barrier for keyed function families with $n^2$-bit keys.

## Depends on

- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Natural property](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/natural-property.md)
- [Usefulness against P/poly](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/useful-against-ppoly.md)

## Sources

- A. A. Razborov and S. Rudich, "Natural proofs", *Journal of Computer and System Sciences* 55(1) (1997), 24–35, https://doi.org/10.1006/jcss.1997.1494; read in the version dated November 30, 1996, <https://www.cs.cmu.edu/~rudich/papers/natural.ps>: Section 2.2 and Theorem 4.1 with its proof, which builds from $G_k$ a pseudorandom function generator in the manner of Goldreich, Goldwasser and Micali.
- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999, ECCC TR99-045, <https://eccc.weizmann.ac.il/report/1999/045/>, whose numbering the locators follow: Section 2.1 and Theorem 1 ("If a P/poly-natural property useful against P/poly exists, then there is no strong pseudorandom generator in P/poly").
