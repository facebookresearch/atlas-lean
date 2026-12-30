# Babai–Seress subexponential diameter bound for $S_n$ and $A_n$

The worst-case Cayley diameters of the symmetric group $S_n$ and alternating group $A_n$ satisfy $\mathrm{diam}(S_n), \mathrm{diam}(A_n) \le \exp\bigl((1 + o(1))\sqrt{n \ln n}\bigr)$ as $n \to \infty$.

For every $\varepsilon > 0$, there exists $N(\varepsilon) \in \mathbb{N}$ such that for every integer $n \ge N(\varepsilon)$ and $G \in \{A_n, S_n\}$, the worst-case Cayley diameter satisfies

$$\mathrm{diam}(G) \le \exp\!\left((1 + \varepsilon)\sqrt{n \ln n}\right).$$

Equivalently, $\mathrm{diam}(S_n) \le \exp\bigl((1 + o(1))\sqrt{n \ln n}\bigr)$ and $\mathrm{diam}(A_n) \le \exp\bigl((1 + o(1))\sqrt{n \ln n}\bigr)$. The exponent $\sqrt{n \ln n}$ matches Landau's bound on the maximum order of an element of $S_n$, reflecting the element-order bottleneck of constructing a $3$-cycle by powering a permutation of bounded support.

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Symmetric group](../../automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [Permutation carrying one finite embedding to another](../../permutation-groups/symmetric-groups/embedding-extension/align-finite-embeddings-apply.md)
- [Sign of a transposition](../../permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-transposition.md)
- [Chebyshev's lower bound for the theta function](../../../NumberTheory/distribution-of-primes/prime-number-theorem/chebyshev-function-bounds/chebyshev-theta-gt-one-third.md)
- [Landau's function](../../../Combinatorics/integer-partitions/counting-partitions/landau-s-function/landau-function.md)

## Expansion

Record the following inputs for permutation groups of degree $n$ with a symmetric identity-free generating set:

- For groups transitive on ordered tuples of sufficiently many distinct points, a bound on the radius of a word ball containing a prime-order element moving fewer than $n/6$ points.
- For triply transitive groups, a criterion for containment of $A_n$ and a polynomial bound on the Cayley diameter in terms of $n$ and the length of a word representing a nonidentity permutation moving at most $n/6$ points.
- The sharp asymptotic $g(n)=\exp((1+o(1))\sqrt{n\ln n})$ for Landau's function $g$ as $n\to\infty$.

## Sources

- L. Babai and Á. Seress, *On the diameter of Cayley graphs of the symmetric group*, J. Combin. Theory Ser. A 49(1) (1988), 175–179, Theorem 1.1, [DOI: 10.1016/0097-3165(88)90033-7](https://doi.org/10.1016/0097-3165(88)90033-7).
