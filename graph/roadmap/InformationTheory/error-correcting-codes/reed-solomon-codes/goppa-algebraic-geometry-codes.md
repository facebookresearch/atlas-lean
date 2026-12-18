# Goppa algebraic-geometry codes and their parameters

Evaluating the Riemann–Roch space of a divisor on an algebraic curve at rational points gives linear codes whose dimension plus minimum distance is at least the length plus one minus the genus.

**Theorem (Goppa, 1981).** Let $F/\mathbb{F}_q$ be an algebraic function field of genus $g$ with full constant field $\mathbb{F}_q$, let $P_1, \ldots, P_n$ be distinct places of degree one, $D = P_1 + \cdots + P_n$, and let $G$ be a divisor with $\operatorname{supp} G \cap \operatorname{supp} D = \varnothing$. The algebraic-geometry code

$$
C_{\mathcal{L}}(D, G) = \{(f(P_1), \ldots, f(P_n)) : f \in \mathcal{L}(G)\} \subseteq \mathbb{F}_q^n
$$

is an $[n, k, d]$ code with $k = \ell(G) - \ell(G - D)$ and $d \ge n - \deg G$. If $2g - 2 < \deg G < n$, then $k = \deg G + 1 - g$, so $k + d \ge n + 1 - g$. For $g = 0$ these are the (generalized) Reed–Solomon codes.

## Expansion

The evaluation map $\mathcal{L}(G) \to \mathbb{F}_q^n$ is linear with kernel $\mathcal{L}(G - D)$, giving the dimension formula. A nonzero $f \in \mathcal{L}(G)$ vanishing at $w$ of the points lies in $\mathcal{L}(G - \sum P_{i_j})$, which is zero when $\deg G - w < 0$, so the weight is at least $n - \deg G$. The Riemann–Roch theorem gives $\ell(G) = \deg G + 1 - g$ for $\deg G > 2g - 2$, and $\ell(G - D) = 0$ when $\deg G < n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Algebraic function fields, places, divisors and Riemann–Roch spaces.
- The Riemann–Roch theorem and the vanishing of $\mathcal{L}(A)$ for $\deg A < 0$.

## Depends on

- [Reed-Solomon code](code.md)
- [Linear code](../linear-codes/linear-code.md)

## Proof depends on

- [Reed-Solomon code](code.md)
- [Linear code](../linear-codes/linear-code.md)
- [Riemann's equality in large degree, from Riemann–Roch](../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/lpolynomial/ell-eq-degree-add-one-sub-genus-ff-of-ri.md)

## Sources

- V. D. Goppa, "Codes on algebraic curves", *Soviet Mathematics Doklady* 24 (1981), 170–172 (main theorem).
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer (2009), [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4) (Section 2.2, Theorem 2.2.2 and Corollary 2.2.3).
