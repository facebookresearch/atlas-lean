# Deligne's period conjecture for critical L-values

Deligne's conjecture asserts that for any critical pure motive $M$ over $\mathbb{Q}$ with coefficients in $E$, the critical value $L(M, 0)$ is an $E$-rational multiple of the Deligne period $c^+(M)$; in particular, for $E = \mathbb{Q}$, $L(M, 0) / c^+(M) \in \mathbb{Q}$.

**Conjecture (Deligne, 1979, Conjecture 2.8).** Let $M$ be a pure motive over $\mathbb{Q}$ with coefficients in a number field $E$, and assume that $M$ is critical (meaning $0$ is a critical integer for $M$) and that its $L$-function $L(M, s) = (L(\sigma M, s))_{\sigma \colon E \hookrightarrow \mathbb{C}}$ admits a meromorphic continuation to $s = 0$ that is regular at $s = 0$. Let $c^+(M) \in (E \otimes_{\mathbb{Q}} \mathbb{C})^\times / E^\times$ be its Deligne period. Then

$$
L(M, 0) \in c^+(M) \cdot E \subseteq E \otimes_{\mathbb{Q}} \mathbb{C};
$$

equivalently, choosing any representative of $c^+(M)$ in $(E \otimes_{\mathbb{Q}} \mathbb{C})^\times$, the quotient $L(M, 0) / c^+(M)$ lies in $E$ (embedded diagonally in $E \otimes_{\mathbb{Q}} \mathbb{C}$). When $E = \mathbb{Q}$, this states simply that

$$
\frac{L(M, 0)}{c^+(M)} \in \mathbb{Q},
$$

and for every critical integer $n \in \mathbb{Z}$ for $M$, applying the conjecture to $M(n)$ yields $L(M, n) / c^+(M(n)) \in \mathbb{Q}$ (note that $c^+(M(n)) \ne 0$ because $I^+(M(n))$ is an isomorphism).

## Expansion

This is a major open conjecture unifying classical algebraicity theorems for special $L$-values. Established cases and necessary sub-results for a partial or full expansion include:

- Dirichlet $L$-functions and Tate motives $\mathbb{Q}(m)$ (Euler, Siegel–Klingen, Deligne §6);
- Hecke $L$-functions of algebraic Hecke characters of CM fields (Damerell, Shimura, Blasius 1986);
- critical values of $L$-functions of modular forms and Rankin–Selberg convolutions (Manin, Shimura 1976/1977);
- automorphic $L$-functions for $\mathrm{GL}_n \times \mathrm{GL}_{n-1}$ (Grobner–Harris–Lin, Raghuram);
- compatibility of Deligne's conjecture with the functional equation via $\varepsilon$-factors and $\delta(M) = \det(I_\infty)$ (Deligne 1979, §5).

## Depends on

- [Critical integers of a pure motive](critical-integers-of-a-motive.md)
- [Deligne periods of a pure motive](deligne-periods-of-a-motive.md)
- [L-function of an L-datum](../../axiomatic-l-functions/lfun.md)

## Proof depends on

- [Critical integers of a pure motive](critical-integers-of-a-motive.md)
- [Deligne periods of a pure motive](deligne-periods-of-a-motive.md)

## Sources

- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, in *Automorphic Forms, Representations and $L$-Functions*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, Conjecture 2.8, pp. 322–324, <https://doi.org/10.1090/pspum/033.2/546622>.
- Don Blasius, *On the critical values of Hecke $L$-series*, Annals of Mathematics (2) 124 (1986), no. 1, 23–63, <https://doi.org/10.2307/1971386>.
