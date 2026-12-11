# Positive external fields preserve the strongly Rayleigh property

Let $n \ge 1$, and let $\mu$ be a [strongly Rayleigh](binary-law-generating-models.md) probability measure on $2^{[n]}$, with generating polynomial

$$
g_\mu(z_1, \dots, z_n) = \sum_{S \subseteq [n]} \mu(S) \prod_{i \in S} z_i .
$$

Let $a_1, \dots, a_n$ be positive real numbers, so that $g_\mu(a_1, \dots, a_n) > 0$. The measure obtained from $\mu$ by imposing the external field $(a_1, \dots, a_n)$ is the probability measure $\mu^{a}$ on $2^{[n]}$ given by

$$
\mu^{a}(S) = \frac{\mu(S) \prod_{i \in S} a_i}{g_\mu(a_1, \dots, a_n)} \quad (S \subseteq [n]),
\qquad\text{with generating polynomial}\qquad
\frac{g_\mu(a_1 z_1, \dots, a_n z_n)}{g_\mu(a_1, \dots, a_n)} .
$$

Then $\mu^{a}$ is strongly Rayleigh. Writing $a_i = e^{h_i}$ with $h \in \mathbb{R}^n$, the measure $\mu^{a}(S)$ is proportional to $\mu(S) \exp\bigl(\sum_{i \in S} h_i\bigr)$: every exponential tilt of a strongly Rayleigh measure by a real field $h$ is strongly Rayleigh.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)
- [Power set of a subset of a fixed set](../../../SetTheory/sets-functions-relations/power-set.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Real stable polynomials](../../../Algebra/zeros-of-polynomials/stable-polynomials/is-real-stable.md)

## Sources

- J. Borcea, P. Brändén and T. M. Liggett, "Negative dependence and the geometry of polynomials", *J. Amer. Math. Soc.* 22 (2009), 521–567, <https://doi.org/10.1090/S0894-0347-08-00618-8>; read in arXiv:0707.2340v2: §2.1, item (iv) "External fields", p. 6, which defines the measure obtained by imposing an external field for non-negative $a_i$ with $g_\mu(a_1, \dots, a_n) \ne 0$; Definitions 2.9 and 2.10, p. 9; Proposition 3.1 (2), p. 14, whose second item says that a real stable polynomial remains real stable when one of its variables is multiplied by a positive constant (the authors refer to their earlier papers for the proofs of Proposition 3.1); and the proof of Theorem 4.9, p. 24: "the strongly Rayleigh property is closed under conditioning and external fields".
