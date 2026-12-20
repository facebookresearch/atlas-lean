# Restricted formal power series

Let $R$ be a normed ring, $S$ any set of variables and $c:S\to\mathbb R$ a weight function. For a finitely supported exponent $t:S\to\mathbb N$, let $a_t$ denote the coefficient of $X^t$ in a formal series $f$ over $R$. Form the real number

$$
b_t=\lVert a_t\rVert\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}.
$$

The series is **restricted at $c$** if for each $\varepsilon>0$ there are only finitely many exponents $t$ with $|b_t|\ge\varepsilon$. The product for the constant monomial is $1$. Finiteness here concerns the set of exceptional monomials, not the number of variables.

## Idea

Weight each coefficient by its monomial radius. Looking outside finite sets makes the decay condition meaningful without choosing an ordering of monomials.

Related reading: [Tate algebra and generalized polyradius Gauss norm](../../../../AlgebraicGeometry/nonarchimedean-geometry/affinoid-algebras-and-berkovich-spaces/berkovich-spaces/tate-algebra-and-gauss-norm.md), [A criterion for restrictedness of a formal inverse](../formal-inverses-of-restricted-power-series/eventually-coeff-mem-span-pow-of-subst-e.md), [Restricted Power Series](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/fontaine-s-crystalline-period-ring/restricted-power-series.md).

## Statements

- [Restrictedness as decay outside finite sets of monomials](weighted-decay.md)
- [The coefficient-tail test in one variable](one-variable-tail.md) — specializes decay to a sequence of coefficients.
- [Replacing the weights by their absolute values preserves restrictedness](absolute-weights.md) — explains why signs of the weights do not affect decay.
- [Finite coefficient support implies restrictedness](finite-coefficient-support.md) — gives the basic finite example.
- [Transporting restrictedness by a bound on coefficients](bounded-coefficient-functions.md) — passes decay through a uniform coefficient bound.
- [Restricted series form an additive subgroup](additive-subgroup.md) — assembles addition and negation.
- [Left scalar multiplication preserves coefficient decay](scalar-multiplication.md) — controls multiplication by a coefficient.
- [Products of restricted series over an ultrametric ring](product.md) — uses the ultrametric estimate in a product.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727, fall 2004 (PDF dated 23 September 2004), p. 1, “Tate algebras,” for coefficient decay in the classical unit-radius setting.
- Xavier Caruso, Tristan Vaccon and Thibaut Verron, [*Gröbner bases over Tate algebras*](https://arxiv.org/pdf/1901.09574v1), arXiv:1901.09574v1 (28 January 2019), §2.1, Definition 2.1, PDF p. 2, for weighted decay over a discretely valued field.
