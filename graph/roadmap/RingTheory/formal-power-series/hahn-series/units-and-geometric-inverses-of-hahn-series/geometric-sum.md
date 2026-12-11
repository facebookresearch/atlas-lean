# The formal geometric sum inverts one minus a positive-order series

Let $R$ be a commutative ring with identity and $G$ a linearly ordered additive commutative monoid in which translation preserves and reflects order. Suppose $h$ is a Hahn series over $R$ with exponents in $G$ and has strictly positive least exponent, with order $+\infty$ for $h=0$. Then

$$(1-h)\left(\sum_{n\ge0}h^n\right)=1.$$

The sum is formal: at any given exponent it adds just the nonzero contributions there. It is not a claim of convergence in a chosen topology. At $h=0$ the term of degree zero in the family of powers is $1$, and the other powers vanish.

## Related results

- [The formal sum from its coefficient slices](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/formal-sum.md)

## Sources

- Jörn Müller and Alexander Strohmaier, [*The theory of Hahn-meromorphic functions, a holomorphic Fredholm theorem, and its applications*](https://msp.org/apde/2014/7-3/apde-v7-n3-p08-p.pdf), *Analysis & PDE* 7 (2014), §2, paragraph following Proposition 2.2, pp. 747–748, for the geometric inverse with a linearly ordered abelian **group** of exponents and its coefficientwise interpretation. The exponent monoid in the pinned theorem need not be a group.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L769 "HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers").
