# Units and geometric inverses of Hahn series

For a commutative coefficient ring $R$ and a linearly ordered additive commutative monoid of exponents with translation preserving and reflecting order, let $h$ be a Hahn series of positive order. Count the zero series as having order $+\infty$. Then the formal sum of the powers of $h$ is inverse to $1-h$:

$$(1-h)\sum_{n\ge0}h^n=1.$$

## Idea

At a fixed exponent only finitely many powers contribute, so multiplication by $1-h$ cancels the higher terms coefficient by coefficient. More general tests for a unit use its leading term; shifting that term to exponent zero is not always possible in a monoid of exponents.

## Statements

- [The formal geometric sum inverts one minus a positive-order series](geometric-sum.md)
- [Only finitely many powers contribute at a given exponent](finite-contributions.md) — ensures that each coefficient in this sum is well defined.
- [A positive-order perturbation of one is a unit](units-near-one.md) — uses the geometric inverse to recognize units near one.
- [An invertible leading coefficient and exponent suffice for a unit](invertible-leading-term.md) — adds conditions under which a shift of the leading term reduces to that case.
- [Over a domain the leading coefficient detects units for group exponents](unit-test-over-a-domain.md) — turns the leading-coefficient test into an equivalence under stronger hypotheses.
- [The inverse of a Hahn series from its normalized leading term](normalized-inverse.md) — describes the inverse after normalization over a field.

## Sources

- Jörn Müller and Alexander Strohmaier, [*The theory of Hahn-meromorphic functions, a holomorphic Fredholm theorem, and its applications*](https://msp.org/apde/2014/7-3/apde-v7-n3-p08-p.pdf), *Analysis & PDE* 7 (2014), §2, paragraph following Proposition 2.2, pp. 747–748, for geometric inversion with an ordered abelian exponent group, not the general monoid unit criteria.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [formal powers and their sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L691-L772) and [units and inversion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L778-L900).
