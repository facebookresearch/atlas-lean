# The ∃∃∀∃ prefix for polynomial equations over the positive integers is undecidable

Write $P=\{1,2,3,\ldots\}$. The input is a polynomial $H\in\mathbb Z[u,v,x,y]$, given by its finite list of nonzero monomials with integer coefficients and nonnegative integer exponents. The empty list represents the zero polynomial. The quantifiers and their order are fixed:

$$
\exists u\in P\ \ \exists v\in P\ \ \forall x\in P\ \ \exists y\in P:\ H(u,v,x,y)=0.
$$

There is no Turing machine that halts on every such polynomial and returns yes exactly when this sentence is true. There is no restriction on the degree, and a polynomial need not depend on all four variables.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded polynomial positivity represents every recursively enumerable set](bounded-polynomial-positivity-represents-enumerable-sets.md)
- [The halting problem is recognizable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- J. Maurice Rojas, *On the Complexity of Diophantine Geometry in Low Dimensions (Extended Abstract)*, [arXiv:math/9811088v1](https://arxiv.org/abs/math/9811088v1), §1.1, Remark 4 (positive-integer domain, Turing model, and sparse polynomial input), and §1.2, first paragraph (the fixed-prefix undecidability result attributed to Matiyasevich and Robinson).
