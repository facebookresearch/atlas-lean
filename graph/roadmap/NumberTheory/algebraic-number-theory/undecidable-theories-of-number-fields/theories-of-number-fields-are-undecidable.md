# The first-order theories of a number field and of its ring of integers are undecidable

For every number field $K$, the ring of integers $\mathcal{O}_K$ is first-order definable in $K$ and $\mathbb{Z}$ is first-order definable in $\mathcal{O}_K$; consequently neither the set of sentences true in $\mathcal{O}_K$ nor the set true in $K$, in the language of rings, is computable.

Let $K$ be a number field, a field extension of $\mathbb{Q}$ of finite degree, and let $\mathcal{O}_K$ be its ring of integers. Work in the language of rings $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ with equality, without parameters, and fix an effective Gödel numbering of its sentences.

**Theorem (J. Robinson).** For every number field $K$:

1. $\mathcal{O}_K$ is definable in the field $K$ by a first-order $\mathcal{L}_{\mathrm{ring}}$-formula, and $\mathbb{Z}$ is definable in the ring $\mathcal{O}_K$ by a first-order $\mathcal{L}_{\mathrm{ring}}$-formula;
2. the complete theories $\operatorname{Th}(\mathcal{O}_K)$ and $\operatorname{Th}(K)$ are undecidable.

The case $K = \mathbb{Q}$ includes the undecidability of the theory of $\mathbb{Q}$.

## Depends on

- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The first-order theory of the ring of integers is undecidable](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/the-ring-of-integers-has-undecidable-theory.md)
- [The natural numbers are first-order definable in a number ring](natural-numbers-definable-in-a-number-ring.md)

## Expansion


Robinson's [definition of the natural numbers in a number ring](natural-numbers-definable-in-a-number-ring.md) uses [finiteness of consecutive divisor blocks](finite-consecutive-divisor-blocks.md) to force a definable set containing $0$ to stop at a natural number. Taking the union with its negatives defines $\mathbb{Z}$ in $\mathcal{O}_K$. Relativizing quantifiers then gives a computable translation from sentences about $\mathbb{Z}$ to sentences about $\mathcal{O}_K$, and a definition of $\mathcal{O}_K$ in $K$ gives the next translation. The remaining step is to spell out the local quadratic-form conditions and how Hasse–Minkowski combines them to define $\mathcal{O}_K$ in $K$; Koenigsmann only sketches this part at the start of the proof of Theorem 2.13 (§2.3, p. 16 of arXiv:1309.0441v1).

## Sources

- Julia Robinson, *The undecidability of algebraic rings and fields*, Proc. Amer. Math. Soc. 10 (1959), no. 6, 950–957, https://doi.org/10.1090/S0002-9939-1959-0112842-7; cited for attribution, with the statement and proof as read in Jochen Koenigsmann's survey below (Theorem 2.13 of arXiv:1309.0441v1).
- Jochen Koenigsmann, *Undecidability in number theory*, in: Model Theory in Algebra, Analysis and Arithmetic, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, https://doi.org/10.1007/978-3-642-54936-6_5; Theorem 2.13 of arXiv:1309.0441v1, with the proof sketched above.
