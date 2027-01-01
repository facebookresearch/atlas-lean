# Multiplication is definable from addition and divisibility

For natural numbers $a, b$ let $a \mid b$ mean that $b = ac$ for some $c \in \mathbb{N}$. So $a \mid 0$ for every $a$, and $0 \mid b$
only for $b = 0$.

The graph of multiplication $\{(x, y, z) \in \mathbb{N}^3 : z = xy\}$ is definable by a first-order formula in the structure
$(\mathbb{N}; +, \mid)$, without parameters. Consequently there is no algorithm that decides which first-order sentences are true in
$(\mathbb{N}; +, \mid)$.

For the integers and sentences with one alternation of quantifiers, undecidability is the subject of
[The one-alternation fragment of Presburger arithmetic with divisibility is undecidable](undecidability-of-the-one-alternation-pad-fragments.md).

## Expansion

A good expansion credits the definability result to a source with its exact location, and adds a page for the formula that defines
the least common multiple.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The first-order theory of the natural numbers in the language of rings is undecidable](../../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/theory-of-the-natural-numbers-is-undecidable.md)

## Sources

- The result is derived here.
