# An Artinian ring has only finitely many prime ideals

Let $R$ be a commutative ring with identity that is [Artinian](artinian-ring.md): every descending chain of ideals of $R$ is eventually constant. In Mathlib's formulation $R$ is Artinian as a module over itself, meaning that strict inclusion of ideals of $R$ is a well-founded relation, which is the same condition (see [Artinian ring](artinian-ring.md)). Then the set of prime ideals of $R$ is finite. It is empty when $R$ is the zero ring.

## Remarks

- In the source this is the last assertion of the [Akizuki–Hopkins theorem](akizuki-hopkins-theorem.md).

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Theorem (19.11) (Akizuki–Hopkins), last sentence, p. 114. Throughout the book every ring is commutative with identity, (1.1), p. 1.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [the set of prime ideals of a commutative Artinian ring is finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L582 "IsArtinianRing.setOfPred_isPrime_finite").
