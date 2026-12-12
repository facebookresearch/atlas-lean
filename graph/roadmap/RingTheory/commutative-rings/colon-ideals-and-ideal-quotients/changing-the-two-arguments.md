# How the colon changes under inclusion

Let $R$ be a unital semiring, not necessarily commutative, and $M$ a left $R$-semimodule, with a commutative monoid as its additive structure. Suppose $N_1\subseteq N_2$ are subsemimodules and $S_1\subseteq S_2$ are subsets of $M$. Then

$$
(N_1:S_2)\subseteq (N_2:S_1).
$$

Here $(N:S)$ denotes the left ideal of scalars that send every member of $S$ into $N$.

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern course notes, 2013/14, Definition 3.12(b) and Example 3.13(a), p. 29, for the colon of submodules over a commutative ring; the assertion for a subset of a semimodule is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.colon_mono](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L65 "Submodule.colon_mono").
