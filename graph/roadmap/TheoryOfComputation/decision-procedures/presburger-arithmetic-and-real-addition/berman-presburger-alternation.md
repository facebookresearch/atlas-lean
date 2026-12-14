# Berman's exact complexity of Presburger arithmetic

Presburger arithmetic is complete for the class of problems decidable by alternating Turing machines in doubly exponential time with a linear number of alternations, which pins down its exact complexity.

**Theorem (Berman, 1980).** Let $\mathrm{STA}(*, 2^{2^{n^{O(1)}}}, n)$ be the class of languages accepted by alternating Turing machines running in time $2^{2^{n^{O(1)}}}$ on inputs of length $n$ and making at most $n$ alternations between existential and universal states. The set of true sentences of Presburger arithmetic $\mathrm{Th}(\mathbb N, +)$ is complete for $\mathrm{STA}(*, 2^{2^{n^{O(1)}}}, n)$ under polynomial-time reductions. In particular Presburger arithmetic is decidable in deterministic doubly exponential space and is not decidable in nondeterministic time $2^{2^{cn}}$ for some $c > 0$.

## Expansion

For the upper bound, each quantifier block ranges over integers whose binary length is bounded by a doubly exponential function of $n$, by Cooper or Ferrante–Rackoff style witness bounds (their absolute values may be triply exponential); an alternating machine guesses the witnesses for each block, with one alternation per block, and evaluates the matrix. For hardness, the Fischer–Rabin encoding of large integers and of iterated multiplication by short formulas is used to simulate an alternating machine, with each alternation of the machine corresponding to a quantifier alternation.

Key unstated prerequisites needed before this node is ready for formalization:

- Bounded-quantifier normal form of Presburger sentences with doubly exponential bounds on the binary length of the witnesses
- Fischer–Rabin short formulas for multiplication of numbers of doubly exponential binary length

## Depends on

None.

## Proof depends on

- [Cooper's theorem](cooper-s-theorem.md)
- [Fischer–Rabin lower bound for Presburger arithmetic](fischer-rabin-lower-bound-for-presburger-arithmetic.md)

## Sources

- L. Berman, "The complexity of logical theories", Theoretical Computer Science 11(1) (1980), 71–77, [doi:10.1016/0304-3975(80)90037-7](https://doi.org/10.1016/0304-3975%2880%2990037-7) (main theorem).
