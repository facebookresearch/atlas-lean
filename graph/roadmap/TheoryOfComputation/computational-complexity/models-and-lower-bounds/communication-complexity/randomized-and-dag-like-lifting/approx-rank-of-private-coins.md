# Approximate rank lower bounds on private-coin and randomized communication

Let `X`
and `Y` be finite, let `F = (-1)^f` for `f : X × Y → {0, 1}`, and let `approxRank F ε` be the
[`ε`-approximate rank](approximate-rank.md) of `F`.

1. If a private-coin protocol of cost `c` (a deterministic protocol on the parties' inputs
  paired with their private random strings, each drawn uniformly from a nonempty finite set)
  has private error probability (`privateErrorProb`) at most `ε` at every input pair, where
  `0 ≤ ε < 1 / 2`, then `rank_{2ε}(F) ≤ 2^c`.
2. There is an absolute real constant `C₀` such that for `X = Y = {0, 1}^n` with `n ≥ 1` and
  `0 < ε < 1 / 4`, the randomized communication complexity `randComplexity` satisfies
  `R_ε(f) ≥ log₂ rank_{4ε}(F) - log₂(n / ε²) - C₀`. The hypothesis `n ≥ 1` is that of
  Newman's theorem (`newman_private_coins`), and `log₂(n / ε²)` is undefined at `n = 0`.

Remark: Lee and Shraibman conjectured that randomized communication complexity is bounded
above by a polynomial in the logarithm of approximate rank (the log-approximate-rank
conjecture). It is background only, not part of this statement: A. Chattopadhyay,
N. S. Mande and S. Sherif, "The log-approximate-rank conjecture is false", STOC (2019) and
*Journal of the ACM* 67 (2020), refuted it.

## Expansion

Statement prerequisites:

- [Approximate rank and the log-approximate-rank conjecture](approximate-rank.md)
- [Randomized communication complexity](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md)
- [Deterministic communication complexity](../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity.md)
- [Error probability of a private-coin protocol](../randomized-and-distributional-communication/randomized-communication-protocols/private-error-prob.md)
- [Newman's theorem](../randomized-and-distributional-communication/randomized-communication-protocols/newman-private-coins.md)

Proof of part 1 (Lee and Shraibman, proof of Theorem 4.3): the matrix `M(x, y)` of expected values of `(-1)^output` is a sum, over the at most `2^c` leaves, of matrices of rank at most one, so its rank is at most `2^c`, and `|M(x, y) - F(x, y)|` is twice the error probability at `(x, y)`. Part 2 combines part 1 with Newman's theorem.

## Sources

- T. Lee and A. Shraibman, "Lower bounds in communication complexity", *Foundations and Trends in Theoretical Computer Science* 3 (2009), Definition 4.1, Theorem 4.3 and Conjecture 4.1, for approximate rank, the private-coin bound and the conjecture; I. Newman, "Private vs. common random bits in communication complexity", *Information Processing Letters* 39 (1991), 67–71, for the public-to-private conversion; A. Rao and A. Yehudayoff, *Communication Complexity* (early draft), for the textbook account of both.
