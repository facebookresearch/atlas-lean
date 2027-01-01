# The LinWordEq encoding potential contracts across a phase

Let $m$ be the input equation's bit size, including the two end markers per side at constant overhead, and let $H$ be the sum of the dependency-substring and binary-rank potentials for a current equation. Consider a full phase starting at $U=V$ with solution $S$ over the starting alphabet. Make variable guesses agreeing with the successive solutions transported from $S$. After block compression, cycle through the four unblocked-side sums when choosing pair partitions, halving the targeted sum whenever it is nonzero. Use a finite sequence of these partitions that covers every ordered pair of distinct old letters.

There are absolute constants $\alpha,\beta,\gamma$ such that, for the resulting equation $U'=V'$,

$$
H(U',V') \le \frac56 H(U,V) + \alpha m,
$$

and for **every intermediate equation between compression operations** in the phase, its potential is at most $\beta H(U,V)+\gamma m$. The intermediate estimate is not a contraction and is not an estimate of the scratch bits used inside an operation.

The proof separates new positions from positions already present when the phase starts. Popping and extension of intervals create charges controlled by the geometric decrease of the four sums; the unweighted sums are also needed to bound the binary-rank part. The compression shortens contiguous old-letter strings inside the positions that depend on each index; a retained variable or end marker is handled separately. The factor $5/6$ bounds the combined potential, not the length of the solution word. Once all four sums are zero they stay zero, so further partitions to complete coverage do not violate the cyclic rule.

## Depends on

- [A potential bounds the LinWordEq dependency-interval encoding](linwordeq-dependency-encoding-bound.md)
- [Blocked sides stay blocked during LinWordEq pair compression](linwordeq-blocked-sides-stay-blocked.md)
- [A LinWordEq partition halves a chosen unblocked-side sum](linwordeq-pair-partition-halves-a-chosen-weight.md)

## Proof depends on

- [A full LinWordEq phase shortens a solution word](linwordeq-phase-shortens-solution-words.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 3.2, the pair strategy and Lemma 12 with its proof (pp. 95:8–95:12), and Section 3.3 (p. 95:12).
