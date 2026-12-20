# Binary 3SAT gap reduction to simple translation unique games

For every pair of reals $\varepsilon,\delta$ with $0<\varepsilon<1/2$ and $0<\delta<1/2$, there exists a [gap-introducing reduction from binary 3SAT to translation unique games](bit-coded-binary-gap-reduction-contract.md) with completeness at least $1-\varepsilon$ and soundness at most $\delta$.

Equivalently, its alphabet $[q]$ is identified with $\mathbb F_2^s$ for some $s\ge1$; every output game is finite, nonempty, explicit, unweighted, occurrence-wise simple, and bipartite from side zero to side one; every constraint is a translation in one fixed coordinate system; and one fixed finite-alphabet multi-stack machine computes the output in polynomial time. Satisfiable canonically framed three-slot inputs have a labeling satisfying at least $1-\varepsilon$ of the occurrences, while for every unsatisfiable or malformed word every labeling satisfies at most a $\delta$ fraction of the occurrences.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Expansion

A proof expansion must include the main stages used in the preprint's proof of Theorem 1.1:

- The polynomial-time bridge on encoded inputs is followed by a reduction from three-SAT to a weighted three-variable parity-gap instance. This supplies the outer constraint system used by the matrix test.
- A stable nonlinear map gives the latent matrix test its near-perfect completeness. The inverse shortcode theorem and Fourier decoding turn high test acceptance into two advice strategies with a fixed positive agreement probability; these are used for soundness.
- A clean-coordinate argument and projection-game parallel repetition give an exponentially small upper bound on the same agreement probability for a no-instance, contradicting the decoded lower bound once the tuple length is large.
- Largest-remainder rounding and edge subdivision turn the weighted matrix game into an unweighted simple bipartite translation game. A final alphabet-independent repetition lowers soundness to $\delta$ while preserving completeness at least $1-\varepsilon$, and the explicit enumeration and coding argument proves polynomial running time.

The preprint develops these stages in Sections 3–7, summarizes their use in Section 1.4, and assembles them in the proof of Theorem 1.1 in Section 7.2. The checked Lean entry point first chooses the outer parameters, then obtains the matrix-gap decoder parameters, and finally packages the reduction from that matrix gap.

## Depends on

- [Gap-introducing reductions from binary 3SAT to translation unique games](bit-coded-binary-gap-reduction-contract.md)

## Proof depends on

- [Polynomial-time reduction from framed three-slot CNF words to three-CNF](framed-cnf-to-native-three-sat.md)

## Related topics

- [The Unique Games Conjecture](the-unique-games-conjecture.md)

## Sources

- Checked Lean proof at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`OAI.UniqueGamesTheorem.Theorem.exists_binaryGapReduction` and `OAI.UniqueGamesTheorem.theorem11`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Theorem.lean#L8-L30).
- [Comparator challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L228-L235) and its [configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.json), which permits only `propext`, `Quot.sound`, and `Classical.choice`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md).
- OpenAI, *The Unique Games Theorem* (23 September 2026), [Theorem 1.1 and Sections 1.4, 3–7](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Unique-Games-Theorem-September-23-2026/paper.pdf). This is an unrefereed preprint; the checked Lean proof above settles the statement.
