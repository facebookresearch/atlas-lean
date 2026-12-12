# Game-dependent exponential parallel repetition, as a statement

This is the statement that for every finite two-player game $G$ with $\omega^*(G)<1$ there are real $c,C>0$ such that for every natural number $n$, including zero,

$$\omega^*(G^{\otimes n})\le C e^{-cn}.$$

The constants may depend on $G$.

Yuen (2016) proved that the entangled value of the repeated game decays at a polynomial rate in $n$ whenever $\omega^*(G)<1$, and wrote that the Quantum Parallel Repetition Conjecture, that this decay is in fact exponential, "remains an important open problem". OpenAI's unrefereed preprint *Ten Advances in Mathematics and Theoretical Computer Science* (version of 6 August 2026) poses this question as the Quantum Parallel Repetition Conjecture and claims an affirmative answer for every finite two-player, one-round entangled game, in Chapter 6, §1 and Theorem 1.1 (pp. 155–156).

Claimed statement: `QuantumParallelRepetition.standardQuantumParallelRepetition` in `openai/ten-proofs` at commit 94bc0feb states this as an exponential bound on the repeated entangled values, with no separate assumption that the answer sets are nonempty.

## Depends on

- [Entangled game value and parallel repetition](entangled-game-value-and-repetition.md)

## Proof depends on

- [Question-distribution-uniform exponential parallel repetition, as a statement](distribution-uniform-exponential-bound.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, unrefereed preprint, version of 6 August 2026, Chapter 6, §1 and Theorem 1.1, pp. 155–156, <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>.
- `openai/ten-proofs` at commit 94bc0feb, [`ComparatorChallenges/G_QuantumParallelRepetition.lean`, lines 130–134](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/G_QuantumParallelRepetition.lean#L130-L134): the claimed formal statement `QuantumParallelRepetition.standardQuantumParallelRepetition`.
- H. Yuen, "A parallel repetition theorem for all entangled games", 43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016), LIPIcs, Article 77, p. 77:2, <https://doi.org/10.4230/LIPIcs.ICALP.2016.77>.
