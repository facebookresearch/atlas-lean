# Question-distribution-uniform exponential parallel repetition, as a statement

This is the statement that there is an absolute real $c>0$ such that for every finite two-player, one-round game $G$ with nonempty answer sets $A,B$, an arbitrary joint question distribution and gap $\epsilon=1-\omega^*(G)>0$, and every positive integer $n$,

$$\omega^*(G^{\otimes n})\le \exp\!\left(-c\frac{\epsilon^{13}}{\epsilon+\log(|A||B|)}\,n\right).$$

The logarithm is natural, and $c$ does not depend on the game; no product or uniformity assumption is made on the question distribution.

Yuen (2016) proved that the entangled value of the repeated game decays at a polynomial rate in $n$ whenever $\omega^*(G)<1$, and wrote that the Quantum Parallel Repetition Conjecture, that this decay is in fact exponential, "remains an important open problem". OpenAI claims the statement above in its unrefereed preprint *Ten Advances in Mathematics and Theoretical Computer Science* (version of 6 August 2026), Chapter 6, Theorem 1.1 (pp. 155–156).

Claimed statement: `QuantumParallelRepetition.distributionUniformExponential` in `openai/ten-proofs` at commit 94bc0feb states this, with the entangled value and the repeated game as defined in that development.

## Depends on

- [Entangled game value and parallel repetition](entangled-game-value-and-repetition.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, unrefereed preprint, version of 6 August 2026, Chapter 6, Theorem 1.1, pp. 155–156, <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>.
- `openai/ten-proofs` at commit 94bc0feb, [`ComparatorChallenges/G_QuantumParallelRepetition.lean`, lines 112–127](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/G_QuantumParallelRepetition.lean#L112-L127): the claimed formal statement `QuantumParallelRepetition.distributionUniformExponential`.
- H. Yuen, "A parallel repetition theorem for all entangled games", 43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016), LIPIcs, Article 77, p. 77:2, <https://doi.org/10.4230/LIPIcs.ICALP.2016.77>.
