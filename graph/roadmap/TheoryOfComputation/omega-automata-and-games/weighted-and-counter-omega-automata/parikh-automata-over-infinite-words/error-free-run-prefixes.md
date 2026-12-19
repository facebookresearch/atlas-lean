# Error-free prefixes of a two-counter run

Let $M$ be a decrement-guarded two-counter machine with $k$ lines. Let $w$ be a nonempty finite word over its line numbers $0,\ldots,k-1$, with first letter $0$. The word $w$ is a prefix of the line-number sequence of the run from line $0$ with both counters zero if and only if no position of $w$ with a following letter has a [step error](line-number-step-errors.md). A word of length one has no such position; a prefix may end in the stop line.

## Proof sketch

In the absence of an error, induction identifies the configuration at position $n$: its line is $w_n$, and each counter is the number of its increments minus the number of its decrements **strictly before** $n$. The guard ensures that an executed decrement is on a positive counter. The step test therefore selects the actual successor. Conversely, consecutive lines of the actual run pass the step test with those same counts.

## Depends on

- [Step errors in line-number traces of guarded two-counter machines](line-number-step-errors.md)

## Proof depends on

No further prerequisites.

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, [“Parikh Automata over Infinite Words”](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, Appendix A, Lemma 20 and its proof, p. 40:17.
