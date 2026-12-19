# A Parikh automaton checking the penultimate instruction

Given a decrement-guarded two-counter machine $M$ with $k$ lines, one can construct a deterministic finite-word Parikh automaton $P_M$ over the alphabet $\{0,\ldots,k-1\}$. It accepts precisely the empty word, the one-letter word $0$, and the words $w$ of length at least two with no [step error](line-number-step-errors.md) at position $|w|-2$ (positions start at zero). In the last case it checks that one step, not the entire computation: an earlier error does not by itself cause rejection.

## Proof sketch

The finite control remembers the previous line. Four coordinates count increments and decrements of the two counters through the penultimate letter, ignoring the last one. Two auxiliary coordinates encode the branch test for the last pair of letters. The semilinear constraint compares the counts for the tested counter; the finite control checks the line following an increment or decrement, rules out stop as the penultimate instruction, and handles words of length less than two.

## Depends on

- [Step errors in line-number traces of guarded two-counter machines](line-number-step-errors.md)
- [Parikh automata and their transition vectors](parikh-automata-over-infinite-words.md)

## Proof depends on

No further prerequisites.

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, [“Parikh Automata over Infinite Words”](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, §2, p. 40:4 (finite-word acceptance), and Appendix A, construction in the proof of Lemma 21, pp. 40:17–40:18.
