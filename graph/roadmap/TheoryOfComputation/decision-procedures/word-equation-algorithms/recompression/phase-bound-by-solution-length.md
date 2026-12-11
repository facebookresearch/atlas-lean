# A logarithmic phase bound in the solution length

Let $S$ be a length-minimal solution of a word equation $U=V$: among solutions nonempty on the occurring variables it minimizes $N=|S(U)|$. For appropriate nondeterministic choices, `WordEqSat` accepts after $O(\log N)$ phases. This is an asymptotic bound on an accepting run, not on every sequence of guesses. Algorithm 7 tests the remaining equation directly when both sides have length at most one.

Jeż invokes the progress of the tracked solution word. This accepting-run bound does not assert a phase estimate for every nonerasing solution.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [One phase of recompression](phase.md)
- [Length-minimal solution of a word equation](../minimal-solutions/length-minimal-solution.md)

## Proof depends on

- [Proof obligation: progress along an accepting recompression run](solution-progress-in-basic-recompression.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, Lemma 10 and its proof from Claim 1, first item; Algorithm 7 for the stopping test.
