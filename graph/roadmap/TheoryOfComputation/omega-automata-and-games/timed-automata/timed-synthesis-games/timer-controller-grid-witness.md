# A winning Timer controller supplies a sampled counterexample

Let $A$ be a nondeterministic one-clock Büchi automaton over a finite alphabet $S$. Give Timer the alphabet $S$, give Monitor just one possible reply, and make Monitor's winning condition acceptance by $A$ of Timer's timed word, ignoring that reply. If Timer has a winning controller in this game, there are a positive rational granularity $\delta$ and an infinite timed word rejected by $A$ all of whose timestamps are nonnegative integer multiples of $\delta$.

## Proof idea

The controller's initial output and its finitely many transitions use only finitely many rational delays. As in the forward direction of Lasota, Lehaut, Parreaux and Piórkowski's reduction, take a common rational time unit for these delays. All partial sums lie on that grid. The sole sequence of Monitor replies gives a play of the winning controller, so its word is outside $L(A)$.

## Depends on

- [Controllers in Timer–Monitor games](timer-monitor-controllers.md)
- [One-clock automata on rational timed words](rational-one-clock-specifications.md)

## Proof depends on

None.

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §3, Theorem 6, first implication of the proof on p. 64:8; Theorem 15 in [arXiv:2601.04902v1](https://arxiv.org/abs/2601.04902v1).
