# Encoding weighted containment by unit counter steps

The weighted-automaton reduction for trace inclusion compares words first by their accumulated weights and then by the traces of two nets started at counter zero. Its two interfaces are the weights on input letters and the observable suffix used to compare counter values.

## Expansion

- Specify the passage from the complete minimum-cost automata of Almagor, Boker and Kupferman to the single-initial-state maximum-reward convention of Hofman, Mayr and Totzke. Account for the initial states, the comparison direction and the words on which values are taken.
- Give an effective construction of two finite nets with effects in $\{-1,0,1\}$. Establish both directions: a word violating the weighted comparison yields a trace of the first process missing from the second, and containment makes every trace of the first process matchable. The latter includes traces that stop partway through any encoding of an input letter.

## Depends on

- [Weighted automata over a semiring](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/weighted-automata-over-a-semiring.md)
- [Maximum reward of a word in a finite automaton](maximum-reward-of-a-word.md)
- [Finite traces of a one-counter net process](finite-traces-of-a-net-process.md)

## Proof depends on

None.

## Sources

- P. Hofman, R. Mayr and P. Totzke, [“Decidability of weak simulation on one-counter nets”](https://doi.org/10.1109/LICS.2013.26), LICS 2013, pp. 203–212; [extended version](https://arxiv.org/abs/1304.4104v2), §2, Definition 1, and §7, Definition 19 and the proof of Theorem 20.
- S. Almagor, U. Boker and O. Kupferman, [“What’s decidable about weighted automata?”](https://doi.org/10.1016/j.ic.2020.104651), *Information and Computation* 282 (2022), 104651; [authors’ text](https://faculty.runi.ac.il/udiboker/files/abk20.pdf), §2 and the proof of Theorem 4.2.
