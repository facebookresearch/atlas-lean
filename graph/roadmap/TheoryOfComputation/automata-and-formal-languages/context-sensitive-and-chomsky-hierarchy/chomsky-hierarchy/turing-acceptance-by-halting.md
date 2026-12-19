# Turing acceptance by halting on the input word

Let $\Sigma$ be a finite nonempty alphabet. A language $L \subseteq \Sigma^*$ is
*Turing-acceptable* (recursively enumerable) if there is a deterministic one-tape
Turing machine that [halts on input](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
$w$ exactly when $w \in L$, for every $w \in \Sigma^*$. There is no condition on the
tape contents at halting.

The machine has a finite set $Q$ of states with start state $q_0$ and halt state $h$,
and a finite tape alphabet $\Gamma$ containing $\Sigma$ and a blank outside $\Sigma$.
Its transition function is

$$
\delta : (Q \setminus \{h\}) \times \Gamma \longrightarrow
\Gamma \times \{\mathrm{L},\mathrm{R}\} \times Q.
$$

Given the current state and the symbol under the head, $\delta$ specifies the symbol
to write in that cell, a move one cell left or right, and the next state. The tape
extends infinitely in both directions. Initially the state is $q_0$ and the tape holds
$w$ with blanks everywhere else. The head scans the first symbol of $w$; for the empty
word it scans a blank on an entirely blank tape. Reaching $h$ ends the run.

## Depends on

- [Halting on an input](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)

## Proof depends on

None.

## Sources

- C. Critchlow and D. Eck, [*Foundations of Computation*](https://math.hws.edu/FoundationsOfComputation/FoundationsOfComputation_2.3.2_6x9.pdf), 2nd ed., version 2.3.2, Hobart and William Smith Colleges, 2011, 6 × 9 edition, §3.1, p. 139 (alphabet); §5.1, pp. 228–229, Definition 5.1, p. 231 (input), pp. 233–234, Definition 5.4 (acceptance); §5.2, pp. 241–242 (terminology).
