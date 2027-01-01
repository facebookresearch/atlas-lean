# Cellular automaton with communication functions

A cellular automaton
$\langle S, F, A, B, \#, b_l, b_r, \delta\rangle$ has a finite set $S$ of cell states, a set
$F \subseteq S$ of accepting states, a nonempty set $A \subseteq S$ of input symbols (so $S$ is
nonempty too), a set $B$ of communication symbols, a boundary symbol $\#$ that is not in $B$,
communication functions $b_l, b_r : S \to B \cup \{\bot\}$ giving the symbol that a cell in state
$s$ sends to its left and to its right neighbor, $\bot$ meaning that nothing is sent, and a local
transition function $\delta : (B \cup \{\#, \bot\}) \times S \times (B \cup \{\#, \bot\}) \to S$.

The two extra symbols $\#$ and $\bot$ are distinct, neither in $B$. In $\delta(x,s,y)$ the
arguments $x$ and $y$ are the symbols received from the left and right, respectively.

## Sources

- Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse Communication", DCFS 2009, EPTCS 3, pp. 163–172, doi:10.4204/EPTCS.3.15, read in [arXiv:0907.5128v1](https://arxiv.org/abs/0907.5128v1), Section 2, Definition 1 and the transition rule, p. 164.
