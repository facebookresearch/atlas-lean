# Universality of two-way nondeterministic two-dimensional automata is undecidable

For nondeterministic automata reading a rectangular array of symbols with a head that may only move down or right, no algorithm decides whether every array with at least one row and one column is accepted.

A *two-dimensional word* is a finite rectangular array of symbols from a finite alphabet $\Sigma$, surrounded by a boundary symbol $\#$. A *two-dimensional automaton* $(Q,\Sigma,\delta,q_0,q_{\mathrm{accept}})$ has a finite set of states and a head starting in the upper-left corner; the transition function, a partial function defined on the states other than $q_{\mathrm{accept}}$, maps a state and the symbol under the head to a new state and a move up, down, left or right, and the automaton accepts by entering $q_{\mathrm{accept}}$; it is nondeterministic if $\delta$ maps to sets of such pairs. In a *two-way* two-dimensional automaton the head moves only down or right, so it reads each symbol at most once; in a *three-way* one it moves down, left or right.

**Theorem (Smith and Salomaa).** The universality problem for two-way nondeterministic two-dimensional automata is undecidable (Theorem 10 of arXiv:1904.11100v1).

## Sources

- Taylor J. Smith and Kai Salomaa, "Decision Problems for Restricted Variants of Two-Dimensional Automata", in *Implementation and Application of Automata (CIAA 2019)*, Lecture Notes in Computer Science 11601, 2019, pp. 222–234, doi:[10.1007/978-3-030-23679-3_18](https://doi.org/10.1007/978-3-030-23679-3_18); read in arXiv:1904.11100v1 ([arXiv](https://arxiv.org/abs/1904.11100v1)), whose numbering is used: Section 2 (Definitions 1–3) and Section 4 (Theorem 10).
