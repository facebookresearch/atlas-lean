# A two-stage grammar for matched binary runs

Write $S$ for the start symbol and $T$
for the other nonterminal. The productions are $S\to 0S1\mid T$ and $T\to1T0\mid\varepsilon$.
The outer nonterminal and the terminal zero are both encoded by `false` in their respective types.

## Sources

- Grammar chosen here for Jeff Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(o), p. 19 (PDF p. 100).
