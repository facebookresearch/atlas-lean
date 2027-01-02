# Counting tuples with local restrictions

Let $I$ be a finite index set with decidable equality. For each $i\in I$, let $A_i$ be
a finite subset of a set $E_i$. The number of tuples $(x_i)_{i\in I}$ with $x_i\in A_i$
for every $i$ is

$$
\prod_{i\in I}|A_i|.
$$

The ambient sets $E_i$ may differ and need not be finite. An empty index set gives
one tuple; an empty $A_i$ gives none.

## Sources

- Mathlib, [`Fintype.card_piFinset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L126-L127 "Fintype.card_piFinset").
