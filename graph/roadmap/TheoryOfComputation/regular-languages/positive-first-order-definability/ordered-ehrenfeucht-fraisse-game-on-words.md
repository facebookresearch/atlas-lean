# The ordered Ehrenfeucht–Fraïssé game on two words

Fix a finite partially ordered alphabet $(A,\leq_A)$, words $u,v\in A^*$ and a number of rounds $n\in\mathbb N$. Start with no tokens. In each round Spoiler chooses a position in either word and Duplicator must choose a position in the other word. Keep all the pairs of positions played. Write $(x_i,y_i)$ for the $i$th pair, with $x_i$ in $u$ and $y_i$ in $v$, regardless of which word Spoiler chose.

A position of the game is valid precisely when $u[x_i]\leq_A v[y_i]$ for every pair, and $x_i\leq x_j$ if and only if $y_i\leq y_j$ for all played indices $i,j$. An invalid response loses immediately. Write $u\preceq_n v$ if Duplicator has a strategy to maintain validity through all $n$ rounds.

## Depends on

None.

## Proof depends on

None.

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §3.3, p. 7:7, rules of the ordered game.
