# In a completely distributive lattice a meet of joins is the join over choice functions

Let $L$ be a completely distributive lattice, $I$ an indexing sort (a type or a proposition), and $J_i$ an indexing sort for each $i\in I$. For values $x_{ij}\in L$, the meet over $i$ of the joins over $j\in J_i$ equals the join, over all choices $g$ with $g(i)\in J_i$, of the meets of $x_{i,g(i)}$ over $i$. Empty joins are bottom and empty meets are top: if any $J_i$ is empty there is no choice function, while for empty $I$ the empty choice is unique.

## Idea

Think of the $x_{ij}$ as entries in rows. Each term on the right chooses one entry per row before taking their meet; no single choice has to attain the join of its row.

## Statements

- [In a completely distributive lattice a meet of joins is the join over choice functions (`iInf_iSup_eq`)](in-a-completely-distributive-lattice-a-meet-of-j.md).
