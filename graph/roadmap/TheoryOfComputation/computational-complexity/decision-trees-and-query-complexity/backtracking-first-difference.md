# Backtracking recovers the target prefix despite navigation errors

Fix any infinite target bit path in a binary search tree, and a target prefix length $h$.
Start at the root and take $T$ steps, each appending a branch bit or moving to the parent
(the root is its own parent). On the target path a correct step descends along its next
bit; off it a correct step ascends. If $2e+h\le T$, where $e$ is the number of incorrect
steps, the final address starts with the target's first $h$ bits. Addresses in the run
store their most recent branch first. For first-difference search the target bits name
the nested halves containing the first unequal position; additional bits extend its leaf.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
