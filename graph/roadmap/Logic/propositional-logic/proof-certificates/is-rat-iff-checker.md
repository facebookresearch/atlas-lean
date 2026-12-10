# The LRAT RAT condition retaining the pivot

A clause $C$ is RAT on $p$ with respect to
$F$ exactly when $p \in C$ and, for every $D \in F$ containing $\bar p$,
$C \cup (D \setminus \{\bar p\})$ is RUP with respect to $F$. The list on the right appends the
literals of $D$ other than $\bar p$ to all of $C$, including the pivot.
This is the pivoted test of *Efficient Certified RAT Verification*, §2, not the separate AT
branch or a claim about which hint sequences the executable checker accepts.
