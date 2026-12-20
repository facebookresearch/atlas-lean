# Siblings share their level

Let $T$ be a family of clusters with p-values $p_C$ and a level
$q$. The sibling family of $C$ is the set of members of $T$ with the same strict ancestors as $C$,
and Yekutieli's procedure assigns each node the Benjamini–Hochberg cutoff $qk_S/|S|$ of its own
family $S$ ($k_S$ the BH index of the family's p-values) as its level. Let $S$ be the sibling family
of $C$. Then for every $D \in S$, the level assigned to $D$ equals the Benjamini–Hochberg cutoff of
$S$.
