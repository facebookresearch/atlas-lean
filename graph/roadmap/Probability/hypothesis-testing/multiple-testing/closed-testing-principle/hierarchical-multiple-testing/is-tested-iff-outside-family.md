# Whether a cluster is tested depends only on the p-values outside its sibling family

Let $T$
be a family of clusters with p-values $p_C$ and a level $q$. The sibling family of $C$ is the set of
members of $T$ with the same strict ancestors as $C$; Yekutieli's procedure tests each node at the
Benjamini–Hochberg cutoff $qk_S/|S|$ of its family $S$ ($k_S$ the BH index of the family's p-values)
and rejects a node when it and all its ancestors in $T$ pass their levels; a node is tested when
every strict ancestor passed its level. Let $S$ be the sibling family of $C$. Then $C$ is tested
under $p$ if and only if $C$ is tested under the p-values that agree with $p$ on $T \setminus S$ and
vanish elsewhere.
