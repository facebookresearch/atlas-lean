# Level-compact modules

Let $G$ be a group with a topology and let $A$ be an abelian topological group on which $G$ acts by continuous
group automorphisms. For a subgroup $H \subseteq G$, write $A^H$ for the subgroup of the elements of $A$ that every
element of $H$ fixes. A *level-compact structure* on $A$ is, for each open subgroup $U \subseteq G$, a topology on
$A^U$, not necessarily the one induced by $A$, that makes $A^U$ a compact Hausdorff topological group, such that for
all open subgroups $U$ and $V$ and all $\sigma \in G$ with $V \subseteq \sigma U \sigma^{-1}$ the map

$$
\sigma \colon A^U \longrightarrow A^V, \qquad a \longmapsto \sigma a,
$$

is continuous. For a profinite group $G$, a *level-compact $G$-module* is a discrete $G$-module $A$, an abelian
group with the discrete topology on which $G$ acts continuously, together with a level-compact structure on $A$.
The source states the definition in that setting.

## Remarks

The source's claims beyond the statement above. Neukirch–Schmidt–Wingberg, the remark after Definition (1.9.10),
p. 91: "In particular, for $V \subseteq U$, the group $A^U$ carries the subgroup topology of $A^V$ with respect to
the inclusion $A^U \subseteq A^V$, and the norm map $N_{U/V} \colon A^V \to A^U$ is continuous." That the
[inclusion of invariants is a closed embedding](../is-closed-embedding-inclusion.md) gives the first of these claims.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §9, Definition (1.9.10) and the
  remark after it, p. 91:

  > (1.9.10) Definition. Let $G$ be a profinite group. A level-compact $G$-module is a discrete $G$-module $A$ which
  > is endowed with the following additional topological structure: For each open subgroup $U \subseteq G$ the group
  > $A^U$ carries a compact group topology, such that for all open subgroups $U$ and $V$ and all $\sigma \in G$ with
  > $V \subseteq \sigma U \sigma^{-1}$, the natural map $\sigma \colon A^U \longrightarrow A^V$, $a \longmapsto \sigma a$,
  > is continuous.
  >
  > In particular, for $V \subseteq U$, the group $A^U$ carries the subgroup topology of $A^V$ with respect to the
  > inclusion $A^U \subseteq A^V$, and the norm map $N_{U/V} \colon A^V \to A^U$ is continuous.
