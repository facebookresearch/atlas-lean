# Closed subgroups as intersections of open subgroups

Let $G$ be a compact topological group with a basis of clopen sets, meaning sets that are both open and closed. For every closed subgroup $H\leq G$,

$$
H=\bigcap_{K\in\mathcal U_H} K,
\qquad
\mathcal U_H=\{K\leq G : K\text{ is open in }G,\ H\subseteq K\}.
$$

Neither $H$ nor the open subgroups $K$ are required to be normal.

## Sources

- Mathlib, [`ProfiniteGrp.closedSubgroup_eq_sInf_open`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ClopenNhdofOne.lean#L65 "ProfiniteGrp.closedSubgroup_eq_sInf_open").
