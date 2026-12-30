# Iterates of the box operator of a relation and paths

Let $R$ be a binary relation on a set $W$. For $X\subseteq W$ let

$$
\Box X=\{w\in W:\text{for all }v\in W,\ w\,R\,v\text{ implies }v\in X\},
$$

and let $\Box^0X=X$ and $\Box^{k+1}X=\Box(\Box^kX)$. A *path* of length $k\ge0$ from $w$ to $v$ is a sequence $w=w_0,w_1,\dots,w_k=v$ in $W$ with $w_{j}\,R\,w_{j+1}$ for $0\le j<k$; it may repeat elements.

1. $\Box\bigl(\bigcap_jX_j\bigr)=\bigcap_j\Box X_j$ for every family $(X_j)$ of subsets of $W$, with $\Box W=W$ for the empty family. So $X\subseteq Y$ implies $\Box X\subseteq\Box Y$.
2. For every $k\ge0$, $\Box^kX$ is the set of the $w\in W$ from which every path of length $k$ ends in $X$.
3. $\bigcap_{k\ge1}\Box^kX$ is the set of the $w\in W$ from which every path of positive length ends in $X$, and it is the greatest fixed point under inclusion of the map $Y\mapsto\Box(X\cap Y)$. The set $\bigcap_{k\ge0}\Box^kX$ is the set of the $w\in W$ from which every path, of length zero or more, ends in $X$, and it is the greatest fixed point of the map $Y\mapsto X\cap\Box Y$.

For a group $G$ of agents of an epistemic model, let $R_G$ be the union of the agents' accessibility relations, [one accessibility step by a group member](../group-rel.md). For $R=R_G$, $\Box X$ is the event that everyone in $G$ knows $X$, the one-step event `Cslib.Epistemic.everyoneKnows` of the module `CSLibExt.Logics.Epistemic.CommonKnowledgeStages`, and the two sets of item 3 are the two versions of [common knowledge](greatest-fixed-point.md) of $X$.

## Depends on

- [Greatest fixed point of a monotone map](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [Greatest fixed points by iteration for maps that preserve infima](../../../../../Order/fixed-points-domain-theory/iteration-for-maps-that-preserve-infima.md), for the complete lattice of the subsets of $W$
- [First step of a positive-length path](first-step-of-a-positive-length-path.md), for the induction on the length

## Expansion

Look for the statement in a textbook on modal or epistemic logic and cite it with an exact locator.

## Sources

- J. Y. Halpern and Y. Moses, *Knowledge and common knowledge in a distributed environment*, Journal of the ACM 37(3) (1990), 549–587, §6 (not read; unverified): background, for iterated knowledge of a group and paths.
- The statement for an arbitrary relation and its proof are derived here.
