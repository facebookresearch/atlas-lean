# A subgroup that generates the group together with the Frattini subgroup is the whole group

Let $G$ be a group whose lattice of subgroups is coatomic: every subgroup of $G$ other than $G$ lies in a maximal
proper subgroup. Let $\Phi(G)$ be the [Frattini subgroup](../../finite-p-groups/frattini-quotients-of-p-groups/frattini-subgroup.md)
of $G$, the intersection of its maximal proper subgroups. If $K$ is a subgroup of $G$ such that $K$ and $\Phi(G)$
together generate $G$, that is $K \vee \Phi(G) = G$, then $K = G$.

## Sources

- Mathlib, [`frattini_nongenerating`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Frattini.lean#L53 "frattini_nongenerating").
