# Nilpotence modulo the Frattini subgroup lifts

Let $G$ be a finite group with Frattini subgroup $\Phi(G)$, the intersection of its maximal subgroups, and let $N$ be a normal subgroup of $G$ with $\Phi(G) \le N$. If $N/\Phi(G)$ is nilpotent, then $N$ is nilpotent.

## Depends on

- [Frattini subgroup](../../finite-p-groups/frattini-quotients-of-p-groups/frattini-subgroup.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)

## Proof depends on

- [Frattini's argument](../../commutators-and-engel-conditions/criteria-for-nilpotency/finite-nilpotent-groups/frattini-argument.md): applied in the normal subgroup $P\Phi(G)$ of $G$ to its Sylow subgroup $P$, for $P$ a Sylow subgroup of $N$.
- [Characterizations of finite nilpotent groups](../../commutators-and-engel-conditions/criteria-for-nilpotency/finite-nilpotent-groups/characterizations-of-finite-nilpotent-groups.md): a finite group is nilpotent exactly when every Sylow subgroup is normal.

The nongenerator property of the Frattini subgroup: a subgroup $K$ with $K \vee \Phi(G) = G$ is $G$ itself when every proper subgroup lies in a maximal one, as for finite $G$; it is `frattini_nongenerating` in mathlib's `Mathlib.GroupTheory.Frattini`.

## Sources

- David A. Craven, *The Theory of p-Groups*, Hilary Term 2008, [author-hosted notes](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/pgroups.pdf), Theorem 2.19.
