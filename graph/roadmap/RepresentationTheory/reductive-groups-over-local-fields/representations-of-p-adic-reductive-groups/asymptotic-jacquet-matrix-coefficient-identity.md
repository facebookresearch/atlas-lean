# Asymptotic Jacquet identity for matrix coefficients

Let $G=\mathbf G(F)$, where $\mathbf G$ is a connected reductive group over a non-archimedean local field $F$. Fix a [minimal parabolic subgroup](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) $P_\emptyset$, with simple roots $\Delta$ and split torus $A_\emptyset$. Let $(\pi,V)$ be an [admissible representation](smooth-representations-of-p-adic-groups.md) and $(\widetilde\pi,\widetilde V)$ its smooth contragredient, with pairing $\langle\, ,\,\rangle$.

For every subset $\Theta\subseteq\Delta$, put $P_\Theta=M_\Theta N_\Theta$, and let $N_\Theta^{-}$ be the unipotent radical of the opposite parabolic [subgroup](../../../GroupTheory/group-basics/subgroup.md) with Levi subgroup $M_\Theta$. For every $v\in V$ and $\widetilde v\in\widetilde V$, let $u\in V_{N_\Theta}$ and $\widetilde u\in\widetilde V_{N_\Theta^{-}}$ be their [Jacquet images](parabolic-induction-and-jacquet-functors.md). Put $A_\emptyset^{-}=\{a\in A_\emptyset:|\alpha(a)|\le1$ for every $\alpha\in\Delta\}$. There is $\epsilon>0$ such that every $a\in A_\emptyset^{-}$ satisfying $|\alpha(a)|\leq\epsilon$ for every $\alpha\in\Delta\setminus\Theta$ obeys

$$
\langle\pi(a)v,\widetilde v\rangle
=
\langle\pi_{N_\Theta}(a)u,\widetilde u\rangle_{N_\Theta},
$$

where the right-hand side uses the [canonical Jacquet pairing](canonical-jacquet-pairing.md).

## Depends on

- [Smooth and admissible representations of p-adic groups](smooth-representations-of-p-adic-groups.md)
- [Parabolic induction and Jacquet functors](parabolic-induction-and-jacquet-functors.md)
- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md)
- [Invariance and non-degeneracy of the canonical Jacquet pairing](canonical-jacquet-pairing.md)

## Proof depends on

None.

## Expansion

- Let $K_0$ be a [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) open subgroup with an Iwahori factorization relative to every parabolic subgroup containing $P_\emptyset$. Prove that for $v\in V^{K_0}$ there is $\epsilon>0$ such that $\pi(K_0aK_0)v$ is a canonical lift of its image in $V_{N_\Theta}$ whenever $a\in A_\emptyset^{-}$ satisfies $|\alpha(a)|\le\epsilon$ for every $\alpha\in\Delta\setminus\Theta$ (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, Lemma 4.3.2).

## Sources

- W. Casselman, [*Introduction to the theory of admissible representations of p-adic reductive groups*](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf), draft dated 1 May 1995: §4.3, Theorem 4.3.3.
