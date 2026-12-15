# Invariance and non-degeneracy of the canonical Jacquet pairing

Let $G=\mathbf G(F)$, where $\mathbf G$ is a connected reductive group over a non-archimedean local field $F$. Fix a [minimal parabolic subgroup](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) $P_\emptyset$ and a parabolic [subgroup](../../../GroupTheory/group-basics/subgroup.md) $P=MN$ containing it. Let $N^{-}$ be the unipotent radical of the opposite parabolic subgroup with Levi subgroup $M$. Let $(\pi,V)$ be an [admissible representation](smooth-representations-of-p-adic-groups.md), and let $(\widetilde\pi,\widetilde V)$ be its smooth contragredient. Write $(\pi_N,V_N)$ and $(\widetilde\pi_{N^{-}},\widetilde V_{N^{-}})$ for their [Jacquet modules](parabolic-induction-and-jacquet-functors.md). Let $A$ be the split centre of $M$, $A^{-}=\{a\in A:|\alpha(a)|\le1$ for every root $\alpha$ of $A$ in $N\}$, and $A^{-}(\epsilon)=\{a\in A^{-}:|\alpha(a)|\le\epsilon$ for every such $\alpha\}$ for $0<\epsilon\le1$.

The canonical bilinear form

$$
\langle\, ,\,\rangle_N:V_N\times\widetilde V_{N^{-}}\longrightarrow\mathbb C
$$

is non-degenerate in both arguments and satisfies

$$
\langle\pi_N(m)u,\widetilde\pi_{N^{-}}(m)\widetilde u\rangle_N
=
\langle u,\widetilde u\rangle_N
$$

for every $m\in M$, $u\in V_N$ and $\widetilde u\in\widetilde V_{N^{-}}$.

## Depends on

- [Smooth and admissible representations of p-adic groups](smooth-representations-of-p-adic-groups.md)
- [Parabolic induction and Jacquet functors](parabolic-induction-and-jacquet-functors.md)
- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md)

## Proof depends on

None.

## Expansion

- Define the canonical lift of $u\in V_N^{M_0}$ with respect to a [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) open subgroup $K_0$ with an Iwahori factorization: its preimage in $\pi(K_0aK_0)V^{K_0}$ for $a\in A^{-}$ with $|\alpha(a)|$ small enough for every root $\alpha$ in $N$ (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §4.2).
- Define the canonical bilinear form by $\langle u,\widetilde u\rangle_N=\langle v,\widetilde v\rangle$ for canonical lifts $v,\widetilde v$ of $u,\widetilde u$ (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §4.2).
- Prove that for $v\in V$ and $\widetilde v\in\widetilde V$ with images $u\in V_N$ and $\widetilde u\in\widetilde V_{N^{-}}$ there is $\epsilon>0$ with $\langle\pi(a)v,\widetilde v\rangle=\langle\pi_N(a)u,\widetilde u\rangle_N$ for all $a\in A^{-}(\epsilon)$, and that this property determines the form (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, Proposition 4.2.3).
- Prove that a vector $v\in V^{K_0}$ with $\langle v,\widetilde v\rangle=0$ for every $\widetilde v\in\widetilde V^{K_0}$ is zero (used without proof in Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, proof of Theorem 4.2.4).

## Sources

- W. Casselman, [*Introduction to the theory of admissible representations of p-adic reductive groups*](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf), draft dated 1 May 1995: §4.2, Theorem 4.2.4.
