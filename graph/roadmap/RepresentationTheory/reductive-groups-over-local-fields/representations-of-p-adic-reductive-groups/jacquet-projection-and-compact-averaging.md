# Jacquet projection and [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) averaging

Let $G=\mathbf G(F)$, where $\mathbf G$ is a connected reductive group over a non-archimedean local field $F$. Fix a [minimal parabolic subgroup](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) $P_\emptyset$ and a parabolic [subgroup](../../../GroupTheory/group-basics/subgroup.md) $P=MN$ containing it. Let $(\pi,V)$ be an [admissible representation](smooth-representations-of-p-adic-groups.md) of $G$. Let $K_0$ be a compact open subgroup with [Iwahori factorization](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) $K_0=N_0M_0N_0^{-}$ relative to $P$, and normalize [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md) on $G$ so that $K_0$ has measure $1$. Write $P^{K_0}$ for averaging over $K_0$, and $q_N:V\to V_N$ for the [Jacquet quotient](parabolic-induction-and-jacquet-functors.md), with induced action $\pi_N$.

Let $A$ be the split centre of $M$ and $A^{-}=\{a\in A:|\alpha(a)|\le1$ for every root $\alpha$ of $A$ in $N\}$. For every $v\in V^{K_0}$ and every $a\in A^{-}$,

$$
q_N\bigl(P^{K_0}(\pi(a)v)\bigr)=\pi_N(a)q_N(v).
$$

## Depends on

- [Smooth and admissible representations of p-adic groups](smooth-representations-of-p-adic-groups.md)
- [Parabolic induction and Jacquet functors](parabolic-induction-and-jacquet-functors.md)
- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

None.

## Expansion

- Prove that if $v\in V$ is fixed by $M_0N_0^{-}$, then $P^{K_0}(v)$ equals the average $P^{N_0}(v)$ of $v$ over $N_0$ and $v-P^{K_0}(v)$ lies in $V(N_0)$ (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, Theorem 3.3.4).
- Prove that $\pi(a)v$ is fixed by $M_0N_0^{-}$ for every $v\in V^{K_0}$ and $a\in A^{-}$ (used without proof in Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, proof of Lemma 4.1.1).

## Sources

- W. Casselman, [*Introduction to the theory of admissible representations of p-adic reductive groups*](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf), draft dated 1 May 1995: §4.1, Lemma 4.1.1.
