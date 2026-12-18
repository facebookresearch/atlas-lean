# Uniform chamberwise Jacquet identity

Let $G=\mathbf G(F)$, where $\mathbf G$ is a connected reductive group over a non-archimedean local field $F$. Fix a [minimal parabolic subgroup](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) $P_\emptyset$, with simple roots $\Delta$ and split torus $A_\emptyset$. Let $(\pi,V)$ be an [admissible representation](smooth-representations-of-p-adic-groups.md) and $(\widetilde\pi,\widetilde V)$ its smooth contragredient, with pairing $\langle\, ,\,\rangle$. Fix $v\in V$ and $\widetilde v\in\widetilde V$.

For each subset $\Theta\subseteq\Delta$, write $P_\Theta=M_\Theta N_\Theta$, let $N_\Theta^{-}$ be the unipotent radical of the opposite parabolic [subgroup](../../../GroupTheory/group-basics/subgroup.md) with Levi subgroup $M_\Theta$, and let $u_\Theta\in V_{N_\Theta}$ and $\widetilde u_\Theta\in\widetilde V_{N_\Theta^{-}}$ be the [Jacquet images](parabolic-induction-and-jacquet-functors.md) of $v$ and $\widetilde v$. For $0<\epsilon\leq1$, set

$$
{}^\Theta A_\emptyset^{-}(\epsilon)
=
\left\{
a\in A_\emptyset:
\begin{array}{ll}
|\alpha(a)|\leq\epsilon & \text{for every }\alpha\in\Delta\setminus\Theta,\\
\epsilon<|\alpha(a)|\leq1 & \text{for every }\alpha\in\Theta
\end{array}
\right\}.
$$

There is a single $\epsilon\in(0,1]$ such that for every $\Theta\subseteq\Delta$ and every $a\in{}^\Theta A_\emptyset^{-}(\epsilon)$,

$$
\langle\pi(a)v,\widetilde v\rangle
=
\langle\pi_{N_\Theta}(a)u_\Theta,\widetilde u_\Theta\rangle_{N_\Theta},
$$

where the right-hand side uses the [canonical Jacquet pairing](canonical-jacquet-pairing.md).

## Depends on

- [Smooth and admissible representations of p-adic groups](smooth-representations-of-p-adic-groups.md)
- [Parabolic induction and Jacquet functors](parabolic-induction-and-jacquet-functors.md)
- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md)
- [Invariance and non-degeneracy of the canonical Jacquet pairing](canonical-jacquet-pairing.md)

## Proof depends on

- [Asymptotic Jacquet identity for matrix coefficients](asymptotic-jacquet-matrix-coefficient-identity.md)

## Sources

- W. Casselman, [*Introduction to the theory of admissible representations of p-adic reductive groups*](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf), draft dated 1 May 1995: §4.3, Corollary 4.3.4 and the definition immediately preceding it.
