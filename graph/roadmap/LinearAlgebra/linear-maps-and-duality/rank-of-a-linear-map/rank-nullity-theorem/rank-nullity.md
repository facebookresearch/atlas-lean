# Rank–nullity theorem

Let $V$ and $W$ be vector spaces over $\mathbb F$, where $\mathbb F$ is $\mathbb R$ or $\mathbb C$, with $V$
finite-dimensional, and let $T \colon V \to W$ be a linear map. Then the range
$\operatorname{range} T = \{Tv : v \in V\}$ is finite-dimensional, and

$$\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T,$$

where $\operatorname{null} T = \{v \in V : Tv = 0\}$ is the null space of $T$, a subspace of $V$.

## Proof

Let $u_1, \dots, u_m$ be a basis of $\operatorname{null} T$, which is finite-dimensional as a subspace of $V$. Extend it
to a linearly independent set of vectors of $V$ that spans $V$. This set is finite, since in a space spanned by finitely
many vectors a linearly independent family has at most as many members as the spanning set, the field $\mathbb F$ having
the strong rank condition; so it is a basis $u_1, \dots, u_m, v_1, \dots, v_n$ of $V$, and $\dim V = m + n$. Every
$Tu_k$ is $0$, so the vectors $Tv_1, \dots, Tv_n$ span $\operatorname{range} T$, which is therefore finite-dimensional.
They are linearly independent: if $c_1 Tv_1 + \dots + c_n Tv_n = 0$, then $c_1 v_1 + \dots + c_n v_n$ lies in
$\operatorname{null} T$, so it is a linear combination of $u_1, \dots, u_m$, and the linear independence of the basis of
$V$ forces every $c_j$ to be $0$. Hence $Tv_1, \dots, Tv_n$ is a basis of $\operatorname{range} T$, and
$\dim \operatorname{range} T = n = \dim V - m$.

## Sources

- S. Axler, *Linear Algebra Done Right*, 4th ed., 3.21 (version read: the open-access PDF dated 4 November 2026).
