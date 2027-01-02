# The group of a 4-frame in a modular lattice

Let $\Phi=(a_\bot,a_1,a_2,a_3,a_4,c_{12},c_{13},c_{14})$ be a [von Neumann 4-frame](von-neumann-frame.md) in a [modular lattice](../modularity-of-a-lattice/modular-lattice.md) $L$. For $i\ne j$ let $G_{ij}=G_{ji}$ be the set of all $x\in L$ with

$$
x\vee a_i=x\vee a_j=a_i\vee a_j,\qquad x\wedge a_i=x\wedge a_j=a_\bot .
$$

For $2\le i<j\le4$ put $c_{ij}=(c_{1i}\vee c_{1j})\wedge(a_i\vee a_j)$, and $c_{ji}=c_{ij}$ for all $i<j$.

1. If $i,j,k$ are distinct, $x\in G_{ij}$ and $y\in G_{jk}$, then $z=(x\vee y)\wedge(a_i\vee a_k)$ is in $G_{ik}$, and $(z\vee y)\wedge(a_i\vee a_j)=x$. Moreover $c_{ij}\in G_{ij}$ for all $i\ne j$.
2. The set $G(\Phi)=G_{12}$ is a group with the unit $c_{12}$ and the operations

$$
\begin{aligned}
x\cdot y&=\bigl(x_{13}\vee y_{32}\bigr)\wedge(a_1\vee a_2),\qquad x_{13}=(x\vee c_{23})\wedge(a_1\vee a_3),\quad y_{32}=(c_{13}\vee y)\wedge(a_2\vee a_3),\\
x^{-1}&=\Bigl(c_{13}\vee\bigl((x_{13}\vee c_{12})\wedge(a_2\vee a_3)\bigr)\Bigr)\wedge(a_1\vee a_2).
\end{aligned}
$$

3. If $c_{12}=a_\bot$, then all entries of $\Phi$ and all elements of $G(\Phi)$ are equal to $a_\bot$.

So every word $w$ in letters $g_1,\dots,g_n$ and their inverses gives a lattice term $\hat w$ in the entries of the frame and in variables for the letters. If relations $r_1=\dots=r_m=1$ between $g_1,\dots,g_n$ imply $w=1$ in all groups, then $\hat r_1=\dots=\hat r_m=c_{12}$ implies $\hat w=c_{12}$ for all elements of $G(\Phi)$, for every 4-frame in every modular lattice.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Von Neumann frames in modular lattices](von-neumann-frame.md)

## Proof depends on

None.

## Expansion

First compare the group with the units of the coordinate ring in the cited section. A good expansion has a separate page for assertion 1 and for the associative law of the partial composition with four different indices.

## Sources

- Christian Herrmann, *On the equational theory of finite modular lattices*, Order 42 (2025), no. 3, 755–784, https://doi.org/10.1007/s11083-025-09707-y, in the numbering of arXiv:2406.04237v5, Section 9 (not read; unverified), for the use of a group given by a frame in this problem.
- The form given here and its proof are derived here.
