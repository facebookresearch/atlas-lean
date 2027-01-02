# A 4-frame is given by four elements

For four elements $p,q,r,s$ of a lattice define, one after the other,

$$
\begin{aligned}
&a_\bot=p\wedge q,\quad a_1=p\wedge(q\vee s),\quad a_4=q\wedge(p\vee s),\quad a_3=q\wedge(a_1\vee r),\quad a_2=p\wedge(a_4\vee r),\\
&c_{14}=s,\quad c_{13}=r\wedge(a_1\vee a_3),\quad c_{24}=r\wedge(a_2\vee a_4),\quad c_{12}=(c_{14}\vee c_{24})\wedge(a_1\vee a_2),
\end{aligned}
$$

and $\Phi=(a_\bot,a_1,\dots,a_4,c_{12},c_{13},c_{14})$. Let $\Sigma_4(p,q,r,s)$ be the finite system of equations between lattice terms which says that $\Phi$ satisfies the equations of a [von Neumann 4-frame](von-neumann-frame.md) and that

$$
p=a_1\vee a_2,\quad q=a_3\vee a_4,\quad r=c_{13}\vee c_{24},\quad c_{24}=(c_{12}\vee c_{14})\wedge(a_2\vee a_4).
$$

In a [modular lattice](../modularity-of-a-lattice/modular-lattice.md) $L$:

1. if $\Sigma_4(p,q,r,s)$ holds, then $\Phi$ is a 4-frame;
2. for every 4-frame $\Psi=(b_\bot,b_1,\dots,b_4,d_{12},d_{13},d_{14})$ in $L$, with $d_{24}=(d_{12}\vee d_{14})\wedge(b_2\vee b_4)$, the elements $p=b_1\vee b_2$, $q=b_3\vee b_4$, $r=d_{13}\vee d_{24}$ and $s=d_{14}$ satisfy $\Sigma_4(p,q,r,s)$, and $\Phi=\Psi$.

So the 4-frames of $L$ are exactly the tuples $\Phi$ given by the solutions of $\Sigma_4$, and $p,q,r,s$ are recovered from $\Phi$.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Von Neumann frames in modular lattices](von-neumann-frame.md)

## Proof depends on

- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md), item 1, for $c_{12}$

## Expansion

- Source check: compare the four elements with those of the section of the source below.

## Sources

- Christian Herrmann, *On the equational theory of finite modular lattices*, Order 42 (2025), no. 3, 755–784, https://doi.org/10.1007/s11083-025-09707-y, Section 9 (not read; unverified), for a reduction to five generators, as background. The statement in this form and its proof are derived here.
