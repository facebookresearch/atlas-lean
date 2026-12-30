# A 4-frame with two elements of its group is given by five elements

For five elements $p,q,r,s,x$ of a lattice define, one after the other,

$$
\begin{aligned}
&a_\bot=p\wedge q,\quad a_1=p\wedge(q\vee s),\quad a_4=q\wedge(p\vee s),\quad a_3=q\wedge(a_1\vee r),\quad a_2=p\wedge(a_4\vee r),\\
&c_{14}=s,\quad c_{13}=r\wedge(a_1\vee a_3),\quad c_{24}=r\wedge(a_2\vee a_4),\quad c_{12}=(c_{14}\vee c_{24})\wedge(a_1\vee a_2),\\
&g=x\wedge(a_1\vee a_2),\quad h'=x\wedge(a_3\vee a_4),\quad h=\Bigl(\bigl((c_{13}\vee h')\wedge(a_1\vee a_4)\bigr)\vee c_{24}\Bigr)\wedge(a_1\vee a_2),
\end{aligned}
$$

and $\Phi=(a_\bot,a_1,\dots,a_4,c_{12},c_{13},c_{14})$. Let $\Sigma(p,q,r,s,x)$ be the finite system of equations between lattice terms which says that $\Phi$ satisfies the equations of a [von Neumann 4-frame](von-neumann-frame.md), that

$$
p=a_1\vee a_2,\quad q=a_3\vee a_4,\quad r=c_{13}\vee c_{24},\quad x=g\vee h',\quad c_{24}=(c_{12}\vee c_{14})\wedge(a_2\vee a_4),
$$

and that $g\vee a_i=a_1\vee a_2$, $g\wedge a_i=a_\bot$ for $i=1,2$ and $h'\vee a_i=a_3\vee a_4$, $h'\wedge a_i=a_\bot$ for $i=3,4$. In a [modular lattice](../modularity-of-a-lattice/modular-lattice.md) $L$:

1. if $\Sigma(p,q,r,s,x)$ holds, then $\Phi$ is a 4-frame, and $g$ and $h$ are elements of [its group](group-of-a-four-frame.md) $G(\Phi)$;
2. for every 4-frame $\Psi$ in $L$ and all $g_0,h_0\in G(\Psi)$ there are $p,q,r,s,x\in L$ with $\Sigma(p,q,r,s,x)$, $\Phi=\Psi$, $g=g_0$ and $h=h_0$.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Von Neumann frames in modular lattices](von-neumann-frame.md)
- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md)

## Proof depends on

- [A 4-frame is given by four elements](four-frame-from-four-elements.md), for the frame, which needs only $p,q,r,s$
- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md): the partial composition and its associative law

## Expansion

The frame, which needs only $p,q,r,s$, has a page of its own, listed first under Proof depends on. What is left is the part on $x$: the two elements $g$ and $h$ of the group, and that every pair of elements of the group arises. A source check compares the five elements with those of the cited section.

## Sources

- Christian Herrmann, *On the equational theory of finite modular lattices*, Order 42 (2025), no. 3, 755–784, https://doi.org/10.1007/s11083-025-09707-y, in the numbering of arXiv:2406.04237v5, Section 9 (not read; unverified), for a reduction to five generators.
- The form given here and its proof are derived here.
