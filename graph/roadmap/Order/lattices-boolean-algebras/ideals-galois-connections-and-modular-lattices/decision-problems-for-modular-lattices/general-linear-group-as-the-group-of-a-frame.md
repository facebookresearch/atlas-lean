# The general linear group as the group of a frame of subspaces

Let $U$ be a vector space over a division ring and $V=U^4$. In the lattice $\mathrm L(V)$ of subspaces of $V$ let $a_\bot=0$, let $a_i$ be the $i$-th copy of $U$ in $V$, and for $2\le j\le4$ let $c_{1j}$ be the set of the vectors with $u$ at the first place, $-u$ at the $j$-th place and $0$ at the other two, $u\in U$. Then $\Phi=(a_\bot,a_1,\dots,a_4,c_{12},c_{13},c_{14})$ is a [von Neumann 4-frame](von-neumann-frame.md), and

$$
\Gamma\colon\operatorname{GL}(U)\to G(\Phi),\qquad\Gamma(A)=\{(Au,-u,0,0):u\in U\},
$$

is an isomorphism onto the [group of the frame](group-of-a-four-frame.md). Moreover $\Gamma(A)\wedge c_{12}=a_\bot$ if and only if $Au\ne u$ for all $u\ne0$.

## Depends on

- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md)
- [Von Neumann frames in modular lattices](von-neumann-frame.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md), for the modularity of $\mathrm L(V)$, with the sum as join and the intersection as meet
- [Graphs of isomorphisms between copies of a module](graphs-of-isomorphisms-between-copies-of-a-module.md), for the elements of $G(\Phi)$ and their product
- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md), for the group law of $G(\Phi)$

## Expansion

The graphs of linear maps between two copies of $U$ and their composition have a page, listed above. It remains to compare the statement with the models in Section 9 of the article cited below.

## Sources

- Christian Herrmann, *On the equational theory of finite modular lattices*, Order 42 (2025), no. 3, 755–784, https://doi.org/10.1007/s11083-025-09707-y, in the numbering of arXiv:2406.04237v5, Section 9 (not read; unverified), for models of this kind in lattices of subspaces.
- The form given here and its proof are derived here.
