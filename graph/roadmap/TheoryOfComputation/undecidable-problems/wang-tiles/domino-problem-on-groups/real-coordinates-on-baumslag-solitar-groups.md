# Real coordinates along the lines of a Baumslag–Solitar group

Let $m,n\ge1$ be integers and let $BS(m,n)=\langle a,b\mid a^mb=ba^n\rangle$ be the [Baumslag–Solitar group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/baumslag-solitar-group.md) in this presentation; the linked page writes $b^{-1}$ for $b$. There are maps $\eta:BS(m,n)\to\mathbb Z$ and $q:BS(m,n)\to\mathbb R$ with $\eta(1)=0$, $q(1)=0$ and, for every $g\in BS(m,n)$,

$$
\eta(ga)=\eta(g),\qquad\eta(gb)=\eta(g)+1,\qquad q(ga)=q(g)+1,\qquad q(gb)=\frac nm\,q(g).
$$

They are determined by these conditions. In particular $a$ has infinite order, and $q$ is injective on every coset $g\langle a\rangle$.

## Depends on

- [Baumslag–Solitar group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/baumslag-solitar-group.md)

## Expansion

Find where the cited paper introduces the heights and the real parameters of the Cayley graph and compare the conventions. The proof uses the action of the group on the real line by affine maps.

## Sources

- N. Aubrun and J. Kari, "Tiling problems on Baumslag-Solitar groups", in *Machines, Computations and Universality (MCU 2013)*, Electronic Proceedings in Theoretical Computer Science 128, pp. 35–46, 2013, doi:10.4204/EPTCS.128.12; in the numbering of arXiv:1309.1266v1, Section 2 (not read; unverified), for the geometry of the Cayley graph.
- The statement in this form is derived here.
