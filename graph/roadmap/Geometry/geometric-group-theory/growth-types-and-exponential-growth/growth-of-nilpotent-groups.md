# Bass–Guivarc’h formula for the growth of nilpotent groups

Let $G$ be a finitely generated nilpotent group with lower central series $C^{(0)}(G)=G$ and $C^{(j+1)}(G)=[G,C^{(j)}(G)]$, and let $n$ be minimal with $C^{(n)}(G)=1$. Then $G$ has polynomial growth of degree

$$
d=\sum_{j=0}^{n-1}(j+1)\,\operatorname{rk}_{\mathbb{Z}}\bigl(C^{(j)}(G)/C^{(j+1)}(G)\bigr),
$$

that is, its growth functions are quasi-equivalent to $r\mapsto r^d$. Each quotient $C^{(j)}(G)/C^{(j+1)}(G)$ is a finitely generated abelian group, so its rank is defined. For the discrete Heisenberg group $d=1\cdot2+2\cdot1=4$.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md), for the abelian lower central quotients
- [Quotient group by a normal subgroup](../../../GroupTheory/group-basics/quotient-group.md), for $C^{(j)}(G)/C^{(j+1)}(G)$

- [Nilpotent group](../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md)
- [Growth type of a finitely generated group](growth-type.md)
- [Quasi-domination and quasi-equivalence of growth functions](quasi-domination-of-growth-functions.md)
- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Separate the finite generation of the lower central quotients, a normal form for elements in terms of a Mal'cev basis adapted to the lower central series, and the upper and lower bounds for word length in that normal form (Bass's argument), by induction on the nilpotency class; the Heisenberg group is the first case.

## Background

- [Virtually nilpotent groups have polynomial growth](../growth-of-groups/has-polynomial-growth-of-virtually-nilpo.md): the qualitative statement that virtually nilpotent groups have polynomial growth.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 5.3.6 and Example 5.3.7.
