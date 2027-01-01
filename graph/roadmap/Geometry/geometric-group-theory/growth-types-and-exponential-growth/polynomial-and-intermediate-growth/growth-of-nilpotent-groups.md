# Bass–Guivarc’h formula for the growth of nilpotent groups

Let $G$ be a finitely generated nilpotent group with lower central series $C^{(0)}(G)=G$ and $C^{(j+1)}(G)=[G,C^{(j)}(G)]$, and let $n$ be minimal with $C^{(n)}(G)=1$. Then $G$ has polynomial growth of degree

$$
d=\sum_{j=0}^{n-1}(j+1)\,\operatorname{rk}_{\mathbb{Z}}\bigl(C^{(j)}(G)/C^{(j+1)}(G)\bigr),
$$

that is, its growth functions are quasi-equivalent to $r\mapsto r^d$. Each quotient $C^{(j)}(G)/C^{(j+1)}(G)$ is a finitely generated abelian group, so its rank is defined. For the discrete Heisenberg group $d=1\cdot2+2\cdot1=4$.

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md), for the abelian lower central quotients
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md), for $C^{(j)}(G)/C^{(j+1)}(G)$
- [Lower central series](../../../../GroupTheory/commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/lower-central-series.md), with $C^{(j)}(G)=\gamma_{j+1}$ in the numbering of the prerequisites below
- [The discrete Heisenberg group](discrete-heisenberg-group.md)
- [Nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md)
- [Growth type of a finitely generated group](../growth-type.md)
- [Quasi-domination and quasi-equivalence of growth functions](../quasi-domination-of-growth-functions.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [Lower central quotients of finitely generated nilpotent groups](lower-central-quotients.md)
- [Structure of finitely generated abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md), for the free rank, the number of infinite cyclic factors
- [A Mal’cev basis adapted to the lower central series](lower-central-malcev-basis.md)
- [Mal’cev normal form with finite cyclic factors](malcev-normal-form.md)
- [Mal’cev coordinates give a lower bound on word length](malcev-coordinate-bounds.md)
- [An upper bound on word length in the last Mal’cev block](last-layer-word-length.md)
- [Change of finite generating set is bi-Lipschitz](../../actions-and-coarse-geometry/comparing-generating-sets/exists-word-length-bilipschitz.md)
- [Word balls of a finite generating family are finite](../generators-and-growth-functions/finite-word-length-le.md)
- [Lower central quotients of the discrete Heisenberg group](heisenberg-lower-central-quotients.md), for the example

## Expansion

Separate the counting step in the induction on the nilpotency class (Druţu–Kapovich, proof of Theorem 14.26). Link the abelian base case and the comparison of word balls with their images and fibers modulo the last nontrivial term. Distinguish a finite last term from one of positive free rank. The upper bound on word length linked above concerns just the last block; an upper bound for arbitrary products of all the blocks still needs a separate source.

## Background

- [Virtually nilpotent groups have polynomial growth](has-polynomial-growth-of-virtually-nilpo.md): the qualitative statement that virtually nilpotent groups have polynomial growth.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 5.3.6 and Example 5.3.7.
- C. Druţu and M. Kapovich, [*Geometric Group Theory*](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf), AMS Colloquium Publications (2018), authors’ September 2017 final version, pp. 467–468 (free rank), Definition 13.46, p. 475, and Theorem 14.26 and proof, pp. 511–513.
- Y. Guivarc’h, [*Croissance polynomiale et périodes des fonctions harmoniques*](https://www.numdam.org/item/BSMF_1973__101__333_0.pdf), *Bulletin de la Société Mathématique de France* 101 (1973), pp. 333–379, §II, definition of the degree on p. 342 and Theorem II.4 on p. 345 (compactly generated nilpotent groups).
