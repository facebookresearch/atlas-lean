# An upper bound on word length in the last Mal’cev block

Let $G$ be a finitely generated nilpotent group of class $c\ge 1$. Write $H=\gamma_c$ for its last nontrivial lower central term, numbering from $\gamma_1=G$. Fix a finite generating set $S$ of $G$, and let $|h|_S$ be the length of a shortest word for $h$ in $S$ and its inverses.

Choose coordinates $H\cong\mathbb Z^r\times F$, where $F$ is finite abelian. Write $t_1,\ldots,t_r$ for the basis elements of the free factor and identify $F$ with the finite factor in $H$. Let $D$ be the diameter of $F$ for the distance $d_S(x,y)=|x^{-1}y|_S$ in $G$.

There is a constant $\lambda>0$, depending on the generating set and the chosen coordinates, such that for all $u_1,\ldots,u_r\in\mathbb Z$ and $f\in F$,

$$
\bigl|t_1^{u_1}\cdots t_r^{u_r} f\bigr|_S
\le \lambda\sum_{j=1}^r |u_j|^{1/c}+D.
$$

For $r=0$ the product of powers is $1$ and the sum is $0$.

## Depends on

- [Nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md)
- [Nilpotency class](../../../../GroupTheory/commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/nilpotency-class.md)
- [Lower central series](../../../../GroupTheory/commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/lower-central-series.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Direct product of two groups](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Word distance of a finite subset](../../actions-and-coarse-geometry/hilbert-space-compression/word-dist.md)

## Proof depends on

- [Short words for powers in the last lower central term](last-layer-powers.md)
- [Lower central quotients of finitely generated nilpotent groups](lower-central-quotients.md)
- [Structure of finitely generated abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md)

## Sources

- C. Druţu and M. Kapovich, [*Geometric Group Theory*](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf), AMS Colloquium Publications (2018), authors’ September 2017 final version, §14.1.3, Corollary 14.16(1), pp. 503–504, specifically the coordinate estimate (14.10) in its proof.
