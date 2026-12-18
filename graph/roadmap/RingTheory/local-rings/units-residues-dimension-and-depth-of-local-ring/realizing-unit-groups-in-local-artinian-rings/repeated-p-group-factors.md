# Realizing repeated abelian p-group factors in a local Artinian unit group

Let $p$ be an odd prime, let $\lambda\ge 1$ be an integer, and let $P$ be a finite abelian $p$-group. There exists a commutative local Artinian ring $A$ with identity whose group of units satisfies

$$A^\times\cong \mathbb F_{p^\lambda}^{\times}\times P^\lambda.$$

Here $\mathbb F_{p^\lambda}^{\times}$ is the multiplicative group of the field with $p^\lambda$ elements, and $P^\lambda$ is the direct product of $\lambda$ copies of $P$. The assertion is existence of a ring with this unit group, not a classification of all possible unit groups.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md) and [Artinian ring](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md), for the conditions on the realizing ring.
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) and [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the two groups of units in the statement.
- [A finite group is a p-group exactly when its order is a power of p](../../../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md) and [Direct product of two groups](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md), applied to the finite abelian group $P$ and its repeated factors.

## Proof depends on


- [Invariant factor decomposition of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md), for the decomposition of $P$ into cyclic groups of prime-power order at the start of the proof (p. 7).
- [First principal units as a kernel](../principal-units-one-eq-ker-map-residue.md). Del Corso–Dvornicich use Proposition 2.2 (p. 3) and Theorem 3.1 (p. 4) to separate residue-field units from the principal units. For the square-zero ideal $I$ in their construction, reduction modulo $I$ has a ring section, and $x\mapsto 1+x$ identifies the additive group of $I$ with $1+I$ (p. 8).
- Del Corso–Dvornicich, Lemma 4.4 (pp. 8–9), compares elements killed by $p^l$ in the additive ideal $pR$ with units killed by the $p^l$-power map in $1+pR$, for the coefficient ring $R$ constructed on p. 7. Together with the finite abelian group decomposition this determines the remaining cyclic factors.
- [Local coefficient ring from a monic lift](lifted-coefficient-ring.md)
- [Torsion in principal units over an odd prime](odd-principal-unit-torsion.md)
- [The residue-unit map of a finite local ring splits](split-residue-unit-map.md)
- [Unit group of the split square-zero extension](square-zero-extension-unit-group.md)

## Sources


- Ilaria Del Corso and Roberto Dvornicich, [*Finite groups of units of finite characteristic rings*](https://doi.org/10.1007/s10231-017-0697-5), *Annali di Matematica Pura ed Applicata* (4) **197** (2018), 661–671. Locators refer to [arXiv:1607.00965v2](https://arxiv.org/pdf/1607.00965v2): Proposition 4.3, p. 7, with the ring construction on pp. 7–8 and Lemma 4.4 on pp. 8–9.
- Ilaria Del Corso and Roberto Dvornicich, "Finite groups of units of finite characteristic rings", Annali di Matematica Pura ed Applicata (4) 197 (2018), 661–671, doi:10.1007/s10231-017-0697-5; arXiv:1607.00965v2, proof of Corollary 4.2, p. 6, for the finite-field realization.

