# The annihilator count for a finite local ring

Let $R$ be a finite commutative local ring with $1\ne0$ and maximal ideal $\mathfrak m$. Let $r$ denote the least positive integer with $\mathfrak m^r=0$. In the range $r\geq3$ put

$$A_R=\operatorname{ann}(\mathfrak m)\setminus\{0\},\qquad \alpha_R=|A_R|,$$

where $\operatorname{ann}(\mathfrak m)=\{a\in R:ab=0\text{ for all }b\in\mathfrak m\}$. This counts common annihilators of the entire ideal, not annihilators of an arbitrarily chosen generator.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [The nilpotency index of the maximal ideal of a finite local ring](nilpotency-index-of-the-maximal-ideal.md)
- [The annihilator of a semimodule](../../../local-rings/graduate-commutative-algebra/supports-and-annihilators/annihilator.md), with $\mathfrak m$ as the $R$-module.
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md), counting each element of $A_R$ once.

## Proof depends on

None; this is a definition.

## Sources

- Reza Akhtar and Lucas Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://msp.org/involve/2016/9-3/involve-v9-n3-p06-p.pdf), *Involve* **9** (2016), no. 3, 415–422, [doi:10.2140/involve.2016.9.415](https://doi.org/10.2140/involve.2016.9.415), §3, last paragraph of p. 417 and first paragraph of p. 418, for the range $r\ge3$, the set $A_R$ and its cardinality $\alpha_R$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Submodule.mem_annihilator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L960) for the test on every element of the ideal, and [`Set.ncard_eq_toFinset_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Card.lean#L664) for the finite set count.
