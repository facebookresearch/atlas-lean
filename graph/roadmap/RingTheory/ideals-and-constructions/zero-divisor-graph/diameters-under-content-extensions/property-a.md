# Property (A) for ideals contained in the zero divisors

For a commutative ring $R$ with identity let $Z(R)=\{x\in R:rx=0\text{ for some }0\ne r\in R\}$. The ring has **Property (A)** if for every finitely generated ideal $I$ with $I\subseteq Z(R)$ there exists $0\ne s\in R$ such that $sx=0$ for every $x\in I$. The containment is a condition on every element of the ideal, not merely on a chosen generating set.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Nonzero zero divisors](../vertex.md)

## Proof depends on

None; this is a definition.

## Expansion

Separate the requirement that the ideal consist of zero-divisors from the existence of one nonzero element annihilating the entire ideal.

## Related results

- [The graph of ideals with nonzero annihilator](https://github.com/facebookresearch/atlas-lean/blob/524b73bb1c92e673fa134b2fc6972709058dbfca/graph/roadmap/RingTheory/ideals-and-constructions/zero-divisor-graph/annihilating-ideals-and-chain-conditions/ideal-vertices.md)

## Sources

- P. Nasehpour, [*Zero-divisors of content algebras*](https://arxiv.org/pdf/1006.4290v2), Archivum Mathematicum (Brno) 46 (2010), 237–249; locators in arXiv:1006.4290v2, §4, Definition 11, p. 5, for Property (A); §5, p. 8, for the distinction between zero-divisors and nonzero zero-divisors.
