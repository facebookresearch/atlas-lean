# Property (A) for ideals contained in the zero divisors

For a commutative ring $R$ with identity let $Z(R)=\{x\in R:rx=0\text{ for some }0\ne r\in R\}$. The ring has **Property (A)** if for every finitely generated ideal $I$ with $I\subseteq Z(R)$ there exists $0\ne s\in R$ such that $sx=0$ for every $x\in I$. The containment is a condition on every element of the ideal, not merely on a chosen generating set.

The containment $I\subseteq Z(R)$ gives each $x\in I$ its own nonzero $r$ with $rx=0$, and $r$ may depend on $x$. The conclusion asks for one nonzero $s$ for the whole ideal, that is, for a nonzero element of the [annihilator](../../../local-rings/graduate-commutative-algebra/supports-and-annihilators/annihilator.md) of $I$.

In a nonzero ring, $Z(R)$ consists of $0$ and the [nonzero zero divisors](../vertex.md). In the zero ring it is empty, so the zero ring has Property (A).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Nonzero zero divisors](../vertex.md)
- [The annihilator of a semimodule](../../../local-rings/graduate-commutative-algebra/supports-and-annihilators/annihilator.md)

## Proof depends on

None; this is a definition.

## Sources

- P. Nasehpour, [*Zero-divisors of content algebras*](https://arxiv.org/pdf/1006.4290v2), Archivum Mathematicum (Brno) 46 (2010), 237–249; locators in arXiv:1006.4290v2, §4, Definition 11, p. 5, for Property (A); §5, p. 8, for the distinction between zero-divisors and nonzero zero-divisors.
