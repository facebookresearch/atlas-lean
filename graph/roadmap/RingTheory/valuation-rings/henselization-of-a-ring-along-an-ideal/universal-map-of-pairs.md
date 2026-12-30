# The universal property defining henselization along an ideal

Fix a pair $(A,I)$. A **henselization** of this pair consists of a Henselian pair $(H,K)$ and a map of pairs $\eta:(A,I)\to(H,K)$ with the following universal property. For every map of pairs $f:(A,I)\to(C,J)$ with $(C,J)$ Henselian, there is exactly one map of pairs $g:(H,K)\to(C,J)$ with $g\circ\eta=f$. The map to a Henselian pair is the datum being characterized; the ring $A$ itself is not required to be Henselian or local.

## Depends on

- [Maps of rings with chosen ideals](maps-of-pairs.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [A ring Henselian at an ideal](../henselian-pairs-and-change-of-ideal/henselian-at-an-ideal.md)
- [Universal structured arrows](../../../CategoryTheory/constructions-of-categories/comma-slice-and-arrow-categories/structured-arrows-from-a-fixed-object/universal-structured-arrow.md)

## Proof depends on

None; this is a definition.

## Expansion

The Henselian-pair predicate in this universal property needs a local statement page. The definition is the universal arrow in Stacks Lemma 15.12.1; the construction of such an arrow is a separate result.

## Related results

- [A ring Henselian at an ideal](https://github.com/facebookresearch/atlas-lean/blob/fb6464d2d39b2d924774f3c55457d5d216f99d29/graph/roadmap/RingTheory/valuation-rings/henselian-pairs-and-change-of-ideal/henselian-at-an-ideal.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.1, including its proof](https://stacks.math.columbia.edu/tag/0A02).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Definition 15.11.1, Henselian pairs](https://stacks.math.columbia.edu/tag/09XE).
