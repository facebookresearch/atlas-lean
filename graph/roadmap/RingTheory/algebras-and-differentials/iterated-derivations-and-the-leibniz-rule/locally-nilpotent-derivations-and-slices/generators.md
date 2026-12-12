# Testing local nilpotence on finitely many algebra generators

Let $k$ be a field, $B$ a nonzero commutative $k$-algebra with identity, and $b_1,\ldots,b_m$ a finite family generating $B$ as a $k$-algebra. A $k$-derivation $D:B\to B$ is locally nilpotent if and only if there exists $N\geq1$ such that $D^N(b_i)=0$ for every $i$. The common exponent in this test applies to the chosen generators.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated algebra](../../finitely-generated-algebra.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Proof depends on

- [Leibniz rule for iterated derivations](../iterated-leibniz-rule/iterate-mul.md)
- [Finitely generated algebra](../../finitely-generated-algebra.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Expansion

The cited proof needs closure under sums and products of the elements killed by some iterate, and vanishing on the coefficient field.

## Related results

- [A relative derivation with values in a semimodule](https://github.com/facebookresearch/atlas-lean/blob/d7fd42d0926f5d1266c5f6ad1f388c4515f336b2/graph/roadmap/RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)

## Sources

- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, opening convention on p. 1 and §2, Lemma 2.5 and its proof, p. 3; no characteristic restriction in §2.
- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), arXiv:2306.00510v1 (2023), §1, p. 1, for the elementwise definition in the characteristic-zero setting, not the generator test.
