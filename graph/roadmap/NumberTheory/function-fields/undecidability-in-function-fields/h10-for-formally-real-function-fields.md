# Hilbert's tenth problem for formally real function fields

Let $k$ be a [formally real](../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/formal-reality.md) [field](../../../Algebra/rings-and-fields/field.md), and let $K$ be a finitely generated transcendental extension of $k$ which is also formally real. For a ring $\mathcal{O}$ and a subring $R$, a Diophantine ring in $\mathcal{O}^n$ with constants from $R$ is a subset of $\mathcal{O}^n$, [Diophantine](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md) with coefficients from $R$, with a ring structure whose addition and multiplication have Diophantine graphs and whose unit is a Diophantine element; the Diophantine theory of $K$ is the set of true positive-existential sentences in the language of rings with constants. Then there is a Diophantine ring in $K^2$, isomorphic to $\mathbb{Z}$. In particular, the Diophantine theory of $K$ is [undecidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Formal reality from vanishing sums of nonzero squares](../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/formal-reality.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Diophantine dense sets of constants in function fields of characteristic zero](diophantine-dense-constants-in-function-fields.md)

## Expansion

- Prove that the function field $K$ of a smooth projective geometrically connected curve $C$ over a field $k$ is formally real if and only if $C$ has a closed point with formally real [residue field](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) (used without proof in Moret-Bailly, 2005, proof of Theorem 11.2).
- Prove that for every smooth projective geometrically connected curve $C$ over a field $k$ of [characteristic](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) zero, with function field $K$, and every closed point $q$ of $C$ with local ring $A$, there are $f \in K$ with a simple zero at $q$ and a subset $\Lambda \subset A^2$, Diophantine in $K^2$ with coefficients from $A_0 = \mathbb{Q}[f]_{(f)}$, with a ring structure isomorphic to $\mathbb{Z}$ whose addition is Diophantine, such that the multiplication of $\Lambda$ is Diophantine whenever the maximal [ideal](../../../RingTheory/commutative-rings/ideal.md) $f A_0$ of $A_0 = \mathbb{Q}[f]_{(f)}$ is the intersection of $A_0$ with a subset of $K$ that is Diophantine with coefficients from $A_0$ (Moret-Bailly, 2005, Sections 9 and 10).
- Prove that if a closed point $q$ of a smooth projective geometrically connected curve over a field has formally real residue field, then no element of the function field with negative odd order at $q$ is a sum of squares in the function field (used without proof in Moret-Bailly, 2005, proof of Theorem 11.2).
- Prove that every rational function in one variable over $\mathbb{Q}$ that is a sum of squares of rational functions over $\mathbb{Q}$ is a sum of five such squares (used without proof in Moret-Bailly, 2005, proof of Theorem 11.2, citing Y. Pourchet, *Sur la représentation en somme de carrés des polynômes à une indéterminée sur un corps de nombres algébriques*, 1971).
- Prove that if a ring $\mathcal{O}$ contains, for some $n$, a Diophantine ring in $\mathcal{O}^n$ with constants from a subring $R$ that is isomorphic to $\mathbb{Z}$, then the positive-existential theory of $\mathcal{O}$ in the language of rings with constants from $R$ is undecidable (Moret-Bailly, 2005, Section 2.7).

## Sources

- Laurent Moret-Bailly, *Elliptic curves and Hilbert's tenth problem for algebraic function fields over real and $p$-adic fields*, J. Reine Angew. Math. 587 (2005), 77–143, https://doi.org/10.1515/crll.2005.2005.587.77; arXiv:math/0409103v3, Theorem 11.2 and its proof.
