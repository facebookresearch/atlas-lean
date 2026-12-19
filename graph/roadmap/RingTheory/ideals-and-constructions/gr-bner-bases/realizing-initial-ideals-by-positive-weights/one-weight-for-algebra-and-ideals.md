# One weight for an initial algebra and finitely many initial ideals

Let $R=K[x_1,\ldots,x_n]$ over a field $K$, fix a monomial order $\tau$, and let $A\subseteq R$ be a $K$-subalgebra. Choose a finite family $I_1,\ldots,I_h$ of ideals of $A$. For a subspace $V\subseteq R$, write $\operatorname{in}_\tau(V)$ for the $K$-span of the leading monomials of its nonzero elements. For a positive integral weight vector $a$, define $\operatorname{in}_a(V)$ instead using the top-weight forms: each form retains **all** terms of largest $a$-weight, with their coefficients.

If $\operatorname{in}_\tau(A)$ is finitely generated as a $K$-algebra, then a single vector $a\in\mathbb Z_{>0}^n$ gives the equalities

$$\operatorname{in}_a(A)=\operatorname{in}_\tau(A),\qquad \operatorname{in}_a(I_j)=\operatorname{in}_\tau(I_j)\quad(1\le j\le h).$$

The ideals on the two sides are taken in the respective initial algebras, which the first equality identifies. The finite-generation hypothesis concerns the initial algebra, not just $A$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md), for the $K$-subspaces used to define both initial spaces.
- [Monomial order](../monomial-order.md)
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Initial ideal for a monomial order](../../initial-ideals-of-determinantal-ideals/initial-ideal.md), for the ambient polynomial-ring case of a term-order initial ideal.

## Proof depends on

- [A positive integral weight for finitely many monomial comparisons](finite-monomial-comparisons.md), to realize the comparisons needed by finitely many basis elements.
- [A finitely generated commutative algebra over a Noetherian commutative ring is Noetherian](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra-noetherian.md), so the ideals of the finitely generated initial algebra admit finite generating sets.

The proof chooses polynomials whose leading monomials generate the initial algebra (a finite SAGBI basis), and Gröbner bases relative to that algebra for the selected ideals. Proposition 3.10(b) turns inclusion between the two initial spaces of the same subspace into equality.
- [Comparable term-order and weight initial spaces are equal](comparable-term-order-and-weight-initial-spaces.md), to turn each initial-space inclusion into equality.
- [Finite Gröbner bases for ideals of a subalgebra](finite-relative-groebner-bases.md), to choose finitely many ideal elements whose leading monomials generate each relative initial ideal.

## Expansion

The comparison lemmas explain how a monomial order breaks weight ties and why one inclusion between the initial spaces of the same subspace suffices. The relative Gröbner basis lemma supplies the finite lists for the ideals. Obtain the finite SAGBI basis from Definition 3.6 and the paragraph following it (p. 18), then use Proposition 3.15(a) (pp. 25–26) to choose a single positive weight preserving the leading monomials of all the selected polynomials. In assembling Proposition 3.15(b), establish the initial-algebra inclusion first so that its coefficients can be used to establish the relative initial-ideal inclusions.

## Related results

- [Gröbner basis](../is-groebner-basis.md)
- [Minors give a Gröbner basis in a diagonal term order](https://github.com/facebookresearch/atlas-lean/blob/7a71487b27048ecefab2aee9a6a4782050d85a94/graph/roadmap/RingTheory/ideals-and-constructions/initial-ideals-of-determinantal-ideals/diagonal-gr-bner-bases-for-symbolic-powers-of-ge/diagonal-initial-ideal.md)

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §3, definitions of initial spaces, initial algebras and their ideals, pp. 16–19; Proposition 3.15(b), pp. 25–26. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
