# The degree measured by a locally nilpotent derivation

Let $B$ be a nonzero commutative algebra over a field of characteristic zero, and let $D$ be a locally nilpotent derivation over that field. For $b\ne0$ put $d_D(b)=\max\{i\geq0:D^i(b)\ne0\}$, with $D^0$ the identity. Put $d_D(0)=-\infty$. Then

$$d_D(bc)\le d_D(b)+d_D(c).$$

Here addition with $-\infty$ gives $-\infty$. If $B$ is an integral domain, equality holds. For a finitely generated domain over the field, the degree also satisfies $d_D(b+c)\le\max\{d_D(b),d_D(c)\}$ whenever $b,c,b+c$ are nonzero.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Finitely generated algebra](../../finitely-generated-algebra.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Proof depends on

- [Factorial-normalized iterated Leibniz rule](../iterated-leibniz-rule/iterate-mul-div.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Expansion

The product proof identifies this degree with the polynomial degree of the finite exponential series; it needs the multiplicativity of that series and the degree rule for products over a domain.

## Related results

- [A relative derivation with values in a semimodule](https://github.com/facebookresearch/atlas-lean/blob/d7fd42d0926f5d1266c5f6ad1f388c4515f336b2/graph/roadmap/RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)

## Sources

- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §3, pp. 4–5, definition with the zero convention, Lemma 3.1 and proof for a product.
- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), arXiv:2306.00510v1 (2023), §2, p. 5, degree properties (i)–(ii) for an affine domain.
