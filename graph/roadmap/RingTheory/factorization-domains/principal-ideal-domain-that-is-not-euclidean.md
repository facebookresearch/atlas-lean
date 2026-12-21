# A principal ideal domain with no ℕ-valued Euclidean function

Let $R = \mathbb{Z}[\omega]$ be the quadratic algebra over $\mathbb{Z}$ with $\omega^2 = \omega - 5$: its elements are $x + y\omega$ with $x, y \in \mathbb{Z}$, and $\omega$ stands for $(1 + \sqrt{-19})/2$. Then $R$ is a [principal ideal domain](principal-ideal-ring.md), and $R$ is not Euclidean in the classical sense: there is no function $d \colon R \setminus \{0\} \to \mathbb{N}$ such that for all $x, b \in R$ with $b \ne 0$ there are $q, r \in R$ with $x = bq + r$ and either $r = 0$ or $d(r) < d(b)$. The statement is made for Euclidean functions with values in $\mathbb{N}$, the notion its sources prove it for, and not for Mathlib's more general Euclidean domains, whose well-founded relation need not come from a function to $\mathbb{N}$.

## Depends on

- [Principal ideal ring and principal ideal domain](principal-ideal-ring.md)

## Proof depends on

- [The norm is the product of the two conjugates](../algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/quadratic-algebra-trace-and-norm/norm-as-a-product.md)
- [The norm form of a quadratic algebra](../algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/quadratic-algebra-trace-and-norm/norm-in-coordinates.md)
- [The norm detects units in a quadratic algebra](../algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/quadratic-algebra-trace-and-norm/units-and-the-norm.md)
- [Dedekind–Hasse criterion for principal ideal domains](dedekind-hasse-criterion.md)
- [A Euclidean domain in the classical sense that is not a field has a universal side divisor](euclidean-domain-has-universal-side-divisor.md)
- [Quotient ring of a commutative ring by an ideal](../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Sources

- Keith Conrad, *Remarks about Euclidean domains*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf, Definition 1.2, Theorem 5.22 and Section 5, for the non-Euclidean half in full, for Euclidean functions with values in $\mathbb{N}$, and for the statement of the norm inequality used in the principal ideal half.
- Franz Lemmermeyer, *The Euclidean algorithm in algebraic number fields*, Expo. Math. 13 (1995), 385–416, updated version of 14 February 2004, http://www.fen.bilkent.edu.tr/~franz/publ/survey.pdf, Proposition 4.1, which states that the ring of integers of $\mathbb{Q}(\sqrt{-19})$, the ring $R$ above, is not Euclidean for its Section 2 notion, a Euclidean function with values in $\mathbb{N}$, and the remark after Proposition 4.3 that the Dedekind–Hasse test with $f = N$ has often been applied to show that this ring is a principal ideal domain.
