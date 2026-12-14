# Under the axiom, R^D is the algebra of dual numbers

Let $\mathcal E$ be a cartesian monoidal category, let $R$ be a commutative ring object in it, and let $D$ be the chosen object of first-order infinitesimals, with exponentials $X^D$ (a closed structure on $D$). Define the **[dual-number $R$-algebra](dual-number-obj.md)** $R[\epsilon]$
to have underlying object $R\times R$, coordinatewise addition, scalar inclusion
$r\mapsto(r,0)$, unit $(1,0)$ and multiplication

$$
(a,b)(c,e)=(ac,ae+bc).
$$

With the pointwise commutative ring structure on $R^D$, an $R$-algebra by the constant functions, the [canonical map](kock-lawvere-alg-hom.md)

$$
\alpha:R[\epsilon]\longrightarrow R^D,
\qquad (a,b)\longmapsto[d\longmapsto a+d\,b]
$$

is a morphism of commutative $R$-algebras, and it is an isomorphism of $R$-algebras if and only if $R$ satisfies the [Kock–Lawvere axiom](kock-lawvere-axiom.md). No integer needs to be invertible.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.1, Proposition 1.1, (1.2), and Corollary 1.2, in a cartesian closed category with finite limits; the setting above, a cartesian monoidal category with exponentials by $D$, is derived here.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
