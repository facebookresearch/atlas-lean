# The objects D_k, D(n) and D_k(n)

Let $\mathcal E$ be a cartesian category with finite limits, and let $R$ be a commutative ring
object. For $k\geq0$ and $n\geq1$, define the following subobjects by finite polynomial equations:

$$
D_k=\{x\in R\mid x^{k+1}=0\},
\qquad D(n)=\{x\in R^n\mid x_i x_j=0\text{ for every }i,j\},
$$

and

$$
D_k(n)=\{x\in R^n\mid x^\alpha=0
\text{ for every }\alpha\in\mathbb N^n\text{ with }|\alpha|=k+1\}.
$$

Here $x^\alpha=\prod_i x_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. Repeated indices in a
product of $k+1$ coordinates are allowed: the condition includes $x_i^{k+1}=0$.
Each displayed locus is the intersection of finitely many equalizers of its polynomial morphisms
and the zero morphism. The equations apply to generalized elements at every parameter object.

Thus $D_1=D$, $D_0=\{0\}$, $D_1(n)=D(n)$, and $D_0(n)=\{0\}\subseteq R^n$.
In general these are different constructions: $D(n)$ imposes mixed-product equations not imposed
by $D^n$, and $D_k(n)$ imposes mixed-product equations not imposed by $(D_k)^n$. They may coincide
in special cases, such as $n=1$; the two notations must not be identified in general.

No invertibility or characteristic assumption is used in these definitions.

## Depends on

- [First-order infinitesimals](../the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.3, definition of $D_k$; §I.4, cartesian powers of $D$;
  §I.6, definitions of $D(n)$ and $D_k(n)$, including the convention $D_0(n)=\{0\}$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
