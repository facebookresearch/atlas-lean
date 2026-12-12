# Rules of differentiation

Let $\mathcal E$ be cartesian closed with finite limits. Let $R$ be a commutative ring object
satisfying the Kock–Lawvere axiom, with $2$ invertible as in Kock's §I.2. Let
$U,V\hookrightarrow R$ be subobjects invariant under addition of $D$.

For any $f,h:U\to R$ and scalar $r$ constant with respect to $U$, differentiation satisfies

$$
(f+h)'=f'+h',\qquad (r f)'=r f',\qquad (fh)'=f'h+fh'.
$$

For $g:V\to U$ and $f:U\to R$, writing $g'$ for the derivative of the composite
$V\to U\hookrightarrow R$, the chain rule is

$$
(f\circ g)'=(f'\circ g)\,g'.
$$

The identity $R\to R$ has derivative $1$, and a constant map $U\to R$ has derivative $0$.
All equalities are equalities of morphisms on the indicated domain and hold uniformly after
adjoining arbitrary parameter objects; a parameterized scalar may depend on those parameters,
but not on the differentiated variable.

## Depends on

- [Derivative](derivative.md)
- [The Kock–Lawvere axiom](kock-lawvere-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.2, Theorem 2.2(i)–(vi), with the invariance condition (2.3).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
