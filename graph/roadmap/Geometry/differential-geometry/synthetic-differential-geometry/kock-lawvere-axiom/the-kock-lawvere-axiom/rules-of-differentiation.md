# Rules of differentiation

Let $\mathcal C$ be a braided cartesian monoidal category and $R$ a [commutative ring object](../../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md) in it satisfying the [Kock–Lawvere axiom](kock-lawvere-axiom.md), for its object $D$ of [first-order infinitesimals](first-order-infinitesimals.md) (with a chosen equalizer defining $D$ and a closed structure on $D$); no invertibility of $2$ is assumed. Let $u : U \hookrightarrow R$ and $v : V \hookrightarrow R$ be monomorphisms [invariant under addition of $D$](../synthetic-differentiation/is-invariant-under-infinitesimals.md), and write $f'$ for the [derivative](../synthetic-differentiation/derivative.md) of $f : U \to R$.

For any $f,h:U\to R$ and any scalar $r : 1 \to R$, regarded as the constant map $U \to R$,

$$
(f+h)'=f'+h',\qquad (r f)'=r f',\qquad (fh)'=f'h+fh'.
$$

For $g:V\to U$ and $f:U\to R$, writing $g'$ for the derivative of the composite
$V\to U\hookrightarrow R$, the chain rule is

$$
(f\circ g)'=(f'\circ g)\,g'.
$$

The inclusion $u$ has derivative $1$, the identity $R\to R$ has derivative $1$, and a constant map $U\to R$ has derivative $0$.
All equalities are equalities of morphisms on the indicated domain. The same rules hold, with the [derivative of families](../synthetic-differentiation/family-derivative.md) in the variable of $U$, for families $F, G : T \times U \to R$ and $g : T \times V \to U$ over an arbitrary parameter object $T$; there a scalar $r : T \to R$ may depend on the parameters but not on the differentiated variable.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.2, Theorem 2.2(i)–(vi), with the invariance condition (2.3). Kock's §I.2 assumes that $2$ is invertible; the rules above do not use it.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
