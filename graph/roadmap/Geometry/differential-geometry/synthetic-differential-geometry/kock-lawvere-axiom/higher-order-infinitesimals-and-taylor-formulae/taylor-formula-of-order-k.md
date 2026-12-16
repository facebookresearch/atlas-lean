# Taylor's formula of order k

Let $\mathcal E$ be cartesian closed with finite limits. Let $R$ be a commutative
$\mathbb Q$-algebra object satisfying Axiom $1'$. Thus all positive integers, and therefore
all factorials, are invertible in $R$.

For every $k\geq1$ and morphism $f:R\to R$, the iterated synthetic derivatives satisfy

$$
f(x+\delta)=\sum_{j=0}^{k}\frac{\delta^j}{j!}\,f^{(j)}(x)
\qquad(x\in R,\ \delta\in D_k),
$$

where $f^{(0)}=f$ and $f^{(j+1)}$ is the derivative of $f^{(j)}$. This is an identity of morphisms
$R\times D_k\to R$, uniform in arbitrary parameters, including parameters in $f$.

The same formula applies to $f:U\to R$, $U\hookrightarrow R$, at points $x$ for which the
translation $x+D_k\to R$ factors through $U$; the derivatives through order $k$ are evaluated
on their natural domains there. In particular it applies throughout a $D_k$-invariant $U$.
The increment is an arbitrary element of $D_k$, not merely a sum of $k$ first-order increments.

## Depends on

- [Axiom 1' for D_k](kock-lawvere-axiom-for-d-k.md)
- [Derivative](../the-kock-lawvere-axiom/derivative.md)

## Proof depends on

- [Rules of differentiation](../the-kock-lawvere-axiom/rules-of-differentiation.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.3, Theorem 3.1 and its standing $\mathbb Q$-algebra
  hypothesis; the distinction from sums of first-order increments is explained after
  Proposition 2.3 in §I.2.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
