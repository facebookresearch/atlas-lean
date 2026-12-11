# The line has Property W

Let $\mathcal E$ be a cartesian closed category with finite limits, and let $R$ be a
commutative ring object satisfying the Kock–Lawvere axiom. Then $R$ has Property W:
for every $\tau:D\times D\to R$ with

$$
\tau(d,0)=\tau(0,d)=\tau(0,0)\qquad(d\in D),
$$

there is a unique $t:D\to R$ with $\tau(d_1,d_2)=t(d_1d_2)$ for all
$(d_1,d_2)\in D\times D$. Existence and uniqueness hold uniformly in parameters.

Explicitly, $\tau$ has a unique expansion
$\tau(d_1,d_2)=a+a_1d_1+a_2d_2+a_{12}d_1d_2$. The axis conditions force
$a_1=a_2=0$, and $t(\delta)=a+a_{12}\delta$.
In particular, every finite power $R^n$ has Property W, coordinatewise. If $k$ is
a commutative ring and $R$ is a commutative $k$-algebra object satisfying Axiom
$1_k^W$, then $R$ and its finite powers have Property W.

## Depends on

- [Property W](property-w.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [The general Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.4, Proposition 4.1
  and Exercise 4.2; §I.16, Proposition 16.2 and its proof.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
