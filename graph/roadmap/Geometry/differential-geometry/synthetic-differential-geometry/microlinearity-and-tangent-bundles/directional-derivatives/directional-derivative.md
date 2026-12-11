# Directional derivative along a vector field

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object satisfying the Kock–Lawvere axiom, and let $V$ be an internal
$R$-module satisfying the vector form of that axiom, the main case being $V=R$.
Let $M$ be an object and let $X:M\times D\to M$ be a vector field.

For $f:M\to V$, the **directional derivative** $X(f):M\to V$ is the unique morphism
such that

$$
f(X(m,d))=f(m)+d\cdot X(f)(m)\qquad(m\in M,\ d\in D).
$$

It exists and is unique by the vector form of the axiom for $V$, applied to
$f(X(m,-)):D\to V$ with $m$ as a parameter. Equivalently,

$$
X(f)=\gamma_V\circ f^D\circ\widehat X:M\longrightarrow V,
$$

where $\widehat X:M\to M^D$ is the section corresponding to $X$, and
$\gamma_V:V^D\to V$ takes a tangent vector to its principal part.
The construction is compatible with change of parameters. No infinitesimal linearity
of $M$ is assumed.

## Depends on

- [Vector field](../vector-fields-and-infinitesimal-transformations/vector-field.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, I.10, its standing
  hypotheses and equations (10.1)–(10.2).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
