# First integral of a vector field

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object satisfying the Kock–Lawvere axiom, and let $V$ be an internal
$R$-module satisfying the vector form of that axiom. Let $X$ be a vector field on an
object $M$, with infinitesimal transformations $\check X(d):M\to M$.

A function $f:M\to V$ is a **first integral**, or an **integral**, of $X$ if its
directional derivative vanishes: $X(f)=0$. Equivalently,

$$
f(X(m,d))=f(m)\qquad(m\in M,\ d\in D),
$$

that is, $f\circ\check X(d)=f$ for every $d\in D$: $f$ is invariant under the
infinitesimal transformations of $X$. Every constant function is a first integral.
The condition and the equivalence are internal and uniform in parameters.

## Depends on

- [Directional derivative along a vector field](directional-derivative.md)
- [Vector field](../vector-fields-and-infinitesimal-transformations/vector-field.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.10, the definition of
  an integral or first integral following Theorem 10.1, and its reformulation as
  invariance under infinitesimal transformations.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
