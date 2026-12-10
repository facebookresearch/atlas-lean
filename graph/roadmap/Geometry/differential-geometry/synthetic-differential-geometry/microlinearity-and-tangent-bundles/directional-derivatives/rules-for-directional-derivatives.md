# Rules for directional derivatives

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object satisfying the Kock–Lawvere axiom, and let $V$ be an internal
$R$-module satisfying the vector form of that axiom. Let $X$ be a vector field on an
object $M$, and write $X(f)$ for the directional derivative of $f:M\to V$.

For all $f,g:M\to V$, $r\in R$ and $\varphi:M\to R$,

$$
X(r\cdot f)=r\cdot X(f),\qquad X(f+g)=X(f)+X(g),\qquad
X(\varphi\cdot f)=X(\varphi)\cdot f+\varphi\cdot X(f).
$$

Here $\varphi\cdot f$ is the pointwise action, and $X(\varphi)$ is the directional
derivative of $\varphi$ with values in $V=R$.
These identities hold internally, uniformly in parameters. No infinitesimal linearity
of $M$ is assumed.

## Depends on

- [Directional derivative along a vector field](directional-derivative.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.10, Theorem 10.1.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
