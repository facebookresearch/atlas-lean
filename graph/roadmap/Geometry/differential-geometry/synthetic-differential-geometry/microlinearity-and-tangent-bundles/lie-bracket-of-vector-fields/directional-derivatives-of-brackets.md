# Directional derivatives along combinations and brackets of vector fields

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object satisfying the Kock–Lawvere axiom, and let $V$ be an internal
$R$-module satisfying the vector form of that axiom. Assume that $M$ is
infinitesimally linear and has Property W.

For vector fields $X,X_1,X_2,Y$ on $M$, a function $\varphi:M\to R$, and a function
$f:M\to V$, directional differentiation satisfies

$$
\begin{aligned}
(\varphi\cdot X)(f)&=\varphi\cdot X(f),\\
(X_1+X_2)(f)&=X_1(f)+X_2(f),\\
[X,Y](f)&=X(Y(f))-Y(X(f)).
\end{aligned}
$$

The products on the right are pointwise module operations. The bracket has the
commutator convention
$\check Y(-d_2)\circ\check X(-d_1)\circ\check Y(d_2)\circ\check X(d_1)$.
All equalities are internal and uniform in arbitrary parameters.

## Proof sketch

The first identity follows by comparing the defining expansions at $d$ and
$\varphi(m)d$ and cancelling the universally quantified $d$. For fixed $f$, the map
$X\mapsto X(f)$ is homogeneous over $R$ by that identity. The vector form of the
axiom for $V$ also holds for $V^M$, since exponentiation preserves the canonical
isomorphism $V\times V\cong V^D$. The homogeneity-to-linearity result therefore gives
the second identity. For the third, expand $f$ along the four legs of the commutator.
The equations $d_1^2=d_2^2=0$ leave
$d_1d_2\bigl(X(Y(f))-Y(X(f))\bigr)$; compare with the defining expansion for
$[X,Y](f)$ and cancel $d_1$ and $d_2$ one at a time.

## Depends on

- [Directional derivative along a vector field](../directional-derivatives/directional-derivative.md)
- [Vector fields form a module over the functions](../vector-fields-and-infinitesimal-transformations/vector-fields-form-a-module.md)
- [Lie bracket of vector fields](lie-bracket-of-vector-fields.md)

## Proof depends on

- [Homogeneity forces a map of modules to be linear](../directional-derivatives/homogeneity-forces-linearity.md)
- [Infinitesimal transformations are invertible](../vector-fields-and-infinitesimal-transformations/infinitesimal-transformations-are-invertible.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.10, Theorem 10.3
  and its proof, including (10.3)–(10.5).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
