# Infinitesimal transformations are invertible

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $M$ be infinitesimally linear.
For any vector field $X:M\times D\to M$, its infinitesimal transformations satisfy

$$
X(X(m,d),-d)=m,\qquad X(X(m,-d),d)=m
\qquad (m\in M,\ d\in D).
$$

Consequently, $\check X(d):M\to M$ is invertible with inverse $\check X(-d)$.
This is a parameterized assertion: the morphism
$(m,d)\mapsto(X(m,d),d)$ on $M\times D$, over $D$, is an isomorphism with inverse
$(m,d)\mapsto(X(m,-d),d)$.

## Depends on

- [Vector field](vector-field.md)
- [Infinitesimally linear object](../infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)

## Proof depends on

- [Additivity of the infinitesimal flow of a vector field](vector-fields-are-infinitesimal-flows.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Corollary I.8.2.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
