# Lie bracket of vector fields

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $M$ be infinitesimally linear and have Property W.
For vector fields $X,Y$ on $M$, the **Lie bracket** $[X,Y]$ is the unique vector
field characterized by

$$
\begin{aligned}
[X,Y](m,d_1d_2)
&=Y(X(Y(X(m,d_1),d_2),-d_1),-d_2),\\
\check{[X,Y]}(d_1d_2)
&=\check Y(-d_2)\circ\check X(-d_1)\circ
  \check Y(d_2)\circ\check X(d_1)
\end{aligned}
$$

for $(d_1,d_2)\in D\times D$.
Composition is read from right to left; this fixes the sign convention.
The transformations with parameter $-d$ are the inverses of those with parameter
$d$. Their displayed commutator is the identity on either coordinate axis.
Property W, with the parameter $m$, therefore gives the unique map
$[X,Y]:M\times D\to M$, and its value at $0$ is $m$.
The same construction with arbitrary parameters defines the internal bracket
$\operatorname{Vect}(M)\times\operatorname{Vect}(M)\to\operatorname{Vect}(M)$.

## Depends on

- [Vector field](../vector-fields-and-infinitesimal-transformations/vector-field.md)
- [Infinitesimally linear object](../infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)
- [Property W](../infinitesimally-linear-and-microlinear-objects/property-w.md)

## Proof depends on

- [Infinitesimal transformations are invertible](../vector-fields-and-infinitesimal-transformations/infinitesimal-transformations-are-invertible.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, I.9, the commutator
  (9.1) and its defining factorization through $d_1d_2$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
