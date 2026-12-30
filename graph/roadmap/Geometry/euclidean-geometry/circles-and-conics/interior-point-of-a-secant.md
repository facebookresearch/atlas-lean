# An interior point lies strictly between the ends of a secant

Let $S$ be a sphere with center $c$ and real radius $R$ in an affine space
over a real inner product space. Take points $p,q$ with $|p-c|=R$ and
$|q-c|<R$. Write $p'$ for the second intersection of $S$ in the direction
$q-p$ from $p$, given by

$$
p'=p-\frac{2\langle q-p,p-c\rangle}{\langle q-p,q-p\rangle}(q-p).
$$

Then $q$ lies strictly between $p$ and $p'$: it lies on the segment and
differs from both ends. The hypotheses exclude $R\le 0$ and $p=q$.

## Sources

- Mathlib, [`EuclideanGeometry.Sphere.sbtw_secondInter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/SecondInter.lean#L217-L225) and [the second-intersection formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/SecondInter.lean#L43-L44).
