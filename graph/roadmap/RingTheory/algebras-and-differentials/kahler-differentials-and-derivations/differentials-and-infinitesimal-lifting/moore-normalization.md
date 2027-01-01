# Normalization and the alternating face complex

Let $Y$ be a simplicial object of an abelian category, with faces
$d_i:Y_n\to Y_{n-1}$ for $n>0$ and $0\le i\le n$. Its normalized Moore
complex has $N_0=Y_0$ and

$$
N_n=\bigcap_{i=1}^n\ker(d_i),\qquad \partial=d_0|_{N_n}\quad(n>0).
$$

The inclusion into the complex with terms $Y_n$ and differential
$\sum_{i=0}^n(-1)^i d_i$ in positive degrees is a chain homotopy
equivalence. Both complexes start in degree zero; the equivalence includes
a chain map back and homotopies of both composites to the identities.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/AlgebraicTopology/DoldKan/HomotopyEquivalence.lean:79–87`, `AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex`.
