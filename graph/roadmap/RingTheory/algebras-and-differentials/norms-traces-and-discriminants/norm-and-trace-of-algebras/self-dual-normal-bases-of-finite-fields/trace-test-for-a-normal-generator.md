# A trace test for self-dual normal generators using cyclic offsets

Let $q$ be a prime power, let $n\ge 1$ be an integer, and take
$k=\mathbb F_q\subseteq L=\mathbb F_{q^n}$. Write $T$ for the field trace
from $L$ to $k$ and $\phi(x)=x^q$. For an arbitrary $\alpha\in L$ put
$b_i=\phi^i(\alpha)$ for $0\le i<n$. Do not assume the $b_i$ form a basis.

The ordered family $(b_i)_{0\le i<n}$ is a basis of $L$ over $k$ equal
term by term to its dual for the pairing $(x,y)\mapsto T(xy)$ if and only if

$$
T(\alpha^2)=1\quad\text{and}\quad
T\bigl(\alpha\,\phi^r(\alpha)\bigr)=0
\quad\text{for every integer }1\le r\le\lfloor n/2\rfloor.
$$

The second test is empty when $n=1$. For even $n$ it includes $r=n/2$.

## Depends on

- [Self-duality of a Frobenius normal basis](trace-orthonormal-orbit.md)
- [The Galois field with prime power order](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Dual basis with respect to a perfect pairing](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/dual-basis.md)

## Proof depends on

- [Frobenius generates the Galois group of a finite field extension](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [The trace form is invariant under algebra isomorphisms](../../tale-algebras-and-the-trace-form/trace-form-apply-of-alg-equiv.md)
- [An independent family of size equal to the dimension spans](../../../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md)
- [Recognizing the trace-dual family by its pairings](../trace-dual-bases-in-separable-extensions/recognizing-a-dual-family.md)

## Expansion

Check the indexing and the self-duality convention against the source.
Separate the symmetry of opposite cyclic offsets from the basis test for a
family whose trace pairing matrix is the identity.

## Sources

- F. Arnault, E. J. Pickett and S. Vinatier, *Construction of self-dual
  normal bases and their complexity*, arXiv:1007.4899v2, introduction,
  p. 2, for the definition of self-duality. The test without a prior
  normality assumption is derived here.
