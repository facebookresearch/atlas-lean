# Allender: the permanent requires large uniform threshold circuits

Allender proved that the permanent cannot be computed by uniform polynomial-size constant-depth threshold circuits, combining diagonalization with the counting power of the permanent.

**Theorem (Allender, 1999).** Let $\mathrm{TC}^0$ denote Dlogtime-uniform families of constant-depth polynomial-size circuits with unbounded fan-in majority gates. Then the permanent of $n \times n$ $\{0,1\}$-matrices, viewed as a function computing its binary representation, is not computed by any family in uniform $\mathrm{TC}^0$. More precisely, no uniform constant-depth threshold circuit family of size $s(n)$ computes the permanent for every size bound $s$ such that, for each fixed $k$, $s^{(k)}(n) < 2^n$ for all sufficiently large $n$, where $s^{(k)}$ is the $k$-fold composition of $s$; throughout, computing the permanent means computing the map from an $n \times n$ $\{0,1\}$-matrix to the binary representation of its permanent.

## Expansion

Uniform $\mathrm{TC}^0$ is contained in the counting hierarchy, and every function in uniform $\mathrm{TC}^0$ of size $s$ can be evaluated by circuits that, for fixed depth, translate into $\#\mathrm{P}$-type computations. If the permanent were in uniform $\mathrm{TC}^0$, then by $\#\mathrm{P}$-completeness the whole counting hierarchy collapses into uniform $\mathrm{TC}^0$ of slightly larger size; a time-hierarchy style diagonalization inside the counting hierarchy (using $\mathrm{PP}$-hardness to simulate the circuits) then gives a contradiction.

Key unstated prerequisites needed before this node is ready for formalization:

- Dlogtime-uniform $\mathrm{TC}^0$ and its containment in the counting hierarchy.
- $\#\mathrm{P}$-completeness of the permanent under reductions computable in uniform $\mathrm{TC}^0$.

## Depends on

- [The permanent is #P-complete (Valiant)](../../counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)

## Proof depends on

- [The permanent is #P-complete (Valiant)](../../counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)

## Sources

- E. Allender, "The permanent requires large uniform threshold circuits", Chicago Journal of Theoretical Computer Science 1999, Article 7, [doi:10.4086/cjtcs.1999.007](https://doi.org/10.4086/cjtcs.1999.007) (main theorem, stated in the abstract and Section 1).
