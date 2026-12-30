# The Morava K-theory cellular spectral sequence for a short cell range

Fix a prime $p$ and an integer $n>0$. Put $d=2(p^n-1)$, the degree of the invertible generator of $K(n)_*=\pi_*K(n)$. Let $X$ be a finite $p$-local cell spectrum with cells only in integer degrees $a\le s\le b$, where $a\le b$. If $b-a\le d$, the cellular Atiyah–Hirzebruch spectral sequence for $K(n)_*X$ collapses at its $E^2$ page, and the skeletal filtration has associated graded pieces

$$
E^\infty_{s,t}=E^2_{s,t}\cong H_s(X;\mathbb F_p)\otimes_{\mathbb F_p}K(n)_t
$$

in filtration degree $s$ and total degree $s+t$, for all integers $s,t$. In particular, $H_*(X;\mathbb F_p)\ne 0$ implies $K(n)_*X\ne 0$ under this cell-range bound.

## Proof sketch

Filter $X$ by its skeleta. The quotient at filtration degree $s$ is a wedge of $p$-local $s$-spheres, one for each $s$-cell. Applying $K(n)$ gives an $E^1$ page whose differential is the cellular boundary with coefficients in $K(n)_t$. Taking homology gives the stated $E^2$ page. The filtration is finite, so this spectral sequence converges to the associated graded of $K(n)_*X$ with its finite skeletal filtration.

For an integer $r\ge 2$, the differential $d_r$ takes bidegree $(s,t)$ to $(s-r,t+r-1)$. Both entries can be nonzero only if their internal degrees are divisible by $d$, since $K(n)_t$ vanishes otherwise. Thus $r-1$ must be a positive multiple of $d$, so $r\ge d+1$. But both filtration degrees must lie between $a$ and $b$, which requires $r\le b-a\le d$. These conditions cannot hold together. Hence all differentials after the cellular boundary vanish. A nonzero mod-$p$ homology class gives a nonzero $E^2$ class in internal degree zero, and therefore a nonzero associated graded piece of $K(n)_*X$. The collapse statement does not require a canonical splitting of the filtration.

## Depends on

- [Finite spectra](../stable-homotopy-theory/finite-spectra.md)
- [Morava K-theory](morava-k-theory.md)

## Proof depends on

- The cellular Atiyah–Hirzebruch spectral sequence and its finite-filtration convergence.
- [Morava K-theory](morava-k-theory.md), for the coefficient ring and the degree of its periodicity generator.

## Sources

- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Math 252x Lecture 26 (2010), Remark 5, p. 2, for collapse at sufficiently large height. The explicit cell-range bound follows from the differential bidegrees.
- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press (1992), Proposition 1.5.2(vi), p. 9, for the large-height formula on finite complexes.
