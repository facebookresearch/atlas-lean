# Johnson–Wilson localization is smashing

Fix a prime $p$ and an integer $n\ge0$. Write $L_n=L_{E(n)}$ for
Bousfield localization at Johnson–Wilson theory. For every spectrum
$X$ the map induced by the localization of the sphere,
$X\simeq\mathbb S\wedge X\to L_n\mathbb S\wedge X$, is an
$E(n)$-localization. In particular, naturally in $X$,

$$
L_n X\simeq L_n\mathbb S\wedge X.
$$

The statement is about localization at $E(n)$, whose Bousfield class
retains heights $0$ through $n$.

## Depends on

- [Chromatic localization](chromatic-localization.md)
- [The smash product of spectra](../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/smash-product-of-spectra.md)
- [Sphere spectrum](../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/the-stable-infinity-category-of-spectra/stable-spectra-infinity-source/sphere-spectrum.md)

## Proof depends on

- [The thick subcategory theorem](thick-subcategory-theorem.md), for the step from a finite type-zero prenilpotent spectrum to the $p$-local sphere.

## Expansion

The map $X\to L_n\mathbb S\wedge X$ is already an $E(n)$-equivalence;
the remaining assertion is locality of its target. In the
Hopkins–Ravenel proof as presented by Ravenel, work with the equivalent
Bousfield class of $L_nBP$. Separate the finite construction of
$L_nBP$-nilpotent objects (and the implied locality after smashing)
from the prenilpotent reduction for the sphere. For that reduction,
construct a finite $p$-local spectrum of type zero with torsion-free
homology and prove the uniform horizontal vanishing line in its
$L_nBP$-based Adams spectral sequence after smashing with arbitrary
finite spectra. This last input is obtained from the Morava stabilizer
group's cohomology and its action on the cohomology of the chosen
finite example.

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Theorem 7.5.6; §§8.2–8.5, especially Proposition 8.2.5, Corollary 8.2.7 and Lemmas 8.3.5 and 8.3.7.
