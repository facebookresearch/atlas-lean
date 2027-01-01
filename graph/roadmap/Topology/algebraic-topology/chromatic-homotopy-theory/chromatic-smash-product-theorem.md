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
- [The smash product of spectra](../stable-homotopy-theory/smash-product-of-spectra.md)
- [Sphere spectrum](../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)

## Proof depends on

- [The thick subcategory theorem](thick-subcategory-theorem.md), for the step from a finite type-zero prenilpotent spectrum to the $p$-local sphere.
- [A finite prenilpotent witness for smashing localization](finite-prenilpotent-witness-for-smashing.md)
- [A uniform Adams vanishing line implies prenilpotence](uniform-adams-vanishing-line-implies-prenilpotence.md)

## Expansion

The map $X\to L_n\mathbb S\wedge X$ is already an $E(n)$-equivalence; the issue is locality of its target (Ravenel, §8.2, pp. 90–91). Work with $L_nBP$ in the same Bousfield class, where $BP$ is the Brown–Peterson spectrum. The finite-witness criterion reduces smashing to finding one nonzero finite $p$-local spectrum with torsion-free homology that is $L_nBP$-prenilpotent. The Adams criterion explains why a single finite-page horizontal vanishing bound, valid after smashing the witness with every finite spectrum, suffices for prenilpotence. The remaining step is to construct the witness and verify its prenilpotence using the height-by-height Ext criterion and the Morava stabilizer group calculations (Ravenel, Lemma 8.3.1 and §§8.3–8.5).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Theorem 7.5.6; §§8.2–8.5, especially Proposition 8.2.5, Corollary 8.2.7 and Lemmas 8.3.5 and 8.3.7.
