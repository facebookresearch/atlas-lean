# Chromatic localization

For a spectrum $E$, a spectrum $A$ is $E$-acyclic if $E\wedge A\simeq 0$.
A spectrum $Y$ is $E$-local if every map from an $E$-acyclic spectrum
to $Y$ vanishes in the stable homotopy category. Since acyclic spectra
are closed under shifts, this tests maps in every suspension degree.
Bousfield localization $X\to L_E X$ is universal among maps from $X$
to $E$-local spectra and induces an isomorphism on $E$-homology. Set $L_n=L_{E(n)}$. The [Bousfield class calculation](johnson-wilson-bousfield-class.md) shows that $L_n$ retains heights up to $n$, while $L_{K(n)}$ uses a single homology theory.

The transition maps form the tower $\cdots\to L_2X\to L_1X\to L_0X$. For $n\ge1$ its monochromatic layer is the fibre $M_nX=\operatorname{fib}(L_nX\to L_{n-1}X)$. The [chromatic fracture square](chromatic-fracture-square.md) explains how these two types of local information fit together.

## Depends on

- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology-and-cohomology-theories/generalized-homology.md)
- [The smash product of spectra](../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/smash-product-of-spectra.md)
- [Johnson–Wilson theory](johnson-wilson-theory.md)
- [Morava K-theory](morava-k-theory.md)

## Sources

- Jacob Lurie, [*Bousfield Localization*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture20.pdf), Lecture 20, Example 4; [*The Bousfield Classes of E(n) and K(n)*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture23.pdf), Lecture 23; and [*Monochromatic Layers*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture34.pdf), Lecture 34, Definition 1.
- Douglas C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Princeton University Press, 1992, the chromatic tower and its layers.
