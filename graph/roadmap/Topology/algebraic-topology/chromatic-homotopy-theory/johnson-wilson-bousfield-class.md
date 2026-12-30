# Bousfield class of Johnson–Wilson theory

Fix a prime $p$ and an integer $n\geq 0$. Write $E(i)$ for Johnson–Wilson
theory and $K(i)$ for Morava $K$-theory at $p$. For every spectrum $X$,
$E(n)\wedge X$ is zero if and only if $K(i)\wedge X$ is zero for all
$0\leq i\leq n$. Here $E(0)=K(0)=H\mathbb Q$. This is the equality
of Bousfield classes
$\langle E(n)\rangle=\langle K(0)\vee\cdots\vee K(n)\rangle$,
where $\vee$ denotes the coproduct of spectra and the Bousfield class
of a spectrum is determined by which smash products with it are zero.
The equality of classes does not assert a wedge decomposition of $E(n)$.

## Depends on

- [Johnson–Wilson theory](johnson-wilson-theory.md)
- [Morava K-theory](morava-k-theory.md)
- [Eilenberg–MacLane spectra](../stable-homotopy-theory/spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Zero object and coproducts of spectra](../stable-homotopy-theory/spectra-and-framed-bordism/stable-infinity-category-sp.md)
- [Smash product of spectra](../stable-homotopy-theory/smash-product-of-spectra.md)

## Proof depends on

- [The Brown–Peterson spectrum](../complex-oriented-cohomology/brown-peterson-spectrum.md)
- [Height strata in p-typical coordinates](height-strata.md)
- [Relative smash product of module spectra](relative-smash-of-module-spectra.md)

## Expansion

The missing result for $n\geq 1$ is the adjacent-height comparison

$$
\langle E(n)\rangle=\langle E(n-1)\vee K(n)\rangle.
$$

Its inputs are the Bousfield class of the periodic Brown–Peterson
spectrum $v_n^{-1}BP$ and the effect on acyclic spectra of the quotient
by the lower height ideal $I_n=(p,v_1,\ldots,v_{n-1})\subset BP_*$.
Here the $v_i$ are the Brown–Peterson generators, and $I_1=(p)$.

## Sources

- Jacob Lurie, [*The Bousfield Classes of E(n) and K(n)*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture23.pdf), Lecture 23, Proposition 2.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Theorem 7.3.2(a)–(d).
