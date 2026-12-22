# Hill–Hopkins–Ravenel Gap Theorem

Work at the prime $2$. Let $G=C_{2^n}$ be cyclic with $n\ge 1$, and write $\rho_G$ for its real regular representation. Form the equivariant ring spectrum

$$
R_G=MU^{((G))}=N_{C_2}^G MU_{\mathbb R}.
$$

Here $MU_{\mathbb R}$ is Real bordism, built from complex Thom spaces with the conjugation action of $C_2$. The multiplicative norm $N_{C_2}^G$ is the smash product indexed by $G/C_2$ with its induced action.

For any integer $\ell$ and any equivariant stable class $D\in\pi_{\ell\rho_G}^G R_G=[S^{\ell\rho_G},R_G]^G$, invert $D$ by taking the homotopy colimit of the multiplication maps

$$
R_G \longrightarrow \Sigma^{-\ell\rho_G}R_G
\longrightarrow \Sigma^{-2\ell\rho_G}R_G \longrightarrow \cdots .
$$

The derived categorical fixed points of this localization have a gap in three consecutive degrees:

$$
\pi_i\big((D^{-1}R_G)^G\big)=\pi_i^G(D^{-1}R_G)=0
\qquad (i=-3,-2,-1).
$$

## Expansion

- Construct the norm and the localization in orthogonal $G$-spectra, with suspension by representation spheres and derived fixed points.
- Separate the Slice Theorem for $R_G$, the Cell Lemma for even isotropic slice cells, and convergence of the slice spectral sequence. Account for shifts by the regular representation and passage to the homotopy colimit.

## Depends on

- [Orthogonal spectra](../spectra-and-framed-bordism/orthogonal-spectra.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Ring spectra](../ring-spectra.md)
- [Complex cobordism](../../complex-oriented-cohomology/complex-cobordism.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)

## Proof depends on

- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md), for the underlying spectrum of the constant-coefficient equivariant theory.

## Sources

- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, [*On the nonexistence of elements of Kervaire invariant one*](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n1-p01-p.pdf), *Annals of Mathematics* **184** (2016), 1–262, §8, especially Lemma 8.2 and Theorem 8.5 (pp. 103–104); §§2.2.2–2.2.3, 2.2.7, 2.5.1, 3.1–3.2, 5.1, 9.2 (p. 113) and B.12.7 for the constructions and conventions; Corollary 4.25, Theorem 4.42 and Theorem 6.1 for the slice filtration.
