# One-electron Coulomb eigenfunctions in three dimensions

Let $\gamma>0$ and let $h_\gamma=-\Delta-\gamma/|x|$ on $H^2(\mathbb R^3;\mathbb C)\subset L^2(\mathbb R^3;\mathbb C)$. For integers $k,\ell,q$ with $|q|\le\ell\le k$, take the [normalized radial factor](../bound-states-of-the-radial-coulomb-equation/normalized-radial-coulomb-eigenfunctions.md) $R_{k,\ell}$ at coupling $\gamma$ and the [spherical harmonic](../angular-channels-and-the-radial-origin-condition/reducing-spherical-harmonic-channels-of-a-radial-potential.md) $Y_\ell^q$ normalized for surface area measure on the unit sphere. Set

$$
\psi_{k,\ell,q}(x)=R_{k,\ell}(|x|)\,Y_\ell^q(x/|x|)\qquad(x\ne0).
$$

This function represents a unit vector in $L^2(\mathbb R^3;\mathbb C)$ belonging to the operator domain $H^2(\mathbb R^3;\mathbb C)$, and

$$
h_\gamma\psi_{k,\ell,q}=-\left(\frac{\gamma}{2(k+1)}\right)^2\psi_{k,\ell,q}.
$$

## Depends on

- [Fixed-nucleus Coulomb Hamiltonian for one or two electrons](fixed-nucleus-coulomb-hamiltonian.md)
- [Spectrum and eigenvalues of a closed operator](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Surface measure on the unit sphere](../../../Analysis/harmonic-analysis/sphere-restriction-exponent/surface-measure.md)
- [Reducing spherical harmonic channels of a radial potential](../angular-channels-and-the-radial-origin-condition/reducing-spherical-harmonic-channels-of-a-radial-potential.md)
- [Normalized Coulomb radial eigenfunctions](../bound-states-of-the-radial-coulomb-equation/normalized-radial-coulomb-eigenfunctions.md)

## Proof depends on

- [Reducing spherical harmonic channels of a radial potential](../angular-channels-and-the-radial-origin-condition/reducing-spherical-harmonic-channels-of-a-radial-potential.md)
- [Restriction to reducing summands](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/graph-closure-under-orthogonal-decomposition/restriction-to-reducing-summands.md): inclusion of each channel domain in the full operator domain.
- [Unitary removal of the three-dimensional radial weight](../angular-channels-and-the-radial-origin-condition/unitary-removal-of-the-three-dimensional-radial-weight.md)
- [Origin condition in the full-space radial realization](../angular-channels-and-the-radial-origin-condition/origin-condition-in-the-full-space-radial-realization.md)
- [Normalized Coulomb radial eigenfunctions](../bound-states-of-the-radial-coulomb-equation/normalized-radial-coulomb-eigenfunctions.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=280), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), author's online edition. §10.4, Theorem 10.10, (10.64)–(10.66), p. 268, gives an orthonormal basis of each eigenspace of the full operator $H^{(1)}$, with the principal index starting at zero. [§10.2, (10.5) and the discussion before (10.6), p. 258](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=270), specifies $D(H^{(1)})=H^2(\mathbb R^3)$ and self-adjointness.
- Teschl, same edition, [§10.4, (10.45)–(10.51) and Theorem 10.9, pp. 265–266](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=277), for the reducing channels, the image of the full operator domain in (10.50) and the radial boundary condition. [§2.5, Lemma 2.25, (2.101), p. 90](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=102), gives the inclusion of the restricted domain in the original domain. See §10.2, (10.17), p. 260, and §10.3, Theorem 10.8, (10.40), p. 263, for the angular measure and normalized spherical harmonics.
