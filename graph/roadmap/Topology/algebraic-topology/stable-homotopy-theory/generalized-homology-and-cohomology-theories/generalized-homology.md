# Generalized homology represented by a spectrum

Use the comparison of models to choose a sequential CW spectrum
with spaces $E_m$ representing $E$.
For a based CW complex $X$ its reduced homology groups are

$$
\widetilde E_q(X)=\mathop{\mathrm{colim}}_{m\,:\,m+q\ge 2}
  \pi_{m+q}(E_m\wedge X),\qquad q\in\mathbb Z.
$$

The transitions use suspension and the structure maps of $E$.
This gives a reduced homology theory on based CW complexes. For
unbased spaces use the disjoint-basepoint construction.

## Depends on

- [Sequential spectra of based spaces](../spectra-and-the-stable-homotopy-category/sequential-spectra.md): the sequential CW representative and its structure maps give the colimit.
- [Sequential and symmetric models of spectra](../spectra-and-the-stable-homotopy-category/sequential-spectrum-comparison.md): choose the sequential representative of the spectrum.
- [Smash product of based spaces](../smash-product-of-based-spaces.md): the formula uses the levelwise products with $X$.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.F, for homology with coefficients in a spectrum.
- Douglas C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Princeton University Press, 1992, Definition A.3.4.
