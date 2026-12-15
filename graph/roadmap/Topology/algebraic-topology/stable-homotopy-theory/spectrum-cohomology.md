# The reduced cohomology theory of a spectrum

Choose a sequential $\Omega$-spectrum with spaces $E_m$ representing $E$
through the comparison of models. For
each integer $q$, on based CW complexes put

$$
\widetilde E^q(X)=[\Sigma^m X,E_{m+q}]_*,
\qquad m\geq \max(0,-q),
$$

using based homotopy classes of maps of spaces. The adjoint structure
equivalences identify these groups as $m$ increases, and the resulting
functors form a reduced cohomology theory with its suspension
isomorphisms.

## Proof sketch

The suspension-loop adjunction and the adjoint structure equivalences
give the same represented groups at adjacent levels. For a based CW
inclusion $A\subseteq X$, the quotient $\Sigma^m(X/A)$ is the cofiber
of the suspended inclusion. Based maps into $E_{m+q}$ give the exact
sequence of homotopy classes by the cofiber sequence. Maps out of a
wedge are specified independently on each summand.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [Sequential spectra of based spaces](sequential-spectra.md)
- [Sequential and symmetric models of spectra](sequential-spectrum-comparison.md)

## Proof depends on

- [Smash product of based spaces](smash-product-of-based-spaces.md), for the suspension of based CW complexes.
- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md), so the quotient represents the homotopy cofiber.
- [Smash product of based spaces](smash-product-of-based-spaces.md)
- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md)
- [The suspension-loop identification on based homotopy classes](suspension-loop-homotopy-classes.md)
- [Exactness of the Puppe sequence on based homotopy classes](puppe-sequence-exactness.md)

## Expansion

Prove that the suspension–loop identification and the exactness of the Puppe sequence give the long exact sequence of the theory, with induced maps compatible with the identifications between levels, using the bijection on homotopy classes induced by a weak homotopy equivalence (Hatcher, Proposition 4.22).

## Sources

- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974, Part III, §6, Proposition 6.1 and the discussion following it, for the represented theory and its passage to based CW complexes.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.F, for cohomology represented by an $\Omega$-spectrum.
