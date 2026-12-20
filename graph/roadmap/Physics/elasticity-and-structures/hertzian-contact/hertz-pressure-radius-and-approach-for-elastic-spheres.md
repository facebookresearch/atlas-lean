# Hertz pressure, radius and approach for elastic spheres

Let two homogeneous isotropic linearly elastic spheres have radii $R_i>0$, Young's moduli $E_i>0$ and Poisson ratios $-1<\nu_i<1/2$, $i=1,2$. They are pressed together by a normal force $F>0$ without friction or adhesion. Use the small-strain half-space model with quadratic initial gap, small slopes in the undeformed and deformed surfaces, and contact radius small compared with both radii. Write $R$ and $E^*$ for the reduced radius and effective modulus.

The unilateral contact problem has a solution with contact disc $0\le r\le a$, where $r$ is distance from the contact axis in the tangent plane. The contact radius $a$, approach $\delta$ of distant points and peak pressure $p_0$ are

$$
a=\left(\frac{3FR}{4E^*}\right)^{1/3},\qquad
\delta=\frac{a^2}{R},\qquad p_0=\frac{3F}{2\pi a^2}.
$$

The compressive pressure is $p(r)=p_0\sqrt{1-r^2/a^2}$ for $0\le r\le a$ and zero outside. These formulas describe the local half-space approximation, not the full finite-sphere boundary problem.

## Depends on

- [Reduced radius and modulus for two spheres](reduced-radius-and-modulus-for-two-spheres.md)
- [Unilateral half-space problem for two spheres](unilateral-half-space-problem-for-two-spheres.md)
- [Surface displacement under Hertz pressure](surface-displacement-under-hertz-pressure.md)

## Proof depends on

- [Nonnegative polar integration (real-pair form)](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md)
- [Admissible frictionless contact states](../contact-and-tribology/contact-and-lubrication/is-admissible-contact-zero-tangent-iff.md)

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=29), Springer (2019), §§1.1–1.2, pp. 1–2, and §2.2, p. 6, for the model assumptions; §§2.4 and 2.5.3, pp. 10 and 15–16, (2.28)–(2.31), for the two-sphere reduction, disc, approach, load and pressure. The book uses $p_0$ for the mean rather than the peak.
- M. Gonzalez and A. M. Cuitiño, [*A nonlocal contact formulation for confined granular systems*](https://web.ics.purdue.edu/~gonza226/papers/GonzalezCuitino2011.pdf#page=5), *J. Mech. Phys. Solids* 60 (2012), §2.1, pp. 335–336, first approximation and (1), for the peak pressure; §2.2, pp. 336–337, (4), (6)–(9) and Fig. 3, for two spheres when nonlocal loading terms are omitted.
- For Hertz theory: K. L. Johnson, [*Contact Mechanics*](https://doi.org/10.1017/CBO9781139171731), Cambridge University Press (1985) (not read; unverified).
- For contact stresses in machine elements: J. E. Shigley and C. R. Mischke, [*Mechanical Engineering Design*](https://libcat.canterbury.ac.nz/Record/759056), 6th ed., McGraw-Hill (2001) (not read; unverified).
