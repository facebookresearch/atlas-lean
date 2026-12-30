# Plasticity

The deviatoric return map sends a trial deviator to its nearest point in a fixed,
pressure-independent yield set of symmetric trace-free stresses. The yield set is nonempty,
closed and convex.

## Isotropic elasticity

For shear modulus $\mu>0$, the associative return is the unique
[Frobenius projection](deviatoric-return-map-in-the-frobenius-metric/deviatoric-return.md)
of the trial deviator. The stress correction is $2\mu$ times the plastic strain increment.

- [Deviatoric return map in the Frobenius metric](deviatoric-return-map-in-the-frobenius-metric/README.md)
- [When the isotropic plastic strain increment vanishes](zero-isotropic-plastic-increment.md)

## Elasticity on the deviatoric stress space

A self-adjoint positive definite elastic operator $C$ on this space determines the metric
for the projection.

- [Compliance inner product on deviatoric stresses](deviatoric-compliance-inner-product.md)
- [Associative return in the compliance metric](associative-return-in-the-compliance-metric.md)

## Scope and caveats

- Closedness matters. An open ball has no nearest point to a trial stress outside it.
- An elastic operator coupling volumetric and deviatoric stresses requires a different state space.
- The shear formula excludes pressure-dependent yield surfaces and contact cones.
- The yield set is fixed throughout the step. Hardening, volumetric plastic strain and general
  algorithms for anisotropic plasticity lie outside this model.

## Question for source verification

Do the return-mapping conventions in the cited chapters agree with the formulas above,
including the factor $2\mu$ in the isotropic correction and the restriction of $C$ to
deviatoric stresses?

## Sources

- J. C. Simo and T. J. R. Hughes, *Computational Inelasticity*, Springer, 1998, Chapters 2–3 (return mapping).
