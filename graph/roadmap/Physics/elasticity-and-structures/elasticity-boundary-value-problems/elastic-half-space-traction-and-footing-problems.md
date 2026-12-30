# Surface tractions and footing stresses in an elastic half-space

Determine the stress field in a homogeneous isotropic elastic half-space with prescribed surface traction on a loaded region and zero traction on the rest of the boundary. Include a concentrated boundary load and the stress distributions beneath footings. The radial resultant of the Boussinesq vertical stress alone does not determine the vector solution.

## Depends on

- [Cauchy traction vector](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Huber stress components beneath a parabolic indenter](huber-stress-components-beneath-a-parabolic-indenter.md): a distributed-load case for comparison, with compression negative.

## Proof depends on

- [Boussinesq vertical stress under a point load](../boussinesq-point-load-on-an-elastic-half-space/boussinesq-vertical-stress.md): the vertical component for a concentrated normal load, with compression positive.
- [The Boussinesq radial resultant equals the load at positive depth](../boussinesq-point-load-on-an-elastic-half-space/integral-boussinesq-resultant.md): the radial force check at positive depth.

## Expansion

Formulate the vector boundary-value problem, including the constitutive law, the boundary condition at the load point and the behavior at infinity. Give the Boussinesq displacement and stress fields and verify equilibrium, the traction away from the load and the concentrated force at the origin. For distributed loads, justify superposition and derive the stress fields under footings. For the parabolic indenter, derive the contact pressure and its disk average. Verify that the resulting subsurface normal and shear stresses agree with the scaled Huber profiles using a common sign convention.

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics: Exact Solutions of Axisymmetric Contact Problems*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=28), Springer (2019), §2.5.3, pp. 15–18, (2.28)–(2.33), for the parabolic contact case.
- S. P. Timoshenko and J. N. Goodier, *Theory of Elasticity*, 3rd edition, McGraw-Hill, 1970, Section 138 (not read; unverified).
