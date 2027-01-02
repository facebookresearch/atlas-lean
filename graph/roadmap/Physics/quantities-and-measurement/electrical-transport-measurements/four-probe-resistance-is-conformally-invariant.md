# Four-probe resistance is a conformal invariant

Let $\Omega \subset \mathbb{R}^2$ be a bounded simply connected domain whose boundary is a piecewise smooth Jordan curve, carrying a homogeneous isotropic conductor of uniform thickness and sheet resistance $R_s>0$, with four distinct point contacts on $\partial\Omega$. A current $I \neq 0$ enters at one contact $P$ and leaves at another contact $Q$. The two remaining contacts are passive voltage probes and carry no current. The steady potential $u$ is harmonic in $\Omega$, is continuous on $\overline\Omega$ away from $P$ and $Q$, has no normal current across the boundary away from $P$ and $Q$, and has a pure point source at $P$ and a pure point sink at $Q$, in the following sense. Let $z$ be a conformal coordinate that flattens the boundary at a contact: it takes a neighborhood of the contact in $\overline\Omega$ to a neighborhood of $0$ in the closed upper half-plane, with the contact at $0$. Then

$$u = -\frac{I R_s}{\pi} \log |z| + O(1) \ \text{ at } P, \qquad u = \frac{I R_s}{\pi} \log |z| + O(1) \ \text{ at } Q,$$

and in the coordinate $z$ the bounded remainders are smooth up to the boundary, by reflection. These conditions determine $u$ up to an additive constant. A four-probe resistance is the difference of the values of $u$ at the two voltage probes, divided by $I$.

**Claim.** Each four-probe resistance is unchanged by a conformal bijection of $\Omega$ onto another such domain with the same sheet resistance, carrying the four contacts to their images. The target may also be the upper half-plane with its closure taken in the Riemann sphere, provided the contacts are finite and the source–sink potential has a finite limit at infinity.

The argument uses the weak Neumann flux identity under conformal transport, with boundary correspondence at the contacts, together with the logarithmic form of the two singularities. The potential satisfies

$$\int_\Omega \nabla u \cdot \nabla \varphi \, dA = I R_s \bigl(\varphi(P) - \varphi(Q)\bigr)$$

for every continuous function $\varphi$ on $\overline\Omega$ that has finite Dirichlet integral and is constant near $P$ and near $Q$. This one identity contains the equation in $\Omega$, the zero normal current away from $P$ and $Q$, and the strengths of the two point sources. It does not say that the singularities are logarithmic: in the half-plane with a contact at $0$, the function $\mathrm{Re}(1/z)$ is harmonic, has no normal current across the real axis away from $0$ and no net flux through small half-circles about $0$, so adding a multiple of it to $u$ keeps the identity and changes the voltages at the probes. This is why the form of the singularities is part of the conditions on $u$.

A conformal bijection between Jordan domains extends to a homeomorphism of their closures, so it carries contacts to contacts and test functions to test functions, and it leaves the integral on the left unchanged, because the Dirichlet integral is a conformal invariant in two dimensions. It also carries flattening coordinates to flattening coordinates. Two such coordinates at one contact differ by a conformal map that fixes $0$ and is real on the real axis, which extends by reflection with nonzero derivative at $0$, so their logarithms differ by a bounded function and the coefficients $\mp I R_s/\pi$ are preserved. So the transported potential solves the transported problem, and the resistance, being a difference of potential values at contacts divided by the same current, is the same number. No derivative of the map of $\Omega$ at a boundary point is used: at a corner it can vanish, as for $z \mapsto z^2$, which flattens a right angle.

By the Riemann mapping theorem, with boundary correspondence for a Jordan domain, there is a conformal bijection of $\Omega$ onto the upper half-plane, with its closure taken in the Riemann sphere, taking the four contacts to four real points, and it preserves their cyclic order. The preimage of infinity is a boundary point distinct from the contacts, so continuity there gives the required finite limit. The [half-plane computation](van-der-pauw-half-plane.md) therefore applies to every such $\Omega$, which is what makes the van der Pauw relation independent of the sheet's shape.

## Depends on

- [Four-probe resistances of a half-plane with four boundary contacts](van-der-pauw-half-plane.md)

## Proof depends on

None.

## Remarks

Simple connectedness is used twice and cannot be dropped: the Riemann mapping theorem needs it, and the relation can fail for a sheet with a hole. Conformal invariance of the Dirichlet energy is special to two dimensions, which is why the argument does not extend to a three-dimensional sample.

## Sources

- L. J. van der Pauw, "A method of measuring specific resistivity and Hall effect of discs of arbitrary shape", *Philips Research Reports* 13, 1–9 (1958), the conformal-mapping step reducing an arbitrary simply connected shape to the half-plane.
- K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, "Determination of topological properties of thin samples by the van der Pauw method", [arXiv:1905.09775v1](https://arxiv.org/abs/1905.09775v1) (2019), Eq. (2) and the statement for simply connected domains, together with the failure of the relation when the sample is not simply connected.
