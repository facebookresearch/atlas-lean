# Four-probe resistance is a conformal invariant

Let $\Omega \subset \mathbb{R}^2$ be a bounded simply connected domain with piecewise smooth boundary, carrying a homogeneous isotropic conductor of uniform thickness and sheet resistance $R_s$, with four point contacts on $\partial\Omega$. A four-probe resistance is a difference of values of the steady potential $u$ at two contacts, divided by the current, where $u$ solves the Neumann problem $\Delta u = 0$ in $\Omega$ with no normal current across the boundary away from the two active contacts and point sources of strength $\pm I R_s$ there.

**Claim.** Each four-probe resistance is unchanged by a conformal bijection of $\Omega$ onto another such domain that carries the contacts to the image contacts.

Two facts give this. In two dimensions a harmonic function stays harmonic under a conformal change of variable, and the no-flux boundary condition is preserved because a conformal map preserves angles, hence the normal direction along the boundary; the logarithmic singularity of a point source is likewise preserved, with the same strength, since a conformal map is locally a rotation and a scaling and the additive constant from the scaling cancels in a difference of potentials. So the transported potential solves the transported problem, and the resistance, being a difference of potential values at contacts divided by the same current, is the same number.

By the Riemann mapping theorem, with boundary correspondence for a domain with piecewise smooth boundary, there is a conformal bijection of $\Omega$ onto the upper half-plane taking the four contacts to four real points, and it preserves their cyclic order. The [half-plane computation](van-der-pauw-half-plane.md) therefore applies to every such $\Omega$, which is what makes the van der Pauw relation independent of the sheet's shape.

## Depends on

- [Four-probe resistances of a half-plane with four boundary contacts](van-der-pauw-half-plane.md)

## Proof depends on

None.

## Remarks

Simple connectedness is used twice and cannot be dropped: the Riemann mapping theorem needs it, and the relation genuinely fails for a sheet with a hole. Conformal invariance of the Dirichlet energy is special to two dimensions, which is why the argument does not extend to a three-dimensional sample.

## Sources

- L. J. van der Pauw, "A method of measuring specific resistivity and Hall effect of discs of arbitrary shape", *Philips Research Reports* 13, 1–9 (1958), the conformal-mapping step reducing an arbitrary simply connected shape to the half-plane.
- K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, "Determination of topological properties of thin samples by the van der Pauw method", [arXiv:1905.09775v1](https://arxiv.org/abs/1905.09775v1) (2019), Eq. (2) and the statement for simply connected domains, together with the failure of the relation when the sample is not simply connected.
