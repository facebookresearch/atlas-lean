# Van der Pauw theorem

For a thin, homogeneous, simply connected conducting sheet with four point contacts on its edge, the two four-probe resistances satisfy $e^{-\pi R_A/R_s} + e^{-\pi R_B/R_s} = 1$, where $R_s$ is the sheet resistance, whatever the sheet's shape.

Let $\Omega \subset \mathbb R^2$ be a bounded simply connected domain whose boundary is a piecewise smooth Jordan curve, occupied by a homogeneous isotropic conductor of resistivity $\rho > 0$ and uniform thickness $d > 0$, with sheet resistance $R_s = \rho/d$. Let $A, B, C, D$ be four distinct points of $\partial\Omega$ in this cyclic order, used as point contacts. The steady potential $u$ for a nonzero current $I$ entering at one contact and leaving at another is the solution, unique up to a constant, of $\Delta u = 0$ in $\Omega$ that is continuous on $\overline\Omega$ away from the two contacts, has zero normal current on $\partial\Omega$ away from them, and has a pure logarithmic source at each: in a conformal coordinate $z$ that flattens the boundary there (it takes a neighborhood of the contact in $\overline\Omega$ to a neighborhood of $0$ in the closed upper half-plane, with the contact at $0$, as in the [conformal-invariance lemma](four-probe-resistance-is-conformally-invariant.md)), $u = \mp\frac{I R_s}{\pi}\log|z|$ plus a bounded remainder, with the minus sign where the current enters. Define $R_A = (u(D) - u(C))/I$ for current entering at $A$ and leaving at $B$, and $R_B = (u(A) - u(D))/I$ for current entering at $B$ and leaving at $C$.

**Theorem.** Under these hypotheses $R_A, R_B > 0$ and

$$
\exp\!\Big(-\frac{\pi R_A}{R_s}\Big) + \exp\!\Big(-\frac{\pi R_B}{R_s}\Big) = 1.
$$

The hypotheses matter: for a sheet with a hole, for anisotropic or inhomogeneous material, and for contacts of finite size away from the point-contact limit, they no longer guarantee this formula with $R_s = \rho/d$. A constant positive anisotropic conductivity tensor, for instance, reduces by a linear change of coordinates to a scalar one, the geometric mean of its two principal conductivities, and the formula then holds with $R_s$ computed from that conductivity. Given $R_A$ and $R_B$, the equation has a [unique positive solution](unique-sheet-resistance-from-van-der-pauw.md), which is how $R_s$ is measured.

## Depends on

None.

## Proof depends on

- [Four-probe resistances of a half-plane with four boundary contacts](van-der-pauw-half-plane.md)
- [Four-probe resistance is a conformal invariant](four-probe-resistance-is-conformally-invariant.md)

## Proof outline

Two steps. For the upper half-plane with contacts at real points $a < b < c < d$, the boundary point-source potential gives both resistances in closed form, and the relation reduces to the identity $(c - b)(d - a) + (b - a)(d - c) = (c - a)(d - b)$, which holds for all real $a, b, c, d$. For a general $\Omega$, the Riemann mapping theorem supplies a conformal bijection onto the half-plane carrying the contacts to real points in the same cyclic order, and each four-probe resistance is a conformal invariant, so the half-plane value is the value for $\Omega$.

What the two pages above leave to the ambient theory: existence and uniqueness, up to a constant, of the Neumann problem with boundary point sources, and positivity of $R_A$ and $R_B$, which also follows from the maximum principle.

## Sources

- L. J. van der Pauw, *A method of measuring specific resistivity and Hall effect of discs of arbitrary shape*, Philips Research Reports 13, 1–9 (1958).
- University of California, Berkeley, Physics 111B Advanced Experimentation Laboratory, *Van Der Pauw Theorem* (Hall Effect in Semiconductor), [lab page](https://experimentationlab.berkeley.edu/appendices/SHE-Van-Der-Pauw-Theorem/).
- K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, *Determination of topological properties of thin samples by the van der Pauw method*, arXiv preprint (2019), [arXiv:1905.09775v1](https://arxiv.org/abs/1905.09775v1), Eq. (2) and its statement for simply connected domains.
