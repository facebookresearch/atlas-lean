# Ashtekar self-dual connection variables

**Definition.** On a spatial slice with densitized triad $\tilde E^a_i$, extrinsic curvature $K_a{}^i$ and triad spin connection $\Gamma_a{}^i$, Ashtekar's connection is the complex one-form $A_a{}^i = \Gamma_a{}^i + i K_a{}^i$ valued in the complexified Lie algebra $\mathfrak{su}(2)_{\mathbb{C}} \cong \mathfrak{sl}(2, \mathbb{C})$, taken as the configuration variable canonically conjugate to $\tilde E^a_i$.

**Definition.** On an oriented three-manifold $\Sigma$, choose a positively oriented co-triad $e_a{}^i$ ($i=1,2,3$) with metric $q_{ab}=e_a{}^i e_b{}^j\delta_{ij}$ and extrinsic-curvature data $K_{ab}=K_{ba}$. These are kinematical phase-space variables; no solution of the field equations is assumed.

1. The densitized triad is $\tilde E^a_i = \det(e)\, e^a{}_i$, where $\det(e)=\sqrt{\det q}>0$ in oriented coordinates and $e^a{}_i$ is the inverse triad, and $K_a{}^i = K_{ab}\, e^{b i}$.
2. The spin connection $\Gamma_a{}^i$ is the unique solution of $\partial_{[a} e_{b]}{}^i + \epsilon^i{}_{jk}\, \Gamma_{[a}{}^j e_{b]}{}^k = 0$.
3. Ashtekar's self-dual connection is $A_a{}^i = \Gamma_a{}^i + i K_a{}^i$, valued in $\mathfrak{su}(2)_{\mathbb{C}}$; for a real parameter $\gamma > 0$ (the Barbero–Immirzi parameter) the real connection $A^{(\gamma)}{}_a{}^i = \Gamma_a{}^i + \gamma K_a{}^i$ is $\mathfrak{su}(2)$-valued.
4. With the action normalized by the factor $1/(16\pi G)$ (units $c = 1$; the self-dual action for $\beta = i$, the Holst action for $\beta = \gamma$), the canonical pair $(A_a{}^i, \tilde E^b_j)$ has Poisson brackets $\{A_a{}^i(x), \tilde E^b_j(y)\} = 8\pi G\, \beta\, \delta_a{}^b \delta^i{}_j\, \delta^3(x, y)$ and $\{A, A\} = \{\tilde E, \tilde E\} = 0$, where $\beta = i$ for the self-dual connection and $\beta = \gamma$ for the real one.

## Depends on


- [Extrinsic curvature of a spacelike hypersurface](spacelike-slice-extrinsic-curvature.md)
- [Densitized triad of an orthonormal coframe](densitized-triad.md)
- [Spin connection compatible with a spatial coframe](triad-spin-connection.md)

## Proof depends on

None.

## Expansion

The geometric prerequisites are the [induced metric and extrinsic curvature](spacelike-slice-extrinsic-curvature.md), the [densitized triad](densitized-triad.md), and the [compatible spin connection](triad-spin-connection.md). The remaining canonical prerequisites are the ADM phase space, its Poisson bracket and constraints, and the passage to the connection Gauss constraint $\mathcal D_a\tilde E^a_i=0$ and vector constraint.

The [scalar constraint identity](ashtekar-scalar-constraint-identity.md) gives the vacuum scalar constraint at zero cosmological constant, including the self-dual curvature polynomial and the extra term for the real Barbero–Immirzi connection. Separate steps are the Lorentzian reality conditions on the complex variables and their role in the choice of a real connection, and Barbero's polynomial reformulation for nondegenerate triads: the real scalar constraint is first rewritten in triad variables and then multiplied by $(\det\tilde E)^2$. That polynomial is not the self-dual curvature polynomial.

The convention comparison must track the sign of $K$, the choice of self-dual projection (including the use of $-\mathrm i$ in place of $+\mathrm i$), and the derivation of the $8\pi G\beta$ bracket factor used in the [area spectrum](loop-quantum-gravity-area-spectrum.md). The observable constructions are loop holonomies of $A$ and their traces as used in the [trace identity](sl2-trace-identity.md), and surface fluxes of $\tilde E$ and their use in constructing the [area operator](loop-quantum-gravity-area-spectrum.md).

## Sources

- A. Ashtekar, "New variables for classical and quantum gravity", Physical Review Letters 57 (1986), 2244–2247. https://doi.org/10.1103/PhysRevLett.57.2244
- J. F. Barbero G., "Real Ashtekar variables for Lorentzian signature space-times", Physical Review D 51 (1995), 5507–5510; [arXiv:gr-qc/9410014v1](https://arxiv.org/abs/gr-qc/9410014v1), Eq. (8) and the paragraph following Eq. (14) (densitizing the real scalar constraint for nondegenerate triads). https://doi.org/10.1103/PhysRevD.51.5507
- G. Immirzi, "Real and complex connections for canonical gravity", Classical and Quantum Gravity 14 (1997), L177–L181; [arXiv:gr-qc/9612030v1](https://arxiv.org/abs/gr-qc/9612030v1), Eqs. (7) and (9), with $\beta=i$ for the self-dual choice. https://doi.org/10.1088/0264-9381/14/10/002
- C. Rovelli and L. Smolin, "Loop space representation of quantum general relativity", Nuclear Physics B 331 (1990), 80–152. https://doi.org/10.1016/0550-3213(90)90019-A
- A. Ashtekar and J. Lewandowski, "Background independent quantum gravity: a status report", Classical and Quantum Gravity 21 (2004), R53–R152; arXiv:gr-qc/0404018v2, §II.C, Eqs. (2.17)–(2.21) (spin connection, extrinsic curvature, and $\tilde E=8\pi G\gamma P$); Eq. (2.26) gives the unit bracket with $P$, hence the stated real bracket with $\tilde E$. https://doi.org/10.1088/0264-9381/21/15/R01
