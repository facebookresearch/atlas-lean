# Plane gravitational waves in linearized gravity

Small perturbations $h$ of flat spacetime obey a wave equation in the Lorenz gauge. In the transverse-traceless gauge a vacuum plane wave has exactly two polarizations. For two free test masses separated along a transverse direction, the fractional change of their proper separation is half the strain projected on that direction.

Let $\eta = \operatorname{diag}(-1, 1, 1, 1)$ on $\mathbb{R}^4$ (with $c = 1$) and consider metrics $g = \eta + h$ with $h_{\mu\nu}$ symmetric and smooth, to first order in $h$. Put $\bar h_{\mu\nu} = h_{\mu\nu} - \tfrac12 \eta_{\mu\nu} h$ with $h = \eta^{\mu\nu}h_{\mu\nu}$, and $\Box = \eta^{\mu\nu}\partial_\mu\partial_\nu$.

1. Under $h_{\mu\nu} \mapsto h_{\mu\nu} + \partial_\mu\xi_\nu + \partial_\nu\xi_\mu$ the linearized Riemann tensor is unchanged. Every $h$ is gauge equivalent to one in the Lorenz gauge $\partial^\mu \bar h_{\mu\nu} = 0$.
2. In the Lorenz gauge the linearized vacuum Einstein equations are equivalent to $\Box \bar h_{\mu\nu} = 0$.
3. Every vacuum solution of the form $h_{\mu\nu} = \mathrm{Re}\big(\epsilon_{\mu\nu} e^{i\omega(z - t)}\big)$ with $\omega > 0$ is gauge equivalent to one in the transverse-traceless gauge, $h_{0\mu} = 0$, $h^i{}_i = 0$, $\partial^i h_{ij} = 0$, where

    $$
    h_{ij} = \mathrm{Re}\Big[ \big( h_+ (e_x \otimes e_x - e_y \otimes e_y) + h_\times (e_x \otimes e_y + e_y \otimes e_x) \big)_{ij}\, e^{i\omega(z - t)} \Big]
    $$

    for unique $h_+, h_\times \in \mathbb{C}$: the space of physical polarizations is two-dimensional over $\mathbb{C}$.

4. In that gauge the linearized curvature component is $R_{0i0j} = -\tfrac12 \ddot h_{ij}$, and two free test masses at rest at transverse separation $L e_x$ have proper separation $L\big(1 + \tfrac12 \mathrm{Re}(h_+ e^{i\omega(z - t)})\big)$ to first order in $h$.

## Depends on

- [Einstein field equation with matter and cosmological constant](general-relativity-foundations/einstein-equation-with-matter.md): the vacuum field equation $\mathrm{Ric} = 0$ and the curvature convention whose linearization parts 1 and 2 use
- [Geodesic deviation as tidal acceleration](general-relativity-foundations/geodesic-deviation-tidal-acceleration.md): the relative acceleration of free test masses in part 4

## Proof depends on

- [Einstein field equation with matter and cosmological constant](general-relativity-foundations/einstein-equation-with-matter.md): linearizing the Ricci tensor of $\eta + h$
- [Geodesic deviation as tidal acceleration](general-relativity-foundations/geodesic-deviation-tidal-acceleration.md): the deviation equation integrated in part 4

## Expansion

Prerequisites a good expansion adds as pages: the linearized Christoffel symbols and Riemann tensor of $\eta + h$; the linearized Einstein tensor $G^{(1)}_{\mu\nu} = -\tfrac12\Box\bar h_{\mu\nu}$ in the Lorenz gauge; existence of gauge vectors solving $\Box\xi_\nu = -\partial^\mu\bar h_{\mu\nu}$ (solvability of the wave equation); and the residual gauge freedom $\Box\xi = 0$ that removes four more components of a plane wave. The field equation and the geodesic deviation equation are stated on the foundation pages linked above; the expansion linearizes them about $\eta$. For the plane wave in part 3, $k^\mu=\omega(1,0,0,1)$ is null. The Lorenz condition is $k^\mu\bar\epsilon_{\mu\nu}=0$, where $\bar\epsilon_{\mu\nu}=\epsilon_{\mu\nu}-\tfrac12\eta_{\mu\nu}\epsilon^\lambda{}_{\lambda}$ is the trace reversal of the amplitude of $h$. Take the quotient by $\epsilon_{\mu\nu}\mapsto\epsilon_{\mu\nu}+k_\mu C_\nu+k_\nu C_\mu$ for complex covectors $C$. The change in $k^\mu\bar\epsilon_{\mu\nu}$ is $(k^\mu k_\mu)C_\nu=0$, so these gauge shifts preserve the constraint. The two transverse-traceless amplitudes in part 3 represent the quotient. Part 4 integrates the deviation equation for a short time. The curvature pages of Riemannian geometry give the definitions; the Lorentzian signature changes only signs.

- Define, for $g=\eta+h$ to first order in $h$ and with indices moved by $\eta$, the linearized Christoffel symbols $\Gamma^\alpha{}_{\beta\gamma}=\tfrac12(\partial_\gamma h^\alpha{}_\beta+\partial_\beta h^\alpha{}_\gamma-\partial^\alpha h_{\beta\gamma})$ and the linearized Riemann tensor $R_{\alpha\beta\gamma\delta}=\tfrac12(\partial_\gamma\partial_\beta h_{\alpha\delta}+\partial_\delta\partial_\alpha h_{\beta\gamma}-\partial_\gamma\partial_\alpha h_{\beta\delta}-\partial_\delta\partial_\beta h_{\alpha\gamma})$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2, Eqs. (2.2)–(2.3)).
- Prove that the linearized Riemann tensor is unchanged under $h_{\mu\nu}\mapsto h_{\mu\nu}+\partial_\mu\xi_\nu+\partial_\nu\xi_\mu$ (stated without proof in Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2.1, after Eq. (2.20)).
- Prove that in terms of $\bar h_{\mu\nu}$ the linearized Einstein tensor is $G_{\mu\nu}=\tfrac12\big(\partial_\gamma\partial_\nu\bar h^\gamma{}_\mu+\partial^\gamma\partial_\mu\bar h_{\nu\gamma}-\Box\bar h_{\mu\nu}-\eta_{\mu\nu}\partial_\gamma\partial_\delta\bar h^{\gamma\delta}\big)$ (stated without proof in Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2, Eqs. (2.4)–(2.7)).
- Prove that under $h_{\mu\nu}\mapsto h_{\mu\nu}+\partial_\mu\xi_\nu+\partial_\nu\xi_\mu$ the divergence changes as $\partial^\mu\bar h_{\mu\nu}\mapsto\partial^\mu\bar h_{\mu\nu}+\Box\xi_\nu$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2, Eqs. (2.9)–(2.12)).
- Prove that a gauge vector with $\Box\xi_\nu=-\partial^\mu\bar h_{\mu\nu}$ puts $h$ in the Lorenz gauge (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2, Eq. (2.13)).
- Prove that the wave equation $\Box\xi_\nu=-\partial^\mu\bar h_{\mu\nu}$ has a solution for every smooth $h$ (stated without proof in Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2, after Eq. (2.13)).
- Prove that in the Lorenz gauge $G_{\mu\nu}=-\tfrac12\Box\bar h_{\mu\nu}$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2, Eq. (2.14)).
- Prove that for a vacuum solution $\bar h_{\mu\nu}=\mathrm{Re}\big(A_{\mu\nu}e^{i k_\lambda x^\lambda}\big)$ in the Lorenz gauge, with $k^\mu=\omega(1,0,0,1)$, the amplitude satisfies $k^\mu A_{\mu\nu}=0$ (stated without proof in Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2, after Eq. (2.17)).
- Prove that a gauge vector with $\Box\xi_\mu=0$ keeps the Lorenz gauge (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2.1, before Eq. (2.24)).
- Prove that the gauge vector $\xi_\mu=\mathrm{Re}\big(C_\mu e^{ik_\lambda x^\lambda}\big)$ changes the amplitude to $A_{\mu\nu}+i(k_\mu C_\nu+k_\nu C_\mu)-i\eta_{\mu\nu}k^\lambda C_\lambda$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2.1, Eqs. (2.24)–(2.25)).
- Prove that the covector $C$ of Eq. (2.28) of the source, built from $A_{\mu\nu}$, $k^\mu$ and $l^\mu=\omega(1,0,0,-1)$, makes the new amplitude traceless with $A'_{0\nu}=0$ (stated without proof in Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2.1, Eqs. (2.26)–(2.28)).
- Prove that a transverse-traceless plane wave travelling along $z$ has $h_{zj}=0$ and only the components $h_{xx}=-h_{yy}$ and $h_{xy}=h_{yx}$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2.1, Eqs. (2.22)–(2.23)).
- Prove that in the transverse-traceless gauge $R_{0i0j}=-\tfrac12\ddot h_{ij}$ (stated without proof in Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 2.1, Eq. (2.21)).
- Prove that in the transverse-traceless gauge $\Gamma^i{}_{00}=0$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 3, Eq. (3.4)).
- Prove that a slowly moving free test mass in the transverse-traceless gauge keeps constant coordinates to first order in $h$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 3, Eqs. (3.2)–(3.4)).
- Prove that two free test masses at rest at $z=0$ with coordinate separation $L$ along $x$ have proper separation $\int_0^L\sqrt{g_{xx}}\,dx=L\big(1+\tfrac12 h_{xx}(t,0)\big)$ to first order in $h$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 3, Eqs. (3.5)–(3.6)).
- Prove the geodesic deviation equation $u^\beta\nabla_\beta(u^\gamma\nabla_\gamma L^\alpha)=-R^\alpha{}_{\beta\gamma\delta}u^\beta L^\gamma u^\delta$ to linear order in the separation $L$ (used without proof in Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 3, Eq. (3.7), citing Misner, Thorne and Wheeler, *Gravitation*, 1973, Chapter 21).
- Prove that in the local proper reference frame of one test mass the geodesic deviation equation reads $\ddot L^i=-R_{0i0j}L^j$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 3, Eqs. (3.8)–(3.10)).
- Prove that with $R_{0i0j}=-\tfrac12\ddot h_{ij}$ and $L^i=L^i_0+\delta L^i$, $|\delta L|\ll|L_0|$, the equation $\ddot L^i=-R_{0i0j}L^j$ integrates to $\delta L^i=\tfrac12 h_{ij}L^j_0$ (Flanagan and Hughes, 2005, arXiv:gr-qc/0501041v3, Section 3, Eqs. (3.11)–(3.12)).

## Sources

- É. É. Flanagan and S. A. Hughes, "The basics of gravitational wave theory", *New Journal of Physics* 7 (2005), 204. [doi:10.1088/1367-2630/7/1/204](https://doi.org/10.1088/1367-2630/7/1/204); [arXiv:gr-qc/0501041v3](https://arxiv.org/abs/gr-qc/0501041v3), §2: Eq. (2.3) (linearized Riemann tensor, gauge invariant under (2.8)), Eqs. (2.8)–(2.16) (gauge transformations, Lorenz gauge and $\Box\bar h_{ab} = 0$ in vacuum), and Eq. (2.17) and the text immediately following it (transversality of the amplitude of $\bar h_{ab}$); §2.1, Eqs. (2.18)–(2.28) (transverse-traceless gauge, the polarizations $h_+$ and $h_\times$, and the residual gauge transformation that reaches it), Eq. (2.21) ($R_{itjt} = -\tfrac12 \ddot h^{\mathrm{TT}}_{ij}$), pp. 5–8; §3: Eqs. (3.5)–(3.6) (proper separation of test masses on the $x$ axis) and (3.10)–(3.13) (geodesic deviation, $\delta L^i = \tfrac12 h^{\mathrm{TT}}_{ij} L^j_0$, $\delta L_x / L = \tfrac12 h_+$), pp. 14–16. Their gauge vector has the opposite sign, $h'_{ab} = h_{ab} - 2\partial_{(a}\xi_{b)}$, and they call the Lorenz gauge the Lorentz gauge.
- L. Susskind and A. Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, New York, 2023, ISBN 978-1-5416-0177-2, Lecture 10 (gravitational waves). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, General Relativity (Fall 2012), lecture 10, "Gravity waves". [lecture page](https://theoreticalminimum.com/courses/general-relativity/2012/fall/lecture-10)
- arXiv:gr-qc/0501041v3 (2005), read; published as É. É. Flanagan and S. A. Hughes, *The basics of gravitational wave theory*, New Journal of Physics 7 (2005), 204. The step locators follow the arXiv version.
