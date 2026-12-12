# Mukhanov–Sasaki equation and superhorizon conservation of comoving curvature

For a single scalar field driving a spatially flat FLRW background, the scalar perturbations reduce to one gauge-invariant degree of freedom governed by the Mukhanov–Sasaki equation, and the comoving curvature perturbation is conserved on scales much larger than the Hubble radius.

Setting: units $c = \hbar = 8\pi G = 1$, action $S = \int\sqrt{-g}\big[\tfrac12 R - \tfrac12 g^{ab}\partial_a\phi\partial_b\phi - V(\phi)\big]d^4x$, flat FLRW background in conformal time with $\mathcal{H} = a'/a > 0$ and $\bar\phi(\eta)$ with $\bar\phi' \ne 0$ on an interval $I$. Scalar perturbations use the notation of the Bardeen page, plus $\delta\phi$. The comoving curvature perturbation is $\mathcal{R} = \psi + \mathcal{H}\delta\phi/\bar\phi'$, which is gauge invariant; let $z = a\bar\phi'/\mathcal{H}$ and $v = z\mathcal{R}$. Fourier modes are labelled by $k = |\boldsymbol k|$.

**Theorem (Mukhanov 1985; Sasaki 1986; Mukhanov–Feldman–Brandenberger 1992).** (i) After solving the constraints, the second-order action for scalar perturbations is

$$
S^{(2)} = \frac12\int d\eta\, d^3x\Big[v'^2 - \delta^{ij}\partial_i v\,\partial_j v + \frac{z''}{z}v^2\Big] = \int d\eta\, d^3x\,\frac{z^2}{2}\Big[\mathcal{R}'^2 - \delta^{ij}\partial_i\mathcal{R}\,\partial_j\mathcal{R}\Big]
$$

up to boundary terms, so each mode obeys $v_k'' + (k^2 - z''/z)v_k = 0$, equivalently $(z^2\mathcal{R}_k')' + k^2 z^2\mathcal{R}_k = 0$. (ii) The Einstein constraint equations give $z^2\mathcal{R}_k' = -\tfrac{2a^2}{\mathcal{H}}k^2\Psi_k$, i.e. $\mathcal{R}_k' = -\tfrac{2\mathcal{H}}{\bar\phi'^2}k^2\Psi_k$, with $\Psi$ the Bardeen potential. (iii) Consequently, for $\eta_1 < \eta_2$ in $I$,

$$
|\mathcal{R}_k(\eta_2) - \mathcal{R}_k(\eta_1)| \le 2k^2\int_{\eta_1}^{\eta_2}\frac{\mathcal{H}}{\bar\phi'^2}|\Psi_k|\, d\eta,
$$

so $\mathcal{R}_k$ is constant up to $O(k^2)$ while the mode is far outside the Hubble radius; at $k = 0$ the general solution is $\mathcal{R} = C_1 + C_2\int^\eta d\tilde\eta/z^2$, whose second mode decays whenever $\int^\eta d\tilde\eta/z^2$ converges, as in slow-roll inflation.

## Depends on

- [Slow-roll scalar field cosmology](../expanding-universe/slow-roll-scalar-field-cosmology.md)
- [Freezing of superhorizon modes in de Sitter](../expanding-universe/freezing-of-superhorizon-modes-in-de-sitter.md)
- [Bardeen gauge-invariant scalar–vector–tensor perturbation theorem](bardeen-gauge-invariant-svt-decomposition.md)

## Proof depends on

- [Bardeen gauge-invariant scalar–vector–tensor perturbation theorem](bardeen-gauge-invariant-svt-decomposition.md)
- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Contracted Bianchi identity and conservation](../general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

1. Write the background equations, including $\mathcal{H}^2 - \mathcal{H}' = \tfrac12\bar\phi'^2$.
2. Verify gauge invariance of $\mathcal{R}$ from the transformation rules $\psi \mapsto \psi + \mathcal{H}T$, $\delta\phi \mapsto \delta\phi - \bar\phi'T$.
3. Expand the action to second order in ADM form, solve the lapse and shift constraints, and reduce to the action in $\mathcal{R}$ in comoving gauge $\delta\phi = 0$.
4. Derive the mode equation and the relation $\mathcal{R} = \Psi + \mathcal{H}(\Psi' + \mathcal{H}\Psi)/(\mathcal{H}^2 - \mathcal{H}')$ from the $0i$ and $00$ linearized equations, and from it the identity in (ii).
5. Integrate (ii) to obtain (iii) and solve the $k = 0$ equation explicitly.
6. Quantize $v$ in the Bunch–Davies state to obtain the slow-roll power spectrum of $\mathcal{R}$ at horizon exit.

## Sources

- V. F. Mukhanov, "Gravitational instability of the universe filled with a scalar field", JETP Letters 41 (1985), 493. Gauge-invariant scalar-field perturbation equation.
- M. Sasaki, "Large scale quantum fluctuations in the inflationary universe", Progress of Theoretical Physics 76 (1986), 1036. Mode equation and quantization.
- V. F. Mukhanov, H. A. Feldman and R. H. Brandenberger, "Theory of cosmological perturbations", Physics Reports 215 (1992), 203–333. DOI: 10.1016/0370-1573(92)90044-Z. Second-order action and conservation law.
- V. Mukhanov, Physical Foundations of Cosmology, Cambridge University Press, 2005. ISBN 978-0-521-56398-7. Chapter 8.
