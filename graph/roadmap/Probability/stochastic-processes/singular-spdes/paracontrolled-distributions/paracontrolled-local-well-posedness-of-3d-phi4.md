# Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation

In dimension $d = 3$, the dynamic $\Phi^4_3$ equation requires two diverging mass counterterms $(3 c_1^\varepsilon - 9 c_2^\varepsilon)\phi_\varepsilon$ (linear and logarithmic in $\varepsilon^{-1}$) and a Catellier–Chouk paracontrolled ansatz to close a local fixed point.

On $\mathbb{T}^3$, the linear stochastic heat convolution $Z$ solving $(\partial_t - \Delta + 1) Z = \xi$ has spatial regularity $\mathcal{C}^{-1/2 - \kappa}(\mathbb{T}^3)$ ($\kappa > 0$), so $Z^2$ and $Z^3$ have regularities $-1 - 2\kappa$ and $-3/2 - 3\kappa$, and the Da Prato–Debussche remainder $v = \phi - Z$ has regularity only $+1/2 - 3\kappa$ — too rough to multiply classically by $:\!Z^2\!: \in \mathcal{C}^{-1 - 2\kappa}$. Setting $Z^{:\!3\!:}(t) := \mathcal{I}(:\!Z^3\!:)(t) \in \mathcal{C}^{1/2 - 3\kappa}$, the **Catellier–Chouk paracontrolled ansatz** decomposes

$$
\phi = Z - Z^{:\!3\!:} + u, \qquad u = -3(u - Z^{:\!3\!:}) \prec \mathcal{I}(:\!Z^2\!:) + u^\#,
$$

where for small $\kappa > 0$ and $\delta \in (2\kappa, 1/2 - 3\kappa)$, the remainder $u^\# \in \mathcal{C}^{1 + \delta}(\mathbb{T}^3)$ satisfies $(1 + \delta) + (-1 - 2\kappa) = \delta - 2\kappa > 0$ and therefore multiplies $:\!Z^2\!:$ classically.

**Theorem (Catellier–Chouk paracontrolled local well-posedness of $\Phi^4_3$).** There exist diverging deterministic constants $c_1^\varepsilon \sim c_1 \varepsilon^{-1}$ and $c_2^\varepsilon \sim c_2 \log \varepsilon^{-1}$ such that the regularized equations

$$
(\partial_t - \Delta + 1)\phi_\varepsilon = -\phi_\varepsilon^3 + (3 c_1^\varepsilon - 9 c_2^\varepsilon)\phi_\varepsilon + \xi_\varepsilon, \qquad \phi_\varepsilon(0) = \phi_0 \in \mathcal{C}^{-1/2 - \kappa}(\mathbb{T}^3),
$$

converge in probability on $[0, T]$ for every $T < T^*$ (where the maximal existence time $T^* > 0$ is lower semicontinuous in the initial data and enhanced noise) to the unique paracontrolled solution $\phi$ constructed from the enhanced 3D Gaussian data $(Z, :\!Z^2\!:, :\!Z^3\!:, \mathcal{I}(:\!Z^2\!:) \circ :\!Z^2\!:, \mathcal{I}(:\!Z^3\!:) \circ :\!Z^2\!:, \mathcal{I}(:\!Z^3\!:) \cdot Z)$, and the solution map is locally Lipschitz on $[0, T]$ for each fixed $T < T^*$.

## Depends on

- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Proof depends on

- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Expansion

Decompose Catellier–Chouk's paracontrolled 3D $\Phi^4_3$ local well-posedness into four milestones:
1. **3D Wick powers and second-order stochastic diagrams:** construct $Z, :\!Z^2\!:, :\!Z^3\!:$ via $c_1^\varepsilon \sim \varepsilon^{-1}$ and renormalize the two logarithmic resonant diagrams $\mathcal{I}(:\!Z^2\!:) \circ :\!Z^2\!:$ and $\mathcal{I}(:\!Z^3\!:) \circ :\!Z^2\!:$ via $c_2^\varepsilon \sim \log \varepsilon^{-1}$ (Catellier–Chouk 2018, Section 4).
2. **Paracontrolled ansatz and commutator expansion:** rewrite $-3(u - Z^{:\!3\!:}) :\!Z^2\!:$ using the GIP commutator lemma and the parabolic commutator lemma to eliminate every product of negative sum regularity (Section 3).
3. **Weighted-in-time contraction mapping:** close a Banach fixed point for $(u, u^\#)$ in time-weighted Besov spaces on $[0, T_1]$ for small $T_1 > 0$ depending on the enhanced noise norm (Section 3.3).
4. **Maximal extension and mollifier convergence:** extend to the lower-semicontinuous maximal existence time $T^*$ and establish local Lipschitz dependence on $[0, T]$ for $T < T^*$ and convergence of $\phi_\varepsilon$ as $\varepsilon \downarrow 0$.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, Theorem 1.2 and Sections 3–4, [Project Euclid](https://doi.org/10.1214/17-AOP1235).
