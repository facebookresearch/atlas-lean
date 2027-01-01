# General first law of black hole mechanics and Wald's Noether-charge entropy

In every diffeomorphism-invariant Lagrangian theory of gravity, perturbations of a stationary black hole with a bifurcate Killing horizon obey $\delta M-\Omega_H\,\delta J=\frac{\kappa}{2\pi}\delta S$ when all fields are regular and invariant on the horizon and other charges are held fixed (varying charges add work terms), where the entropy $S$ is $2\pi$ times the integral over the bifurcation surface of the Noether charge of the horizon Killing field normalized to unit surface gravity; in general relativity $S=A/4$ and this is the Bardeen–Carter–Hawking first law.

Setting: signature $(-,+,+,+)$, units $G=c=\hbar=1$. Let $\mathbf{L}=\mathcal{L}\,\boldsymbol{\epsilon}$ be a diffeomorphism-covariant Lagrangian $4$-form built from the metric, the Riemann tensor and its symmetrized covariant derivatives, and matter fields, collectively $\varphi$. Its variation defines the equations of motion $\mathbf{E}$ and the symplectic potential $\boldsymbol{\theta}$ through $\delta\mathbf{L}=\mathbf{E}\,\delta\varphi+d\boldsymbol{\theta}(\varphi,\delta\varphi)$. For a vector field $\xi$ the Noether current $\mathbf{J}_\xi=\boldsymbol{\theta}(\varphi,\mathcal{L}_\xi\varphi)-\xi\cdot\mathbf{L}$ is closed on shell, and $\mathbf{J}_\xi=d\mathbf{Q}_\xi$ for the Noether charge $2$-form $\mathbf{Q}_\xi$. The background is a stationary, axisymmetric, asymptotically flat black hole solution whose horizon is a bifurcate Killing horizon of $\xi=\partial_t+\Omega_H\partial_\phi$ with surface gravity $\kappa>0$ and compact bifurcation surface $\mathcal{B}$; all fields $\varphi$, gauge potentials included, are assumed smooth up to and on $\mathcal{B}$ and invariant, $\mathcal{L}_\xi\varphi=0$; $\epsilon_{ab}$ is the binormal of $\mathcal{B}$ normalized by $\epsilon_{ab}\epsilon^{ab}=-2$, and $\bar{\boldsymbol{\epsilon}}$ its area form. The mass and angular momentum of a perturbation are defined by the Hamiltonian variations $\delta M=\delta H_{\partial_t}$ and $\delta J=-\delta H_{\partial_\phi}$, where $\delta H_X=\int_\infty\left(\delta\mathbf{Q}_X-X\cdot\boldsymbol{\theta}\right)$. A gauge potential that is regular on $\mathcal{B}$ need not vanish at infinity; then this $\delta M$ includes the gauge work term and can differ from the variation of the ADM mass.

**Theorem (Bardeen–Carter–Hawking 1973; Wald 1993).** For every solution $\delta\varphi$ of the linearized equations of motion about the background, with the asymptotic fall-off for which $\delta H_{\partial_t}$ and $\delta H_{\partial_\phi}$ are defined,

$$
\delta M-\Omega_H\,\delta J=\frac{\kappa}{2\pi}\,\delta S,\qquad S=2\pi\int_{\mathcal{B}}\mathbf{Q}[\hat\xi]=-2\pi\oint_{\mathcal{B}}E_R^{abcd}\,\epsilon_{ab}\,\epsilon_{cd}\,\bar{\boldsymbol{\epsilon}},
$$

where $\hat\xi=\xi/\kappa$ is the horizon Killing field normalized to unit surface gravity and $E_R^{abcd}$ is the Euler–Lagrange derivative of $\mathcal{L}$ with respect to $R_{abcd}$ regarded as an independent field, equal to $\partial\mathcal{L}/\partial R_{abcd}$ when $\mathcal{L}$ contains no covariant derivatives of the curvature. For the Einstein–Hilbert Lagrangian $\mathcal{L}=\frac{1}{16\pi}R$ this gives $S=\frac{A}{4}$, with $A$ the area of $\mathcal{B}$; for Einstein–Maxwell theory, with $M$ the ADM mass, the left-hand side is $\delta M-\Omega_H\,\delta J-\Phi_H\,\delta Q$, which gives the Bardeen–Carter–Hawking first law $\delta M=\frac{\kappa}{8\pi}\delta A+\Omega_H\delta J+\Phi_H\delta Q$. The charge term cannot be dropped: varying $Q$ at fixed $r_+$ in the Reissner–Nordström family gives $\delta A=0$ but $\delta M=Q\,\delta Q/r_+$. Iyer and Wald showed that $S$ is unambiguous when evaluated on $\mathcal{B}$.

## Depends on

- [Surface gravity of a Killing horizon and the zeroth law](../relativistic-fields-and-black-hole-mechanics/killing-horizon-surface-gravity-zeroth-law.md)
- [Noether's first theorem in field theory](../lagrangian-field-theory-on-jet-bundles/noether-first-theorem-field-theory.md)
- [Asymptotically flat initial data and ADM mass](../positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Bekenstein–Hawking entropy and the first law](../../physical-cosmology/black-holes/bekenstein-hawking-entropy-and-the-first-law.md)

## Proof depends on

- [Noether's second theorem and gauge identities](../lagrangian-field-theory-on-jet-bundles/noether-second-theorem-gauge-identities.md)
- [Hawking's black hole rigidity theorem](hawking-black-hole-rigidity-theorem.md)

## Expansion

(1) Set up the covariant phase space: field space, the decomposition $\delta\mathbf{L}=\mathbf{E}\,\delta\varphi+d\boldsymbol{\theta}$ and the symplectic current $\boldsymbol{\omega}(\varphi;\delta_1\varphi,\delta_2\varphi)=\delta_1\boldsymbol{\theta}(\varphi,\delta_2\varphi)-\delta_2\boldsymbol{\theta}(\varphi,\delta_1\varphi)$; (2) prove the existence of the Noether charge, $\mathbf{J}_\xi=d\mathbf{Q}_\xi+\xi^a\mathbf{C}_a$ with constraints $\mathbf{C}_a$ vanishing on shell; (3) prove the fundamental identity $\boldsymbol{\omega}(\varphi;\delta\varphi,\mathcal{L}_\xi\varphi)=d\left(\delta\mathbf{Q}_\xi-\xi\cdot\boldsymbol{\theta}\right)$ for solutions of the linearized equations; (4) integrate over a Cauchy surface from $\mathcal{B}$ to spatial infinity, using $\mathcal{L}_\xi\varphi=0$ and $\xi|_{\mathcal{B}}=0$, for gauge potentials in a gauge regular on $\mathcal{B}$; (5) identify the boundary term at infinity with $\delta M-\Omega_H\delta J$, plus the gauge work terms such as $-\Phi_H\delta Q$ when $M$ is the ADM mass and charges vary; (6) evaluate $\int_{\mathcal{B}}\delta\mathbf{Q}_\xi=\frac{\kappa}{2\pi}\delta S$ using $\nabla_a\xi_b=\kappa\epsilon_{ab}$ on $\mathcal{B}$ and the Iyer–Wald form of $\mathbf{Q}$; (7) compute $\mathbf{Q}_\xi=-\frac{1}{16\pi}\epsilon_{abcd}\nabla^c\xi^d$ for general relativity to obtain $S=A/4$.

## Sources

- J. M. Bardeen, B. Carter and S. W. Hawking, The four laws of black hole mechanics, Communications in Mathematical Physics 31 (1973), 161–170, doi:10.1007/BF01645742.
- R. M. Wald, Black hole entropy is the Noether charge, Physical Review D 48 (1993), R3427–R3431, doi:10.1103/PhysRevD.48.R3427.
- V. Iyer and R. M. Wald, Some properties of the Noether charge and a proposal for dynamical black hole entropy, Physical Review D 50 (1994), 846–864, doi:10.1103/PhysRevD.50.846.
