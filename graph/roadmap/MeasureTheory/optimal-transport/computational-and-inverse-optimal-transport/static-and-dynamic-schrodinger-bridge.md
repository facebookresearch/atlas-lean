# Static and dynamic Schrödinger bridge problems

Given a reference path law $R \in \mathcal{P}(\Omega)$ on trajectories over $[0, 1]$ and endpoint marginals $\mu_0, \mu_1$, the dynamic Schrödinger bridge minimizes relative entropy $D_{\mathrm{KL}}(P \,\|\, R)$ over path measures with marginals $\mu_0$ and $\mu_1$, while the static bridge minimizes $D_{\mathrm{KL}}(\pi \,\|\, R_{01})$ over couplings of $(\mu_0, \mu_1)$.

Let $E$ be a Polish state space (such as $\mathbb{R}^d$), let $\Omega := C([0, 1]; E)$ be the path space with endpoint evaluations $e_0(\omega) = \omega(0)$ and $e_1(\omega) = \omega(1)$, and let $R \in \mathcal{P}(\Omega)$ be a reference path probability measure (for example, Brownian motion with diffusivity $\varepsilon > 0$ started from a probability law $R_0 \in \mathcal{P}(\mathbb{R}^d)$) with joint endpoint law $R_{01} := (e_0, e_1)_\# R \in \mathcal{P}(E \times E)$.

1. **Dynamic Schrödinger bridge problem:** Given prescribed initial and terminal probability measures $\mu_0, \mu_1 \in \mathcal{P}(E)$, minimize relative entropy over path laws matching both marginals:

$$
\mathrm{SB}_{\mathrm{dyn}}(\mu_0, \mu_1; R) := \inf \Bigl\{ D_{\mathrm{KL}}(P \,\|\, R) : P \in \mathcal{P}(\Omega),\ (e_0)_\# P = \mu_0,\ (e_1)_\# P = \mu_1 \Bigr\}.
$$

2. **Static Schrödinger bridge problem:** Minimize relative entropy over endpoint couplings against the joint reference law $R_{01}$:

$$
\mathrm{SB}_{\mathrm{stat}}(\mu_0, \mu_1; R_{01}) := \inf \Bigl\{ D_{\mathrm{KL}}(\pi \,\|\, R_{01}) : \pi \in \Pi(\mu_0, \mu_1) \Bigr\}.
$$

When $\mathrm{SB}_{\mathrm{stat}}(\mu_0, \mu_1; R_{01}) < \infty$, the unique minimizer $\pi^*$ is the information projection (Csiszár $I$-projection) of $R_{01}$ onto the closed convex set $\Pi(\mu_0, \mu_1)$.

## Depends on

- [Couplings of two measures](../monge-kantorovich-existence-theorem/couplings.md)
- [Relative entropy / Kullback–Leibler divergence](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- C. Léonard, [*A survey of the Schrödinger problem and some of its connections with optimal transport*](https://doi.org/10.3934/dcds.2014.34.1533), Discrete Contin. Dyn. Syst. 34(4) (2014), 1533–1574: Section 2.
- I. Csiszár, [*$I$-divergence geometry of probability distributions and minimization problems*](https://doi.org/10.1214/aop/1176996454), Ann. Probab. 3(1) (1975), 146–158.
