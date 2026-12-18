# Kipnis–Varadhan theory and stationary random media

Dirichlet-form Hilbert spaces, resolvent martingale approximations, the Kipnis–Varadhan invariance principle for reversible Markov processes, and annealed and quenched homogenization in random environments.

- [Dirichlet-form Hilbert spaces $\mathcal{H}_1$ and $\mathcal{H}_{-1}$ of a reversible Markov process](reversible-markov-process-h1-and-h-minus-1-spaces.md)
- [Kipnis–Varadhan resolvent approximation and martingale decomposition](resolvent-approximation-and-martingale-decomposition.md)
- [Kipnis–Varadhan central limit theorem for reversible Markov processes](kipnis-varadhan-central-limit-theorem.md)
- [Stationary ergodic random medium and environment-viewed-from-the-particle process](stationary-ergodic-random-medium-and-environment-process.md)
- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)
- [Annealed invariance principle for diffusions in stationary random media](annealed-homogenization-in-stationary-random-media.md)

## Correctors and the quenched limit

In the uniformly elliptic setting above, let $a(\tau_x\omega)$ be symmetric and $C^2$ in $x$ with uniformly bounded first and second derivatives. Use the generator $\nabla\cdot(a\nabla)$ and start the diffusion $X$ at zero. The sign convention for the gradient corrector $\Phi_{e_i}$ is $\nabla\chi_i=\Phi_{e_i}(\tau_x\omega)$, $\chi_i(\omega,0)=0$. With this convention the harmonic coordinates are $x+\chi(\omega,x)$, and the increment rule is

$$
\chi(\omega,x+z)-\chi(\omega,x)=\chi(\tau_x\omega,z).
$$

The diffusion arguments use one continuous harmonic representative anchored at zero. With only the moment bounds the estimate on balls concerns the essential supremum. The radial primitive pages use the opposite sign, $c_i(x,\omega)=-\chi_i(\omega,x)$, so their harmonic coordinates are $x-c(x,\omega)$. The zero-average normalization fixes the additive constant instead by integration on the unit ball.

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Potential projection in the conductivity inner product](potential-projection-for-conductivities.md)
- [Spatial curl of a stationary potential field](spatial-curl-of-potential-fields.md)
- [The corrector as a radial primitive](radial-primitive-of-the-corrector.md)
- [The covariance matrix from the potential projections](effective-covariance-from-potential-projections.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [Weak harmonicity of corrected coordinates](weak-harmonic-coordinates.md)
- [Weak spatial limit of a rescaled stationary field](weak-ergodic-limit-of-spatial-rescalings.md)
- [The corrector with zero unit-ball average](unit-ball-normalized-corrector.md)
- [Mean-square sublinearity of the normalized corrector](mean-square-sublinearity-of-the-corrector.md)

### Uniform sublinearity and the path limit

In the smooth uniformly elliptic setting, on a shift-invariant event of probability one, for every $R>0$,

$$
\lim_{\varepsilon\downarrow0}\varepsilon\sup_{|x|\le R/\varepsilon}|\chi(\omega,x)|=0.
$$

For every $T>0$ the laws of $(\varepsilon X_{t/\varepsilon^2})_{0\le t\le T}$ in that fixed environment converge weakly in $C([0,T],\mathbb R^d)$ to the law of $\sqrt{2D_{\mathrm{eff}}}\,B$, with $B$ standard Brownian motion and $D_{\mathrm{eff}}$ the variational diffusivity. The covariance matrix per unit time in the projection convention is $D=2D_{\mathrm{eff}}$.

- [Averaged decay of the rescaled correctors](averaged-decay-of-rescaled-correctors.md)
- [Moser estimate for the inhomogeneous conductivity equation](moser-estimate-for-the-corrector-equation.md)
- [Uniform sublinearity on expanding balls](uniform-sublinearity-of-radial-correctors.md)
- [Translation of the conductivity heat kernels](translation-of-conductivity-kernels.md)
- [Conservativeness of the conductivity diffusion](conservativeness-of-the-conductivity-diffusion.md)
- [Ergodicity of the medium along the conductivity diffusion](ergodicity-for-the-conductivity-diffusion.md)
- [Harmonic coordinate martingale and its bracket](harmonic-coordinate-martingale.md)
- [Quenched limit of the rescaled coordinate brackets](quenched-limit-of-the-coordinate-brackets.md)
- [Functional limit theorem for vector local martingales](multivariate-martingale-functional-limit.md)
- [Quenched functional limit for harmonic coordinates](quenched-functional-limit-for-harmonic-coordinates.md)
- [Exit control by the stopped harmonic coordinates](exit-control-by-harmonic-coordinates.md)
- [Uniform negligibility of the corrector along the diffusion](negligibility-of-the-diffusion-corrector.md)
- [Quenched second moments of stationary conductivity diffusions](quenched-second-moments-of-conductivity-diffusions.md)
- [Quenched Brownian limit of stationary conductivity diffusions](quenched-brownian-limit-of-conductivity-diffusions.md)

### Sources for the corrector conventions and path limit

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §3.1, Lemma 3.2, §§4.1–4.3 and §5, pp. 1550–1561.
- B. Fehrman, [*Stochastic homogenization*](https://www.math.lsu.edu/~fehrman/Stochastic_homogenization_2020.pdf), Oxford lecture notes, Spring 2020, §§3.3–3.4, Propositions 3.4–3.7, pp. 28–32.

### Further reading

- H. Osada, [*Homogenization of diffusion processes with random stationary coefficients*](https://doi.org/10.1007/BFb0072946), Lecture Notes in Math. 1021, Springer (1983), 507–517, Theorem 1 and §3 (not read; unverified).
- T. Komorowski, C. Landim and S. Olla, [*Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*](https://doi.org/10.1007/978-3-642-29880-6), Springer (2012), Chapter 9, §9.7 (not read; unverified).
