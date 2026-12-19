# Super-Brownian motion as the scaling limit of branching Brownian particle systems

Rescaled critical branching Brownian particle systems converge to super-Brownian motion, the measure-valued process characterized by a semilinear heat equation.

**Theorem (super-Brownian motion as a scaling limit).** Let $\gamma>0$ and let $\mu$ be a finite measure on $\mathbb R^d$. For $N\ge1$ consider a branching particle system in which particles move as independent Brownian motions, each particle at rate $\gamma N$ dies and is replaced by zero or two offspring with probability $\tfrac12$ each, and the initial configuration is a Poisson point process with intensity $N\mu$. Let $X^N_t=N^{-1}\sum_{\text{particles alive at }t}\delta_{\text{position}}$. Then $X^N$ converges in distribution in $D([0,\infty),\mathcal M_F(\mathbb R^d))$, with the weak topology on finite measures, to the super-Brownian motion $X$ started at $\mu$: the continuous $\mathcal M_F(\mathbb R^d)$-valued Markov process such that for every bounded nonnegative continuous $f$,

$$\mathbb E\exp(-\langle X_t,f\rangle)=\exp(-\langle\mu,u_t\rangle),\qquad\partial_tu=\tfrac12\Delta u-\tfrac\gamma2u^2,\quad u_0=f.$$

## Expansion


Define the space of finite measures with the weak topology and the class of exponential test functionals. Compute the Laplace functionals of the particle system and show they satisfy a discretized semilinear equation converging to the stated one. Prove tightness in the Skorokhod space via Aldous's criterion applied to the real processes obtained by integrating test functions. Identify the limit through the well-posed martingale problem for the super-Brownian generator.

The fourth-moment increment bound gives the continuity estimate for the candidate limit process on the one-point compactification.

## Depends on

- [Log-Laplace equation for the finite-type superprocess limit of critical binary branching](../superprocesses/superprocess-log-laplace-equation-for-a-finite-t.md)
- [Poisson point process with finite intensity](../../point-processes/poisson-point-processes/poisson-point-process.md)

## Proof depends on

- [Convergence of the branching–migration generator on exponentials](../superprocesses/branching-migration-generator-convergence.md)
- [Log-Laplace equation for the finite-type superprocess limit of critical binary branching](../superprocesses/superprocess-log-laplace-equation-for-a-finite-t.md)
- [Aldous's tightness criterion](../../central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/is-tight-measure-set-array-polygon-of-al.md)
- [Fourth-moment bound for super-Brownian test-function increments](super-brownian-fourth-moment-increment-bound.md)

## Sources

- S. Watanabe, A limit theorem of branching processes and continuous state branching processes, Journal of Mathematics of Kyoto University 8 (1968), 141-167, <https://doi.org/10.1215/kjm/1250524180>.
- A. M. Etheridge, An Introduction to Superprocesses, University Lecture Series 20, American Mathematical Society (2000), Chapter 1, <https://doi.org/10.1090/ulect/020>.
