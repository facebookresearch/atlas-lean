# Underdamped Langevin dynamics preserves the augmented Gibbs distribution

Let $V\in C^2(\mathbb{R}^d)$ have globally Lipschitz gradient and satisfy $\int_{\mathbb{R}^d}e^{-V(q)}\,dq<\infty$. Let $M$ and $\Gamma$ be symmetric positive-definite matrices, and let $(Q_t,P_t)$ solve the underdamped Langevin equation

$$
dQ_t=M^{-1}P_t\,dt,
\qquad
dP_t=-\nabla V(Q_t)\,dt-\Gamma M^{-1}P_t\,dt+(2\Gamma)^{1/2}\,dW_t.
$$

Then the probability density on phase space

$$
\widetilde{\pi}(q,p)
=\widetilde{Z}^{-1}\exp\left(-V(q)-\frac12 p\mathbin{\cdot}M^{-1}p\right),
\qquad
\widetilde{Z}=\int_{\mathbb{R}^{2d}}\exp\left(-V(q)-\frac12 p\mathbin{\cdot}M^{-1}p\right)\,dq\,dp.
$$

is invariant. Its position marginal is the normalized density $Z^{-1}e^{-V(q)}$, where $Z=\int_{\mathbb{R}^d}e^{-V(q)}\,dq$.

## Depends on

- [Global strong solution for the underdamped Langevin SDE](underdamped-langevin-global-strong-solution.md)

## Proof depends on

- [Fokker–Planck operator](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op.md)

## Sources

- A. B. Duncan, N. Nüsken and G. A. Pavliotis, *Using Perturbed Underdamped Langevin Dynamics to Efficiently Sample from Probability Distributions*, Journal of Statistical Physics 169 (2017), 1098–1131, [doi:10.1007/s10955-017-1906-8](https://doi.org/10.1007/s10955-017-1906-8); read in the authors' copy of the published article at <http://wwwf.imperial.ac.uk/~pavl/ABDNNGAP042017.pdf>: equations (4)–(5), pp. 1099–1100, and Section 2.2, Theorem 1 and item 3, pp. 1102–1104.
