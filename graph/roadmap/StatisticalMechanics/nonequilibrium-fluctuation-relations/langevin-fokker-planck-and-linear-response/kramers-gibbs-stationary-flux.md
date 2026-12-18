# The phase-space Gibbs flux is divergence-free

Let $d$ be a positive integer, let $M$ and $\Gamma$ be constant symmetric positive-definite real $d\times d$ matrices, and let $V\in C^2(\mathbb R^d)$ satisfy $\int_{\mathbb R^d}e^{-V(q)}\,dq<\infty$. For $(q,p)\in\mathbb R^d\times\mathbb R^d$, set

$$
a(q,p)=\bigl(M^{-1}p,-\nabla V(q)-\Gamma M^{-1}p\bigr),\qquad D=\operatorname{diag}(0_{d\times d},\Gamma),\qquad \rho(q,p)=Z^{-1}\exp\!\left(-V(q)-\tfrac12 p\cdot M^{-1}p\right),
$$

where $Z$ is the integral of the exponential over phase space with respect to Lebesgue measure, so $0<Z<\infty$. Then, with the gradient and divergence taken over all $2d$ phase-space coordinates, the stationary Kramers–Fokker–Planck identity holds pointwise:

$$
-\nabla_{q,p}\cdot\bigl(a\rho-D\nabla_{q,p}\rho\bigr)=0.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. B. Duncan, N. Nüsken, and G. A. Pavliotis, "Using Perturbed Underdamped Langevin Dynamics to Efficiently Sample from Probability Distributions", Journal of Statistical Physics 169 (2017), 1098–1131, doi:10.1007/s10955-017-1906-8; equations (4)–(5), p. 1099, and Section 2.2, equations (11)–(12) and item 3, equation (16), pp. 1102–1103.
