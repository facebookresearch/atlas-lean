# Variational bounds on effective diffusivity for reversible and divergence-free drifts

For a periodic diffusion with constant molecular diffusivity $\kappa > 0$, a purely gradient potential strictly decreases or preserves effective diffusivity, whereas a purely divergence-free (incompressible) drift strictly enhances or preserves effective diffusivity.

Let $d \ge 1$, let $\kappa > 0$, and consider the periodic diffusion $dX^\varepsilon_t = \varepsilon^{-1} b(X^\varepsilon_t/\varepsilon)\,dt + \sqrt{2\kappa}\,dW_t$ on $\mathbb{R}^d$ with smooth $1$-periodic drift $b \in C^\infty(\mathbb{T}^d, \mathbb{R}^d)$ and generator $\mathcal{L} = \kappa \Delta + b \cdot \nabla$ on $\mathbb{T}^d$.

**Theorem (Opposite variational principles for reversible versus incompressible flows).**

1. *(Reversible gradient case.)* If $b(y) = -\nabla V(y)$ for $V \in C^\infty(\mathbb{T}^d)$, then $\mathcal{L}$ is symmetric in $L^2(\mathbb{T}^d, \mu)$ for the Gibbs measure $\mu(dy) = Z^{-1} e^{-V(y)/\kappa}\,dy$, and for every unit vector $e \in \mathbb{R}^d$,

$$
e^\top D_{\mathrm{eff}} e = \kappa \inf_{\varphi \in C^\infty(\mathbb{T}^d)} \int_{\mathbb{T}^d} |e + \nabla \varphi(y)|^2\, \mu(dy) \le \kappa.
$$

2. *(Incompressible divergence-free case.)* If $\nabla \cdot b = 0$ on $\mathbb{T}^d$ and $\int_{\mathbb{T}^d} b(y)\,dy = 0$, then Lebesgue measure $dy$ is invariant, $\mathcal{L} = \mathcal{L}_S + \mathcal{L}_A$ splits into symmetric $\mathcal{L}_S = \kappa \Delta$ and antisymmetric $\mathcal{L}_A = b \cdot \nabla$ parts in $L^2(\mathbb{T}^d, dy)$, and for every unit vector $e \in \mathbb{R}^d$ the cell solution $\chi_e$ satisfies

$$
e^\top D_{\mathrm{eff}} e = \kappa + \kappa \int_{\mathbb{T}^d} |\nabla \chi_e(y)|^2\, dy = \kappa + \sup_{\varphi \in C^\infty(\mathbb{T}^d)} \left\{ 2 \int_{\mathbb{T}^d} (e \cdot b)\, \varphi\, dy - \kappa \int_{\mathbb{T}^d} |\nabla \varphi|^2\, dy - \kappa^{-1} \|(-\Delta)^{-1/2}(b \cdot \nabla \varphi)\|_{L^2}^2 \right\} \ge \kappa,
$$

with strict enhancement $e^\top D_{\mathrm{eff}} e > \kappa$ whenever $e \cdot b$ is not identically zero.

## Depends on

- [Effective drift and homogenized diffusion tensor](effective-drift-and-homogenized-diffusion-tensor.md)
- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)

## Proof depends on

- [Effective drift and homogenized diffusion tensor](effective-drift-and-homogenized-diffusion-tensor.md)
- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- A. Fannjiang and G. Papanicolaou, *Convection Enhanced Diffusion for Periodic Flows*, SIAM J. Appl. Math. 54 (1994), 333–408, Section 2, [SIAM](https://doi.org/10.1137/S0036139992236785).
- M. Avellaneda and A. J. Majda, *An integral representation and bounds on the effective diffusivity in passive advection by laminar and turbulent flows*, Comm. Math. Phys. 138 (1991), 339–391, Section 2, [Springer](https://doi.org/10.1007/BF02099496).
- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
