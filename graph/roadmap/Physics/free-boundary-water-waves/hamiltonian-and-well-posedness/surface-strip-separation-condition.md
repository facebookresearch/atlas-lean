# Strip-separation condition for a free-surface fluid domain

Let $d\ge 1$, let $t$ be a time, and let $\eta(t,\cdot):\mathbb{R}^d\to\mathbb{R}$ be the free-surface elevation. Let $\Omega_2\subset\mathbb{R}^{d+1}$ be an open container independent of time. Define

$$
\Sigma_t=\{(x,y)\in\mathbb{R}^d\times\mathbb{R}:y=\eta(t,x)\},\qquad
\Omega_{1,t}=\{(x,y)\in\mathbb{R}^d\times\mathbb{R}:y<\eta(t,x)\},\qquad
\Omega_t=\Omega_{1,t}\cap\Omega_2.
$$

The domain satisfies condition $\mathbf{H_t}$ if $\Omega_2$ and $\Omega_t$ are [connected](../../../Topology/general-topology/connectedness/connected-space.md) and there exists $h>0$ such that

$$
\{(x,y)\in\mathbb{R}^d\times\mathbb{R}:\eta(t,x)-h\le y\le\eta(t,x)\}\subset\Omega_2.
$$

## Depends on

- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, [DOI:10.1215/00127094-1345653](https://doi.org/10.1215/00127094-1345653); in the version read: arXiv:0906.4406v1, Section 1, assumption $\mathbf{H_t}$.
