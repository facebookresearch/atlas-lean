# Independence of the edge phases on the Nishimori line

Let $d\ge 1$ be an integer, let $\Lambda\subset\mathbb Z^d$ be finite, and fix $\beta>0$. In the disordered XY model on the Nishimori line with free boundary conditions, select one orientation $(u,v)$ for each nearest-neighbor edge in $\Lambda$. Allow a field $h=(h_v)_{v\in\Lambda}\in\mathbb R^\Lambda$: independently of the edge disorder and of one another, draw phases $\psi(v)\in[-\pi,\pi)$ with densities proportional to $e^{h_v\cos t}$, and multiply the free-boundary Gibbs weight by $\exp(\sum_{v\in\Lambda}h_v\cos(\theta(v)+\psi(v)))$ before normalizing. Sample the disorder first and the spins from this conditional Gibbs law. Then the angles $\theta(u)-\theta(v)+\omega_{u,v}$, reduced modulo $2\pi$ to $[-\pi,\pi)$, are jointly independent over the selected edges. Each has the single-edge disorder law

$$
\rho_\beta(dt)=\frac{e^{\beta\cos t}}{\int_{-\pi}^{\pi}e^{\beta\cos s}\,ds}\,dt,\qquad -\pi\le t<\pi,
$$

regardless of the field $h$.

## Depends on

- [The disordered XY model on the Nishimori line](disordered-xy-model-on-the-nishimori-line.md)

## Proof depends on

None.

## Sources

- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", Journal of Mathematical Physics 63(9) (2022), 093302, doi:10.1063/5.0087024, arXiv:2109.01617v3, §1.2.2, p. 4, and §2, Lemma 2.1 and its proof, pp. 7–9.
