# Blume–Capel model, ground-state energies, and Peierls constant

The Blume–Capel model is a three-state nearest-neighbor lattice model whose three constant zero-field ground states satisfy a uniform Peierls estimate.

Let $d\ge2$, let $\Omega_0=\{-1,0,+1\}$, and write $\Phi=\Phi^{(0)}+W$. The only nonzero terms are

$$
\Phi^{(0)}_{\{i,j\}}(\sigma)=(\sigma_i-\sigma_j)^2
\quad(i\sim j),
\qquad
W_{\{i\}}(\sigma)=-h\sigma_i-\lambda\sigma_i^2.
$$

Thus the formal Hamiltonian is

$$
H_{\lambda,h}(\sigma)
 =\sum_{\{i,j\}\in E(\mathbb Z^d)}(\sigma_i-\sigma_j)^2
  -h\sum_i\sigma_i-\lambda\sum_i\sigma_i^2.
$$

At $(\lambda,h)=(0,0)$, the periodic ground states of $\Phi^{(0)}$ are the constant configurations $\eta^+$, $\eta^0$, and $\eta^-$. Under the perturbation their energy densities are

$$
e_+=-h-\lambda,
\qquad e_0=0,
\qquad e_-=h-\lambda,
$$

or $e_\pm=\mp h-\lambda$. The unperturbed model satisfies the Peierls condition with

$$
\rho=5^{-d}.
$$

For a finite region $\Lambda$ and any fixed boundary condition $\eta$, let $Z^\eta_{\lambda,h}(\Lambda)$ be the ordinary finite-volume partition function. The thermodynamic pressure is the cube limit

$$
\psi(\lambda,h)
 =\lim_{n\to\infty}
  \frac1{\beta|B(n)|}\log Z^\eta_{\lambda,h}(B(n)).
$$

The limit exists and is independent of $\eta$. The restricted partition functions $Z^q(B(n))$ used in the contour model have the same limit by Lemma 7.20, because their extra constraint changes only a fixed-width boundary layer.

On

$$
U=\{(\lambda,h):|\lambda|\le\rho/8,\ |h|\le\rho/8\},
$$

set $\lVert W\rVert=|h|+|\lambda|\le\rho/4$ and $\rho_0=\rho/2$. For every contour $\gamma$,

$$
\lVert\gamma\rVert
 \ge\bigl(\rho-2\lVert W\rVert\bigr)|\gamma|
 \ge\rho_0|\gamma|,
\qquad
e^{-\beta\lVert\gamma\rVert}
 \le e^{-\beta\rho_0|\gamma|}.
$$

## Depends on

- [Peierls condition for finite-range lattice interactions](peierls-condition-for-finite-range-lattice-interactions.md): ground states and the Peierls constant
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): contours, their sizes, surface energies, and restricted partition functions
- [Thermodynamic pressure for lattice spin systems](thermodynamic-pressure-for-lattice-spin-systems.md): existence and boundary-condition independence of the cube pressure limit

## Proof depends on

- [Peierls condition for finite-range lattice interactions](peierls-condition-for-finite-range-lattice-interactions.md): the thickened-boundary energy estimate
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): the surface-energy definition and restricted boundary convention
- [Thermodynamic pressure for lattice spin systems](thermodynamic-pressure-for-lattice-spin-systems.md): the ordinary cube thermodynamic limit

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 6, Theorem 6.79, [public Chapter 6 PDF](https://www.unige.ch/~velenik/smbook/Infinite-Volume_Measures.pdf), and Chapter 7, equation (7.7), Example 7.6, equation (7.19), equation (7.20), Example 7.12, Lemma 7.20, and equations (7.39)–(7.40), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
