# Classical O(N) spin model on the periodic torus

The nearest-neighbour classical $O(N)$ ferromagnet on the periodic torus $(\mathbb{Z}/L\mathbb{Z})^d$ of even side length, its Gibbs measure at inverse temperature $\beta$, and the Fourier modes of its spin field.

Let $d \ge 1$, $N \ge 1$ and let $L \ge 2$ be even. Write $\mathbb{T}_L^d = (\mathbb{Z}/L\mathbb{Z})^d$ and let $e_1, \dots, e_d$ be the unit coordinate vectors. The single-spin space is the unit sphere $\mathbb{S}^{N-1} \subset \mathbb{R}^N$ with its normalized rotation-invariant surface measure $\lambda$; for $N = 1$ this is $\mathbb{S}^0 = \{-1, +1\}$ with the uniform measure.

The torus has $d L^d$ bonds $\{x, x + e_j\}$, one for each $x \in \mathbb{T}_L^d$ and $j \in \{1, \dots, d\}$, counted with multiplicity: for $L = 2$ the sites $x$ and $x + e_j$ are joined by two bonds, the one given by $x$ and the one given by $x + e_j$. The Hamiltonian of a configuration $S = (S_x)_{x \in \mathbb{T}_L^d} \in (\mathbb{S}^{N-1})^{\mathbb{T}_L^d}$ is

$$
H_L(S) = -\sum_{x \in \mathbb{T}_L^d} \sum_{j=1}^{d} S_x \cdot S_{x + e_j},
$$

and for $\beta > 0$ the Gibbs measure on $(\mathbb{S}^{N-1})^{\mathbb{T}_L^d}$ is

$$
\mu_{L,\beta}(dS) = \frac{1}{Z_{L,\beta}}\, e^{-\beta H_L(S)} \prod_{x \in \mathbb{T}_L^d} \lambda(dS_x),
$$

with partition function $Z_{L,\beta}$ and expectation $\langle \cdot \rangle_{L,\beta}$.

For momenta $k$ in the dual torus $\mathbb{T}_L^{*d} = (2\pi/L)\mathbb{Z}^d \cap (-\pi, \pi]^d$, the Fourier mode of the spin field and the dispersion are

$$
\hat{S}(k) = |\mathbb{T}_L^d|^{-1/2} \sum_{x \in \mathbb{T}_L^d} e^{-i k \cdot x} S_x \in \mathbb{C}^N,
\qquad
E(k) = \sum_{j=1}^{d} (1 - \cos k_j),
$$

and $\|\hat{S}(k)\|_2^2 = \sum_{i=1}^N |\hat{S}^i(k)|^2$. The dispersion vanishes on $\mathbb{T}_L^{*d}$ only at $k = 0$.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), §2.2, Example (1), p. 6 (the $O(n)$ model: spin space $\mathbb{S}^{n-1}$ with its surface measure as a priori measure), §2.4, pp. 11–12 ((2.23)–(2.26): the torus Hamiltonian with periodized couplings and the torus Gibbs measure), §3.1, pp. 15–16 ((3.1)–(3.2): the nearest-neighbour coupling normalized to $1/(2d)$), and §3.2, pp. 18–19 ((3.15)–(3.16): the reciprocal torus). The source writes its inverse temperature in its normalization of the coupling; $\beta$ and $H_L$ here are those of the model with coupling $1$ on every bond, each bond counted with the multiplicity it has in the periodized couplings.
