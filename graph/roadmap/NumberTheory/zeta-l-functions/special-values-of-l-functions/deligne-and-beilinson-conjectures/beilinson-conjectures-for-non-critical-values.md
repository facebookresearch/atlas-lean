# Beilinson's conjectures for non-critical L-values

For a smooth projective variety $X/\mathbb{Q}$ and an integer $n < (i+1)/2$, Beilinson's conjectures assert that the Beilinson regulator induces an isomorphism onto real Deligne–Beilinson cohomology and determines the leading Taylor coefficient $L^*(h^i(X), n)$ modulo $\mathbb{Q}^\times$.

**Conjecture (Beilinson, 1984, for $n < (i+1)/2$).** Let $X$ be a smooth projective variety over $\mathbb{Q}$, let $i \ge 0$ and $n \in \mathbb{Z}$ satisfy $n < \frac{i+1}{2}$, and set $m = i + 1 - n > \frac{i+1}{2}$. Assume $L(h^i(X), s)$ admits meromorphic continuation to $s = n$. Let $N^p(X) := \operatorname{im}(\operatorname{CH}^p(X)_{\mathbb{Q}} \to H^{2p}_B(X(\mathbb{C}), \mathbb{Q}(p))^+)$ with cycle class map $c_p \colon N^p(X) \to H^{2p+1}_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(p+1))$ when $i = 2p$ and $n = p$ (the near-central case), and set $N = 0$ when $n < i/2$. Then:

1. (**Order of vanishing and regulator isomorphism**) The integral motivic cohomology $H^{i+1}_{\mathcal{M}}(X, \mathbb{Q}(m))_{\mathbb{Z}}$ is finite-dimensional over $\mathbb{Q}$, the combined regulator map

$$
(r_{\mathcal{D}} \oplus c) \otimes \mathbb{R} \colon \Bigl(H^{i+1}_{\mathcal{M}}(X, \mathbb{Q}(m))_{\mathbb{Z}} \oplus N\Bigr) \otimes_{\mathbb{Q}} \mathbb{R} \xrightarrow{\;\sim\;} H^{i+1}_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(m))
$$

is an isomorphism of real vector spaces (with $N = N^p(X)$ if $i = 2p, n = p$ and $N = 0$ if $n < i/2$), and the order of vanishing at $s = n$ satisfies

$$
\operatorname{ord}_{s = n} L\bigl(h^i(X), s\bigr) = \dim_{\mathbb{R}} H^{i+1}_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(m)) - \dim_{\mathbb{Q}} N = \dim_{\mathbb{Q}} H^{i+1}_{\mathcal{M}}(X, \mathbb{Q}(m))_{\mathbb{Z}}.
$$

2. (**Leading-term formula modulo $\mathbb{Q}^\times$**) Endow $\det_{\mathbb{R}} H^{i+1}_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(m))$ with its canonical $\mathbb{Q}$-structure $\mathcal{R}(h^i(X), n) = \det_{\mathbb{Q}} H^i_B(X, \mathbb{Q}(m-1))^+ \otimes \det_{\mathbb{Q}}(F^m H^i_{\mathrm{dR}}(X))^{-1}$ arising from the exact sequence defining Deligne–Beilinson cohomology. Then the leading Taylor coefficient $L^*(h^i(X), n) = \lim_{s \to n} (s - n)^{-\operatorname{ord}_{s=n}} L(h^i(X), s)$ satisfies

$$
L^*\bigl(h^i(X), n\bigr) \cdot \mathcal{R}\bigl(h^i(X), n\bigr) = \det\Bigl((r_{\mathcal{D}} \oplus c)\bigl(H^{i+1}_{\mathcal{M}}(X, \mathbb{Q}(m))_{\mathbb{Z}} \oplus N\bigr)\Bigr)
$$

as $\mathbb{Q}$-subspaces of $\det_{\mathbb{R}} H^{i+1}_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(m))$.

## Expansion

This is an open frontier conjecture. Proved cases and required structural sub-nodes include:

- $X = \operatorname{Spec} K$ (Dirichlet's class-number formula at $n = 0$ and Borel's theorem for $n \le -1$);
- weak Beilinson conjecture for modular curves $X_1(N)$ and $X_0(N)$ at $s = 0$ via Siegel units (Beilinson 1984);
- Rankin–Selberg products of modular curves (Beilinson 1984, Kings 1998) and Hilbert modular surfaces;
- compatibility with Deligne's conjecture at critical points and with functional equations (Scholl, Schneider 1988).

## Depends on

- [Real Deligne–Beilinson cohomology and the Beilinson regulator](beilinson-deligne-cohomology-and-regulator.md)
- [Deligne's period conjecture for critical L-values](deligne-period-conjecture.md)
- [Borel's theorem on special values of Dedekind zeta functions](../dirichlet-and-borel-regulators/borel-theorem-on-dedekind-zeta-values.md)

## Proof depends on

- [Real Deligne–Beilinson cohomology and the Beilinson regulator](beilinson-deligne-cohomology-and-regulator.md)
- [Borel's theorem on special values of Dedekind zeta functions](../dirichlet-and-borel-regulators/borel-theorem-on-dedekind-zeta-values.md)

## Sources

- Alexander A. Beilinson, *Higher regulators and values of $L$-functions*, Journal of Soviet Mathematics 30 (1985), 2036–2070, §3, Conjectures 3.4.2 and 3.4.3, <https://doi.org/10.1007/BF02105861>.
- Peter Schneider, *Introduction to the Beilinson conjectures*, in M. Rapoport, N. Schappacher, and P. Schneider (eds.), *Beilinson's Conjectures on Special Values of $L$-Functions*, Perspectives in Mathematics 4, Academic Press, 1988, 1–35, <https://www.sciencedirect.com/book/9780125811200/beilinsons-conjectures-on-special-values-of-l-functions>.
