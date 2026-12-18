# Analytic continuation of the mirabolic Rankin–Selberg integral I(ξ, φ; s)

Let $K$ be a number field with adele ring $\mathbb{A}_K$, let $n \ge 2$ be an integer, let $\psi$ be a nontrivial additive character of $K \backslash \mathbb{A}_K$, and let $\pi = \bigotimes'_v \pi_v$ be an irreducible admissible representation of $\mathrm{GL}_n(\mathbb{A}_K)$ whose central character $\omega_\pi$ is trivial on $K^\times$, whose $L$-function $L(s, \pi)$ converges absolutely in a right half-plane, and whose completed [Rankin–Selberg $L$-functions](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md) $L(s, \pi \times \tau_0)$ are [nice](../../../NumberTheory/zeta-l-functions/axiomatic-l-functions/is-nice.md) for every cuspidal [automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) $\tau_0$ of $\mathrm{GL}_m(\mathbb{A}_K)$ ($1 \le m \le n - 1$). Let $\Xi = \bigotimes'_v \Xi_v$ be the representation of Whittaker type attached to $\pi$, let $\xi = \bigotimes_v \xi_v \in V_\Xi$ be a decomposable vector with global Whittaker function $W_\xi(g) = \prod_v W_{\xi_v}(g_v)$, and define the mirabolic Fourier–Whittaker candidate

$$
U_\xi(g) = \sum_{\gamma' \in N_{n-1}(K) \backslash \mathrm{GL}_{n-1}(K)} W_\xi\!\left(\begin{pmatrix} \gamma' & 0 \\ 0 & 1 \end{pmatrix} g\right)
$$

Then for every irreducible proper automorphic subrepresentation $\tau$ of $\mathrm{GL}_{n-1}(\mathbb{A}_K)$ and every $\varphi \in V_\tau$, the global integral

$$
I(\xi, \varphi; s) = \int_{\mathrm{GL}_{n-1}(K)\backslash \mathrm{GL}_{n-1}(\mathbb{A}_K)} U_\xi\!\begin{pmatrix} h & 0 \\ 0 & 1 \end{pmatrix} \varphi(h)\,|\det h|^{s - 1/2}\,dh,
$$

initially defined for $\operatorname{Re}(s) \gg 0$, admits an analytic continuation to an entire function of $s \in \mathbb{C}$.

## Depends on

- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md)
- [Nice L-data](../../../NumberTheory/zeta-l-functions/axiomatic-l-functions/is-nice.md)
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)

## Proof depends on

None.

## Expansion

- Define the representation $\Xi = \bigotimes'_v \Xi_v$ of Whittaker type attached to $\pi$ (Cogdell and Piatetski-Shapiro 1994, Section 1, p. 159).
- Prove that $I(\xi, \varphi; s)$ converges absolutely for $\operatorname{Re}(s) \gg 0$ and unfolds to the global Rankin–Selberg zeta integral $\Psi(W_\xi, W_\varphi; s)$ (Cogdell and Piatetski-Shapiro 1994, Section 6, Lemma 6.4, pp. 181–182).
- Prove that for decomposable vectors $\xi$ and $\varphi$, the local ratios $\Psi(W_{\xi,v}, W_{\varphi,v}; s) / L(s, \Xi_v \times \tau_v)$ are entire and equal to $1$ at almost all places (used without proof in Cogdell and Piatetski-Shapiro 1994, Section 6, proof of Proposition 6.1, p. 183, citing Jacquet, Piatetski-Shapiro, and Shalika 1983 and Jacquet and Shalika 1990).
- Prove that every irreducible automorphic subrepresentation $\tau$ of $\mathrm{GL}_{n-1}(\mathbb{A}_K)$ embeds into a representation parabolically induced from cuspidal automorphic representations $\sigma_i$ of smaller $\mathrm{GL}_{m_i}(\mathbb{A}_K)$ (used without proof in Cogdell and Piatetski-Shapiro 1994, Section 6, proof of Proposition 6.1, p. 184, citing Langlands 1989).
- Prove that for an induced local representation of Whittaker type, the local Rankin–Selberg $L$-function satisfies $L(s, \Xi_v \times \tau_v) = E_v(s) \prod_i L(s, \Xi_v \times \sigma_{i,v})$ where $E_v(s)$ is an entire function equal to $1$ for almost all places $v$ (used without proof in Cogdell and Piatetski-Shapiro 1994, Section 6, proof of Proposition 6.1, pp. 184–185, citing Jacquet, Piatetski-Shapiro, and Shalika 1983).

## Sources

- J. W. Cogdell and I. I. Piatetski-Shapiro, "Converse theorems for $\mathrm{GL}_n$", *Publications Mathématiques de l'IHÉS* 79 (1994), 157–214, Section 6, Proposition 6.1, pp. 183–185 (<https://www.numdam.org/item/PMIHES_1994__79__157_0/>).
