# Vanishing of the dual mirabolic candidate difference on $\mathrm{SL}_{n-1}$

Let $K$ be a number field with adele ring $\mathbb{A}_K$, let $n \ge 2$ be an integer, let $\psi$ be a nontrivial additive character of $K \backslash \mathbb{A}_K$, and let $\pi = \bigotimes'_v \pi_v$ be an irreducible admissible representation of $\mathrm{GL}_n(\mathbb{A}_K)$ whose central character $\omega_\pi$ is trivial on $K^\times$ and whose $L$-function $L(s, \pi)$ converges absolutely in a right half-plane. For every cuspidal [automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) $\tau_0$ of $\mathrm{GL}_m(\mathbb{A}_K)$ with $1\le m\le n-1$, assume that the completed [Rankin–Selberg $L$-functions](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md) $L(s,\pi\times\tau_0)$ and $L(s,\tilde\pi\times\tilde\tau_0)$ themselves extend to entire functions bounded in every vertical strip of finite width and satisfy

$$L(s,\pi\times\tau_0)=\varepsilon(s,\pi\times\tau_0,\psi)\,L(1-s,\tilde\pi\times\tilde\tau_0).$$

Let $\Xi = \bigotimes'_v \Xi_v$ be the representation of Whittaker type in which each $\Xi_v$ is the standard module with unique irreducible quotient $\pi_v$, let $\xi = \bigotimes_v \xi_v \in V_\Xi$ be a decomposable vector with global Whittaker function $W_\xi(g) = \prod_v W_{\xi_v}(g_v)$, let $\alpha_n = w_n \operatorname{diag}(w_{n-1}, 1)$ where $w_k$ is the longest Weyl element of $\mathrm{GL}_k$, and define the dual mirabolic Fourier–Whittaker candidates

$$
U_\xi(g) = \sum_{\gamma' \in N_{n-1}(K) \backslash \mathrm{GL}_{n-1}(K)} W_\xi\!\left(\begin{pmatrix} \gamma' & 0 \\ 0 & 1 \end{pmatrix} g\right), \qquad V_\xi(g) = \sum_{\gamma' \in N_{n-1}(K) \backslash \mathrm{GL}_{n-1}(K)} W_\xi\!\left(\alpha_n \begin{pmatrix} \gamma' & 0 \\ 0 & 1 \end{pmatrix} g\right).
$$

Set $F_\xi = U_\xi - V_\xi$. Then

$$
F_\xi\!\begin{pmatrix} h & 0 \\ 0 & 1 \end{pmatrix} = 0
$$

for every $h \in \mathrm{SL}_{n-1}(\mathbb{A}_K)$.

## Depends on

- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md)
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)

## Proof depends on

- [Equality and vertical-strip boundedness of the dual mirabolic Rankin–Selberg integrals](global-converse-rankin-selberg-integral-equality.md)
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md)

## Expansion

- Define the representation $\Xi = \bigotimes'_v \Xi_v$ of Whittaker type attached to $\pi$ (Cogdell and Piatetski-Shapiro 1994, Section 1, p. 159).
- Prove that $U_\xi$ and $V_\xi$ restrict to rapidly decreasing automorphic functions on $\mathrm{GL}_{n-1}(\mathbb{A}_K)$ satisfying determinant-decay bounds (Cogdell and Piatetski-Shapiro 1994, Section 6, Lemma 6.2, pp. 178–180).
- Prove that if continuous functions $f_1, f_2$ on $\mathbb{R}_{>0}$ satisfy $f_1(t) = O(t^{-N})$ as $t \to \infty$ and $f_2(t) = O(t^N)$ as $t \to 0^+$ for all $N$, and their Mellin transforms $\int_0^\infty f_1(t) t^{s-1}\,dt$ ($\operatorname{Re}(s) \gg 0$) and $\int_0^\infty f_2(t) t^{s-1}\,dt$ ($\operatorname{Re}(s) \ll 0$) continue to the same entire function bounded in vertical strips, then $f_1(t) = f_2(t)$ for all $t > 0$ (used without proof in Cogdell and Piatetski-Shapiro 1994, Section 6, p. 187, citing Jacquet and Langlands 1970, Lemma 11.3.1).
- Prove that every irreducible unitary cuspidal representation of a Levi subgroup $M_1 = S(\mathrm{GL}_{n_1}(\mathbb{A}_K) \times \cdots \times \mathrm{GL}_{n_r}(\mathbb{A}_K))$ of $\mathrm{SL}_{n-1}(\mathbb{A}_K)$ occurs in the restriction of an irreducible unitary cuspidal representation of $M = \mathrm{GL}_{n_1}(\mathbb{A}_K) \times \cdots \times \mathrm{GL}_{n_r}(\mathbb{A}_K)$ (used without proof in Cogdell and Piatetski-Shapiro 1994, Section 6, proof of Proposition 6.4, p. 188, citing Labesse and Schwermer 1986).
- Prove that a smooth rapidly decreasing function on $\mathrm{SL}_{n-1}(K)\backslash \mathrm{SL}_{n-1}(\mathbb{A}_K)$ orthogonal to all [Eisenstein series](../automorphic-forms-on-reductive-groups/eisenstein-series.md) $E_\varphi(h; s)$ for $s$ in a nonempty Zariski-open subset of each parameter space, including the cuspidal data for the whole group, vanishes identically (Cogdell and Piatetski-Shapiro 1994, Section 5, Corollary to Theorem 5.3, pp. 174–175).

## Sources

- J. W. Cogdell and I. I. Piatetski-Shapiro, "Converse theorems for $\mathrm{GL}_n$", *Publications Mathématiques de l'IHÉS* 79 (1994), 157–214, Section 6, Proposition 6.4, pp. 188–189 (<https://www.numdam.org/item/PMIHES_1994__79__157_0/>).
