# Cogdell–Piatetski-Shapiro converse theorem for GLₙ

An irreducible admissible representation $\pi = \bigotimes'_v \pi_v$ of $\mathrm{GL}_n(\mathbb{A}_K)$ whose twisted Rankin–Selberg $L$-functions $L(s, \pi \times \tau)$ are nice for all cuspidal $\tau$ on $\mathrm{GL}_m(\mathbb{A}_K)$ ($1 \le m \le n - 1$) is cuspidal automorphic.

Let $K$ be a number field and let $n \ge 2$ be an integer. Let $\pi = \bigotimes'_v \pi_v$ be an irreducible admissible representation of $\mathrm{GL}_n(\mathbb{A}_K)$ such that its central character $\omega_\pi$ is an idele class character (trivial on $K^\times$), and $L(s, \pi) = \prod_v L(s, \pi_v)$ converges absolutely in some right half-plane. For an integer $m \ge 1$ and an irreducible cuspidal automorphic representation $\tau$ of $\mathrm{GL}_m(\mathbb{A}_K)$, say that the completed Rankin–Selberg $L$-function $L(s, \pi \times \tau)$ is **nice** if it extends to an entire function on $\mathbb{C}$, is bounded in vertical strips of finite width, and satisfies the functional equation relating $L(s, \pi \times \tau)$ and $L(1 - s, \tilde{\pi} \times \tilde{\tau})$.

**Theorem (Cogdell–Piatetski-Shapiro converse theorem for $\mathrm{GL}_n$).**

1. **Full-twist form ($1 \le m \le n - 1$; Cogdell–Piatetski-Shapiro 1994, Theorem 1).** If $L(s, \pi \times \tau)$ is nice for every cuspidal automorphic representation $\tau$ of $\mathrm{GL}_m(\mathbb{A}_K)$ with $1 \le m \le n - 1$, then $\pi$ is a cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$.

## Expansion

Break into: (1) construction of the mirabolic Fourier–Whittaker candidate $\varphi_W(g)$ invariant under the mirabolic subgroup $P_n(K)$ and the dual candidate $\tilde{\varphi}_W$; (2) identification of the global Rankin–Selberg integral against cusp forms $\tau$ on $\mathrm{GL}_m$ ($1 \le m \le n - 2$) via spectral decomposition on $\mathrm{GL}_{n-1}$; (3) proof of the identity $\varphi_W(g) = \tilde{\varphi}_W(g)$ on the double-coset support via Mellin inversion and the $(n-2)$ functional equations; (4) left $\mathrm{GL}_n(K)$-invariance from the invariance under $P_n(K)$ and under its transpose, the opposite mirabolic subgroup, which together [generate $\mathrm{GL}_n(K)$](../../../GroupTheory/linear-groups/general-linear-groups/mirabolic-subgroup-and-long-weyl-element-generate-gl-n.md); and (5) passing from $S \ne \varnothing$ (congruence-level invariance) to an automorphic representation $\Pi$ agreeing outside $S$.

## Depends on

- [Jacquet–Langlands converse theorem for GL₂](jacquet-langlands-converse-theorem-gl2.md), for the $n = 2$ base case of the converse theorem
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for Rankin–Selberg $L$-functions $L(s, \pi \times \tau)$
- [Nice L-data](../../../NumberTheory/zeta-l-functions/axiomatic-l-functions/is-nice.md), for the axiomatic niceness conditions (entire, bounded in vertical strips, functional equation)
- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](../automorphic-representations-of-gl-n/whittaker-fourier-expansion.md), for global Whittaker Fourier expansions on $\mathrm{GL}_n(\mathbb{A}_K)$

## Proof depends on

- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](../automorphic-representations-of-gl-n/whittaker-fourier-expansion.md), for building the mirabolic Fourier expansion $\varphi_W$ from local Whittaker models
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for relating Rankin–Selberg integrals to $L(s, \pi \times \tau)$
- [Jacquet–Langlands converse theorem for GL₂](jacquet-langlands-converse-theorem-gl2.md), for the inductive Mellin-inversion strategy
- [The mirabolic subgroup and the long Weyl element generate GLₙ(F)](../../../GroupTheory/linear-groups/general-linear-groups/mirabolic-subgroup-and-long-weyl-element-generate-gl-n.md), for passing from the invariance under $P_n(K)$ and its transpose to the invariance under $\mathrm{GL}_n(K)$

## Sources

- J. W. Cogdell and I. I. Piatetski-Shapiro, "Converse theorems for GLₙ", Publ. Math. IHÉS 79 (1994), 157–214 ([Numdam](https://www.numdam.org/item/PMIHES_1994__79__157_0/)).
- J. W. Cogdell and I. I. Piatetski-Shapiro, "Converse theorems for GLₙ, II", J. Reine Angew. Math. 507 (1999), 165–188, Theorem 1 and Theorem 2 ([DOI](https://doi.org/10.1515/crll.1999.507.165)).
- J. W. Cogdell, "Lectures on L-functions, converse theorems, and functoriality for GLₙ", Fields Institute Monographs 20, AMS, 2004, Lecture 10 (Converse theorems for $\mathrm{GL}_n$) ([AMS](https://bookstore.ams.org/fim-20)).
