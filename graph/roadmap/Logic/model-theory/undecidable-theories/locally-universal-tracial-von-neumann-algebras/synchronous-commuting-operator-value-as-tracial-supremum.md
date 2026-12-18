# Synchronous commuting-operator game value as a supremum over tracial von Neumann algebras

**Lemma (Arulseelan and Manzoor).** Let $\mathfrak{G} = (Q, A, \mu, D)$ be a synchronous nonlocal game with finite nonempty question and answer sets $|Q| = n \ge 1$ and $|A| = m \ge 1$. For a tracial von Neumann algebra $(\mathcal{N}, \tau)$ and a tuple $\bar e = (e_x^a)_{x \in Q,\, a \in A} \in (\mathcal{N}_1)^{nm}$, set

$$\psi_{\mathfrak{G}}(\bar e) := \sum_{x, y \in Q} \mu(x, y) \sum_{a, b \in A} D(a, b \mid x, y)\, \tau(e_x^a e_y^b),$$

where $X_{n,m}^{\mathcal{N}}$ is the set of $n$-tuples of $m$-outcome projection-valued measures in $\mathcal{N}$. Then:

1. The synchronous commuting-operator value of $\mathfrak{G}$ satisfies

$$\omega_{\mathrm{co}}^s(\mathfrak{G}) = \sup_{(\mathcal{N}, \tau)}\, \sup_{\bar e \in X_{n,m}^{\mathcal{N}}} \psi_{\mathfrak{G}}(\bar e),$$

where the outer supremum ranges over all tracial von Neumann algebras $(\mathcal{N}, \tau)$ (Arulseelan and Manzoor, Lemma 3.4, pp. 5-6; for the sentence version, Arulseelan and Manzoor, Section 1, p. 2, also state the supremum over separable tracial von Neumann algebras).

2. When $n, m \ge 2$ and $\mu$ takes computable (in particular rational) values, because $X_{n,m}^{\mathcal{N}}$ is uniformly definable across all tracial von Neumann algebras with a computable modulus and $\psi_{\mathfrak{G}}$ is quantifier-free and Lipschitz on $(\mathcal{N}_1)^{nm}$ with a computable constant (1-Lipschitz with respect to an appropriately scaled product metric), the inner supremum $\varphi_{\mathfrak{G}}^{\mathcal{N}} := \sup_{\bar e \in X_{n,m}^{\mathcal{N}}} \psi_{\mathfrak{G}}(\bar e)$ is the value in $\mathcal{N}$ of a universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\varphi_{\mathfrak{G}}$. Moreover, given $\mathfrak{G}$ and a rational $\eta > 0$, one can effectively find a restricted universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\tilde\sigma$ such that $|\varphi_{\mathfrak{G}}^{\mathcal{N}} - \tilde\sigma^{\mathcal{N}}| < \eta$ uniformly for every tracial von Neumann algebra $(\mathcal{N}, \tau)$ (Arulseelan and Manzoor, Section 3.2, p. 6; Goldbring and Hart, Proposition 2.2 and proof of Theorem 3.8).

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Synchronous nonlocal games and synchronous commuting-operator value](synchronous-nonlocal-games-and-commuting-operator-value.md)

## Proof depends on

- [Synchronous correlations have tracial representations](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/tracial-representation-of-synchronous-correlations.md)
- [GNS cyclic vector of a state](../../../../Analysis/operator-algebras/gns-construction/c-star-algebra-gns-cyclic-vector.md)
- [Uniform computable definability of projection-valued measure tuples in tracial von Neumann algebras](pvm-tuples-are-definable-in-tracial-von-neumann-algebras.md)
- [Computable approximation of distance to a definable set by restricted formulas](computable-approximation-of-definable-set-distance.md)

## Sources

- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 3.2, Lemma 3.4 and following paragraph, pp. 5-6.
- V. I. Paulsen, S. Severini, D. Stahlke, I. G. Todorov, and A. Winter, "Estimating quantum chromatic numbers", *Journal of Functional Analysis* 270(6):2188-2222, 2016, doi:10.1016/j.jfa.2016.01.010 (not read; unverified); read as arXiv:1407.6918v2, <https://arxiv.org/abs/1407.6918v2>: Section 5, Theorem 5.5 and Corollary 5.6, pp. 16-18.
- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 2, Proposition 2.2 (p. 4), and Section 3, Theorem 3.8 (p. 8).
