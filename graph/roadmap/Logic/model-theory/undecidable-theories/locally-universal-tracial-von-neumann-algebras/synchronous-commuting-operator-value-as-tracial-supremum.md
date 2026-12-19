# Synchronous commuting-operator game value as a supremum over tracial von Neumann algebras

**Lemma (Arulseelan and Manzoor).** Let $\mathfrak{G} = (Q, A, \mu, D)$ be a synchronous nonlocal game with finite nonempty question and answer sets $|Q| = n \ge 1$ and $|A| = m \ge 1$. For a tracial von Neumann algebra $(\mathcal{N}, \tau)$ and a tuple $\bar e = (e_x^a)_{x \in Q,\, a \in A} \in (\mathcal{N}_1)^{nm}$, set

$$\psi_{\mathfrak{G}}(\bar e) := \sum_{x, y \in Q} \mu(x, y) \sum_{a, b \in A} D(a, b \mid x, y)\, \operatorname{Re}\,\tau(e_x^a e_y^b),$$

which is a real-valued quantifier-free $\mathcal{L}_{\mathrm{Tr}}$-formula on $(\mathcal{N}_1)^{nm}$ built from the real-part trace relation $\operatorname{tr}^r$ (whereas $\tau(e_x^a e_y^b)$ can be complex for arbitrary elements of $\mathcal{N}_1$; Farah, Hart, and Sherman II, Section 2.3.2, p. 4). Let $X_{n,m}^{\mathcal{N}}$ be the set of $n$-tuples of $m$-outcome projection-valued measures in $\mathcal{N}$ (defined on [Uniform computable definability of projection-valued measure tuples in tracial von Neumann algebras](pvm-tuples-are-definable-in-tracial-von-neumann-algebras.md)); for every $\bar e \in X_{n,m}^{\mathcal{N}}$ and all $x, y \in Q$, $a, b \in A$, $\tau(e_x^a e_y^b) = \tau((e_y^b e_x^a)^*(e_y^b e_x^a)) \in [0, 1] \subseteq \mathbb{R}$, so $\operatorname{Re}\,\tau(e_x^a e_y^b) = \tau(e_x^a e_y^b)$ agrees with the trace payoff of Arulseelan and Manzoor (Section 3.2, p. 5) and Goldbring and Hart (Section 3, p. 7). Then:

1. The synchronous commuting-operator value of $\mathfrak{G}$ satisfies

$$\omega_{\mathrm{co}}^s(\mathfrak{G}) = \sup_{(\mathcal{N}, \tau)}\, \sup_{\bar e \in X_{n,m}^{\mathcal{N}}} \psi_{\mathfrak{G}}(\bar e),$$

where the outer supremum ranges over all tracial von Neumann algebras $(\mathcal{N}, \tau)$ (Arulseelan and Manzoor, Lemma 3.4, pp. 5-6; for the sentence version, Arulseelan and Manzoor, Section 1, p. 2, also state the supremum over separable tracial von Neumann algebras).

2. When $n, m \ge 2$ and $\mu$ takes computable (in particular rational) values, because $X_{n,m}^{\mathcal{N}}$ is uniformly definable across all tracial von Neumann algebras with a computable modulus and $\psi_{\mathfrak{G}}$ is real-valued, quantifier-free, and Lipschitz on $(\mathcal{N}_1)^{nm}$ with a computable constant (1-Lipschitz with respect to an appropriately scaled product metric), the inner supremum $\varphi_{\mathfrak{G}}^{\mathcal{N}} := \sup_{\bar e \in X_{n,m}^{\mathcal{N}}} \psi_{\mathfrak{G}}(\bar e)$ is the value in $\mathcal{N}$ of a universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\varphi_{\mathfrak{G}}$. Moreover, given $\mathfrak{G}$ and a rational $\eta > 0$, one can effectively find (uniformly in the description of $\mathfrak{G}$ and $\eta$) a restricted universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\tilde\sigma$ such that $|\varphi_{\mathfrak{G}}^{\mathcal{N}} - \tilde\sigma^{\mathcal{N}}| < \eta$ uniformly for every tracial von Neumann algebra $(\mathcal{N}, \tau)$ (Arulseelan and Manzoor, Section 3.2, p. 6; Goldbring and Hart, Proposition 2.2, p. 4, and proof of Theorem 3.8, p. 8).

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Synchronous nonlocal games and synchronous commuting-operator value](synchronous-nonlocal-games-and-commuting-operator-value.md)
- [Uniform computable definability of projection-valued measure tuples in tracial von Neumann algebras](pvm-tuples-are-definable-in-tracial-von-neumann-algebras.md)

## Proof depends on

- [Synchronous correlations have tracial representations](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/tracial-representation-of-synchronous-correlations.md)
- [GNS cyclic vector of a state](../../../../Analysis/operator-algebras/representations-and-states/gns-construction/c-star-algebra-gns-cyclic-vector.md)
- [Computable approximation of distance to a definable set by restricted formulas](computable-approximation-of-definable-set-distance.md)

## Sources

- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 3.2, Lemma 3.4 and following paragraph, pp. 5-6.
- I. Farah, B. Hart, and D. Sherman, "Model theory of operator algebras II: Model theory", *Israel Journal of Mathematics* 201:477-505, 2014, doi:10.1007/s11856-014-1046-7 (not read; unverified); read as arXiv:1004.0741v5, <https://arxiv.org/abs/1004.0741v5>: Section 2.3.2, p. 4 (relation symbols $\operatorname{tr}^r$ and $\operatorname{tr}^i$ for real and imaginary parts of the trace).
- V. I. Paulsen, S. Severini, D. Stahlke, I. G. Todorov, and A. Winter, "Estimating quantum chromatic numbers", *Journal of Functional Analysis* 270(6):2188-2222, 2016, doi:10.1016/j.jfa.2016.01.010 (not read; unverified); read as arXiv:1407.6918v2, <https://arxiv.org/abs/1407.6918v2>: Section 5, Theorem 5.5 and Corollary 5.6, pp. 16-18.
- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 2, Proposition 2.2 (p. 4), and Section 3, Theorems 3.7 and 3.8 (pp. 7-8).
