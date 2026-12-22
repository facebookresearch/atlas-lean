# Aaronson–Arkhipov theorem: hardness of classically sampling linear-optical BosonSampling distributions

Even non-universal linear-optical quantum circuits of non-interacting photons produce output probability distributions that cannot be sampled efficiently by any classical randomized algorithm unless the polynomial hierarchy collapses.

**Theorem (Aaronson and Arkhipov, 2011/2013, Theorems 1.1, 1.3, and 1.7).** Consider $n$ identical non-interacting bosons passed through an $m$-mode linear-optical unitary interferometer $U \in \mathrm{U}(m)$ (whose classical description has bit length $|U|$), starting in occupation-number basis state $T = (t_1, \dots, t_m) \in \mathbb{N}^m$ with $\sum_{j=1}^m t_j = n$ (standard input $T = (1^n, 0^{m-n})$). For each output occupation vector $S = (s_1, \dots, s_m) \in \mathbb{N}^m$ with $\sum_{i=1}^m s_i = n$, let $U_{S, T}$ be the $n \times n$ matrix obtained from $U$ by repeating row $i$ exactly $s_i$ times and column $j$ exactly $t_j$ times. The BosonSampling output distribution $\mathcal{D}_U$ assigns probability

$$
\Pr_{\mathcal{D}_U}[S] = \frac{|\mathrm{Per}(U_{S, T})|^2}{\prod_{i=1}^m s_i! \prod_{j=1}^m t_j!}.
$$

1. (**Exact sampling hardness, Theorem 1.1**) If there exists a classical polynomial-time randomized algorithm (or oracle $O$ with explicit randomness) that samples exactly (or within a small multiplicative error on every outcome) from $\mathcal{D}_U$ for every linear-optical network $U$, then $\mathsf{P}^{\#\mathsf{P}} = \mathsf{BPP}^{\mathsf{NP}}$, and consequently $\mathsf{PH}$ collapses to $\Sigma_3^p$.
2. (**Approximate sampling reduction, Theorems 1.3 and 1.7**) Let $|\mathrm{GPE}|^2_{\pm}$ (Problem 1.2) be the problem of estimating $|\mathrm{Per}(X)|^2$ for $X \sim \mathcal{N}(0, 1)_{\mathbb{C}}^{n \times n}$ to within additive error $\pm \varepsilon \cdot n!$ with probability at least $1 - \delta$ over $X$ in time $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$. If there exists a classical randomized algorithm $C$ that, given $U$ and $\varepsilon > 0$, samples from a distribution $\mathcal{D}'_U$ with total variation distance $\|\mathcal{D}'_U - \mathcal{D}_U\|_{\mathrm{TV}} \le \varepsilon$ in time $\mathrm{poly}(|U|, 1/\varepsilon)$ (for $m = \Omega((n^5 / \delta) \log^2(n / \delta))$), then $|\mathrm{GPE}|^2_{\pm} \in \mathsf{BPP}^{\mathsf{NP}}$. Suppose in addition that both of the following conjectures hold:
   - (*Permanent-of-Gaussians Conjecture*, Conjecture 1.5) Multiplicative estimation $\mathrm{GPE}_{\times}$ (Problem 1.4)—estimating $\mathrm{Per}(X)$ to within $\pm \varepsilon |\mathrm{Per}(X)|$ with probability at least $1 - \delta$ over $X \sim \mathcal{N}(0, 1)_{\mathbb{C}}^{n \times n}$ in time $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$—is $\#\mathsf{P}$-hard.
   - (*Permanent Anti-Concentration Conjecture*, Conjecture 1.6) There exists a polynomial $p$ such that for all $n \ge 1$ and $\delta > 0$, $\Pr_{X \sim \mathcal{N}(0, 1)_{\mathbb{C}}^{n \times n}}\![|\mathrm{Per}(X)| < \sqrt{n!} / p(n, 1/\delta)] < \delta$.

   Then by Theorem 1.7, $|\mathrm{GPE}|^2_{\pm}$ and $\mathrm{GPE}_{\times}$ are polynomial-time equivalent, so no such classical approximate sampler exists unless $\mathsf{P}^{\#\mathsf{P}} = \mathsf{BPP}^{\mathsf{NP}}$ and $\mathsf{PH} = \Sigma_3^p$.

## Depends on

- [Polynomial time with a #P oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-sharp-p.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [The polynomial hierarchy](../../../complexity-classes/time-and-space-complexity-classes/ph.md)
- [The class $\Sigma_k^p$](../../../complexity-classes/time-and-space-complexity-classes/sigma-k.md)

## Proof depends on

- [Aaronson's theorem: quantum polynomial time with postselection equals PP ($\mathsf{PostBQP} = \mathsf{PP}$)](aaronson-postbqp-equals-pp.md)
- [Toda's theorem: PH is contained in $\mathsf{P}^{\#\mathsf{P}}$](../../../counting-complexity/toda.md)
- [Collapse of the polynomial hierarchy to a level](../../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)
- [The permanent is #P-complete (Valiant)](../../../counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)
- [Stockmeyer: approximate counting of #P functions in BPP^NP](../../../counting-complexity/stockmeyer-approximate-counting.md)

## Expansion

Formalize the $n$-boson Fock space over $m$ modes and the linear-optical homomorphism $\varphi : \mathrm{U}(m) \to \mathrm{U}(\binom{m+n-1}{n})$ giving transition amplitudes $\mathrm{Per}(U_{S, T}) / \sqrt{\prod s_i! \prod t_j!}$. Prove Theorem 1.1 unconditionally: (1) postselected linear optics simulates universal postselected quantum computation via the KLM gadget ([$\mathsf{PostBQP} = \mathsf{PP}$](aaronson-postbqp-equals-pp.md)), or direct $\#\mathsf{P}$-hardness of multiplicatively estimating a single output probability ([$\#\mathsf{P}$-completeness of the permanent](../../../counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)); (2) an exact classical sampler puts $\mathsf{P}^{\#\mathsf{P}} \subseteq \mathsf{BPP}^{\mathsf{NP}}$ via [Stockmeyer approximate counting](../../../counting-complexity/stockmeyer-approximate-counting.md), collapsing $\mathsf{PH}$ by [Toda theorem](../../../counting-complexity/toda.md) and [polynomial-hierarchy collapse](../../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md). Prove Theorem 1.3 (Section 5) via the Haar-to-Gaussian submatrix hiding theorem ($m = \Omega((n^5 / \delta)\log^2(n / \delta))$) and Stockmeyer's algorithm, and prove Theorem 1.7 (Section 7) showing that Conjecture 1.6 makes $|\mathrm{GPE}|^2_{\pm}$ and $\mathrm{GPE}_{\times}$ non-adaptively polynomial-time equivalent.

## Sources

- S. Aaronson and A. Arkhipov, "The computational complexity of linear optics", *Theory of Computing* 9(4) (2013), 143–252, Theorems 1.1, 1.3, and 1.7, Problems 1.2 and 1.4, Conjectures 1.5 and 1.6, Sections 4–7 (conference version: *STOC 2011*, 333–342).
