# Aaronson–Arkhipov theorem: hardness of classically sampling linear-optical BosonSampling distributions

Even non-universal linear-optical quantum circuits of non-interacting photons produce output probability distributions that cannot be sampled efficiently by any classical randomized algorithm unless the polynomial hierarchy collapses.

**Theorem (Aaronson and Arkhipov, 2011/2013, Theorems 1.1 and 1.3).** Consider $n$ identical non-interacting bosons passed through an $m$-mode linear-optical unitary interferometer $U \in \mathrm{U}(m)$, starting in occupation-number basis state $T = (t_1, \dots, t_m) \in \mathbb{N}^m$ with $\sum_{j=1}^m t_j = n$ (standard input $T = (1^n, 0^{m-n})$). For each output occupation vector $S = (s_1, \dots, s_m) \in \mathbb{N}^m$ with $\sum_{i=1}^m s_i = n$, let $U_{S, T}$ be the $n \times n$ matrix obtained from $U$ by repeating row $i$ exactly $s_i$ times and column $j$ exactly $t_j$ times. The `BosonSampling` output distribution $\mathcal{D}_U$ assigns probability

$$
\Pr_{\mathcal{D}_U}[S] = \frac{|\mathrm{Per}(U_{S, T})|^2}{\prod_{i=1}^m s_i! \prod_{j=1}^m t_j!}.
$$

1. (**Exact sampling hardness, Theorem 1.1**) If there exists a classical polynomial-time randomized algorithm (or oracle $O$ with explicit randomness) that samples exactly (or within a small multiplicative error on every outcome) from $\mathcal{D}_U$ for every linear-optical network $U$, then $\mathsf{P}^{\#\mathsf{P}} = \mathsf{BPP}^{\mathsf{NP}}$, and consequently $\mathsf{PH}$ collapses to $\Sigma_3^p$.
2. (**Approximate sampling reduction, Theorem 1.3**) Let $|\mathrm{GPE}|^2_{\pm}$ (Problem 1.2) be the problem of estimating $|\mathrm{Per}(X)|^2$ for $X \sim \mathcal{N}(0, 1)_{\mathbb{C}}^{n \times n}$ to within additive error $\pm \varepsilon \cdot n!$ with probability at least $1 - \delta$ over $X$ in time $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$. If there exists a classical randomized algorithm $C$ that, given $U$ and $\varepsilon > 0$, samples from a distribution $\mathcal{D}'_U$ with total variation distance $\|\mathcal{D}'_U - \mathcal{D}_U\|_{\mathrm{TV}} \le \varepsilon$ in time $\mathrm{poly}(|U|, 1/\varepsilon)$ (for sufficiently large $m = \mathrm{poly}(n, 1/\delta)$—specifically $m = \Omega((n^5 / \delta) \log^2(n / \delta))$ in Section 5), then $|\mathrm{GPE}|^2_{\pm} \in \mathsf{BPP}^{\mathsf{NP}}$. Assuming the Permanent-of-Gaussians Conjecture (that multiplicative estimation $\mathrm{GPE}_{\times}$ of $\mathrm{Per}(X)$ to within $\pm \varepsilon |\mathrm{Per}(X)|$ with probability $\ge 1 - \delta$ is $\#\mathsf{P}$-hard) and the Permanent Anti-Concentration Conjecture (linking $|\mathrm{GPE}|^2_{\pm}$ to $\mathrm{GPE}_{\times}$), no such classical approximate sampler exists unless $\mathsf{P}^{\#\mathsf{P}} = \mathsf{BPP}^{\mathsf{NP}}$ and $\mathsf{PH} = \Sigma_3^p$.

## Depends on

- [Polynomial time with a #P oracle](../../complexity-classes/time-and-space-complexity-classes/pwith-sharp-p.md)
- [The polynomial hierarchy](../../complexity-classes/time-and-space-complexity-classes/ph.md)
- [The class $\Sigma_k^p$](../../complexity-classes/time-and-space-complexity-classes/sigma-k.md)

## Proof depends on

- [Aaronson's theorem: quantum polynomial time with postselection equals PP ($\mathsf{PostBQP} = \mathsf{PP}$)](aaronson-postbqp-equals-pp.md)
- [Toda's theorem: PH is contained in $\mathsf{P}^{\#\mathsf{P}}$](../../counting-complexity/toda.md)
- [Collapse of the polynomial hierarchy to a level](../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)
- [The permanent is #P-complete (Valiant)](../../counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)
- [Stockmeyer: approximate counting of #P functions in BPP^NP](../../counting-complexity/stockmeyer-approximate-counting.md)

## Expansion

Formalize the $n$-boson Fock space over $m$ modes and the linear-optical homomorphism $\varphi : \mathrm{U}(m) \to \mathrm{U}(\binom{m+n-1}{n})$ giving transition amplitudes $\mathrm{Per}(U_{S, T}) / \sqrt{\prod s_i! \prod t_j!}$. Prove Theorem 1.1 unconditionally: (1) postselected linear optics simulates universal postselected quantum computation via the KLM gadget (`aaronson-postbqp-equals-pp.md`), or direct $\#\mathsf{P}$-hardness of multiplicatively estimating a single output probability (`permanent-sharp-p-complete.md`); (2) an exact classical sampler puts $\mathsf{P}^{\#\mathsf{P}} \subseteq \mathsf{BPP}^{\mathsf{NP}}$ via Stockmeyer approximate counting (`stockmeyer-approximate-counting.md`), collapsing $\mathsf{PH}$ by `toda.md` and `collapse-of-the-polynomial-hierarchy-to-a-level.md`. Prove Theorem 1.3 (Section 5): formalize the Haar-to-Gaussian submatrix hiding theorem ($m = \Omega((n^5 / \delta)\log^2(n / \delta))$) showing a random $n \times n$ submatrix of a Haar-random $U \in \mathrm{U}(m)$ is close in total variation distance to $\mathcal{N}(0, 1/m)_{\mathbb{C}}^{n \times n}$, and apply Stockmeyer's algorithm to solve $|\mathrm{GPE}|^2_{\pm}$ in $\mathsf{BPP}^{\mathsf{NP}}$.

## Sources

- S. Aaronson and A. Arkhipov, "The computational complexity of linear optics", *Theory of Computing* 9(4) (2013), 143–252, Theorems 1.1 and 1.3, Problem 1.2, Sections 4–5 (conference version: *STOC 2011*, 333–342).
