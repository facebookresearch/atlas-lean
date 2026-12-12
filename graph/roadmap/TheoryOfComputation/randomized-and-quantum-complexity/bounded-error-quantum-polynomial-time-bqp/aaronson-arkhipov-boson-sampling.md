# Aaronson–Arkhipov theorem: hardness of classically sampling linear-optical BosonSampling distributions

Even non-universal linear-optical quantum circuits of non-interacting photons produce output probability distributions that cannot be sampled efficiently by any classical randomized algorithm unless the polynomial hierarchy collapses.

**Theorem (Aaronson and Arkhipov, 2011/2013).** Let $\mathcal{D}_U$ denote the BosonSampling output distribution of $n$ identical non-interacting bosons passed through an $m$-mode linear-optical unitary interferometer $U \in \mathrm{U}(m)$, where each outcome probability is proportional to $|\mathrm{Perm}(U_{S, T})|^2$.

1. (**Exact sampling hardness**) For $m = \mathrm{poly}(n)$, if there exists a classical polynomial-time randomized algorithm that samples exactly (or to within a sufficiently small multiplicative error) from $\mathcal{D}_U$ for every linear-optical network $U$, then $\mathsf{P}^{\#\mathsf{P}} = \mathsf{BPP}^{\mathsf{NP}}$, and consequently the polynomial hierarchy collapses to its third level ($\mathsf{PH} = \Sigma_3^p$).
2. (**Approximate sampling hardness**) For $m = \Omega(n^5 \log^2 n)$, assuming the Permanent-of-Gaussians Conjecture (approximating $|\mathrm{Perm}(X)|^2$ for i.i.d. complex Gaussian $X \sim \mathcal{N}(0, 1)_{\mathbb{C}}^{n \times n}$ is $\#\mathsf{P}$-hard) and the Permanent Anti-Concentration Conjecture, there is no classical randomized algorithm running in time $\mathrm{poly}(n, 1/\varepsilon)$ that samples within total variation distance $\varepsilon$ of $\mathcal{D}_U$ for every $U \in \mathrm{U}(m)$ and every $\varepsilon > 0$, unless $\mathsf{PH}$ collapses to $\Sigma_3^p$.

## Depends on

- [BQP](../../complexity-classes/time-and-space-complexity-classes/bqp.md)
- [Probabilistic polynomial time with unbounded error](../../complexity-classes/time-and-space-complexity-classes/pp.md)
- [Aaronson's theorem: quantum polynomial time with postselection equals PP (PostBQP = PP)](aaronson-postbqp-equals-pp.md)

## Proof depends on

- [Toda's theorem: PH is contained in $\mathsf{P}^{\#\mathsf{P}}$](../../counting-complexity/toda.md)
- [Aaronson's theorem: quantum polynomial time with postselection equals PP (PostBQP = PP)](aaronson-postbqp-equals-pp.md)

## Expansion

Formalize the $n$-boson Fock space over $m$ modes, the linear-optical homomorphism $\varphi : \mathrm{U}(m) \to \mathrm{U}(\binom{m+n-1}{n})$ expressing transition amplitudes as permanents of submatrices $\mathrm{Perm}(U_{S, T}) / \sqrt{\prod s_i! \prod t_j!}$, and exact/approximate sampling problems. Prove Part 1 unconditionally: (1) postselected linear optics simulates universal postselected quantum computation via the KLM (Knill–Laflamme–Milburn) gadget, so $\mathsf{PostBQP} = \mathsf{PP}$ reduces to postselected BosonSampling; (2) an exact classical sampler would imply $\mathsf{PostBQP} \subseteq \mathsf{PostBPP} \subseteq \mathsf{BPP}^{\mathsf{NP}}$, whence $\mathsf{P}^{\#\mathsf{P}} = \mathsf{P}^{\mathsf{PP}} \subseteq \mathsf{BPP}^{\mathsf{NP}}$ and $\mathsf{PH}$ collapses by Toda's theorem. For Part 2, formalize the Haar-to-Gaussian submatrix hiding lemma ($m = \Omega(n^5 \log^2 n)$) and Stockmeyer's approximate counting reduction showing that an additive-error sampler estimates $|\mathrm{Perm}(X)|^2$ for random Gaussian $X$ in $\mathsf{BPP}^{\mathsf{NP}}$.

## Sources

- S. Aaronson and A. Arkhipov, "The computational complexity of linear optics", *Theory of Computing* 9 (2013), 143–252 (conference version: *STOC 2011*, 333–342).
