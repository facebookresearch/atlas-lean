# Which fixed point a renormalization group flow reaches is undecidable

For the Hamiltonians with undecidable spectral gap there is a real-space renormalization group map, computable at every step and preserving gapped and gapless behavior, under which each Hamiltonian flows to one of two fixed points; which one cannot be decided.

For $n\in\mathbb N$ let $\varphi=\varphi(n)$ be the binary fraction of the reversed digits of $n$, let $h(\varphi)$ be the local interaction, for this $n$, of the [two-dimensional Hamiltonians with undecidable spectral gap](the-spectral-gap-of-two-dimensional-hamiltonians.md), and $H(\varphi)=\sum h(\varphi)^{(i,j)}$; $H(\varphi)$ is [gapped](gapped-and-gapless-families-of-hamiltonians.md) if the universal Turing machine encoded in the interactions halts on input $n$ and gapless if it never halts. The source's Theorem 9 writes $\varphi\in\mathbb Q$; the interactions it renormalizes are defined for each natural number $n$ (its Definition 5), so the page reads $\varphi$ as $\varphi(n)$, $n\in\mathbb N$.

**Theorem (Watson, Onorati and Cubitt).** There is a real-space renormalization group map $\mathcal R$ acting on such Hamiltonians, with $k$-fold iterate $\mathcal R^{(k)}$, such that:

1. $\mathcal R$ is computable;
2. $\mathcal R^{(k)}(H(\varphi))$ is gapped if $H(\varphi)$ is gapped and gapless if $H(\varphi)$ is gapless, and the order parameter distinguishing the two phases has a renormalized counterpart that still distinguishes them;
3. for every $k$, the renormalized local interactions $\mathcal R^{(k)}(h(\varphi))$ lie in an explicit family $\mathcal F(\varphi,\tau_1,\tau_2,\{\alpha_i\},\{\beta_i\})$ whose parameters at step $k$ are computable;
4. if the universal machine does not halt on input $n$, then $\tau_2(k)=-2^k$ for all $k>k_0(\varphi)$, where $k_0(\varphi)$, the least $k$ with $2^k>|\varphi|+7$, is computable (Corollary 40; shorter segments do not encode the computation on input $n$); if it halts, there is $k_h(\varphi)$ with $\tau_2(k)=-2^k$ for $k_0(\varphi)<k<k_h(\varphi)$ and $\tau_2(k)=-2^k+\Omega(4^{k-k_h(\varphi)})$ for all $k>k_h(\varphi)$. No computable function of $n$ bounds $k_h(\varphi(n))$ over the inputs on which the machine halts; this is the sense in which the source calls $k_h(\varphi)$ uncomputable. On an input on which the machine halts, running the machine until it halts determines the halting computation and with it $k_h(\varphi)$, which Section 6.6 defines from the first segment scale $n_0$ with $4^{n_0}+1>2^{k_0(\varphi)}$ at which the encoded computation halts, so that $\lambda_0(H_q(4^n))>0$ for all $n\ge n_0$.

The Hamiltonian flows to one of two fixed points, a gapped one with low-energy properties like an Ising model in a field and a gapless one like the critical XY model, and determining which fixed point $H(\varphi)$ flows to under $\mathcal R$ is undecidable (Corollary 10).

Each individual step of the flow is computable; what cannot be computed is whether the trajectory ever leaves the non-halting branch, and a bound on the step $k_h(\varphi)$ at which it does.

## Depends on

- [The spectral gap of two-dimensional translation-invariant Hamiltonians is undecidable](the-spectral-gap-of-two-dimensional-hamiltonians.md)
- [Gapped and gapless families of lattice Hamiltonians](gapped-and-gapless-families-of-hamiltonians.md)
- [Halting of a code on an input](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/halts.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The renormalization map combines a renormalization of the classical Robinson tiling part, which maps the tiling to a coarser copy of itself by grouping blocks of tiles, with a renormalization of the quantum part that keeps track of the history-state computations placed along the tiling segments; exact formulas for the renormalized interactions keep them in the family $\mathcal F$. Since $\mathcal R$ preserves gapped and gapless behavior and the gapped and gapless cases flow to different fixed points, deciding the fixed point would decide the spectral gap of $H(\varphi)$, which is undecidable. The divergence statement follows by tracking, through the explicit renormalized family, the coefficient $\tau_2$ of the projector term in the renormalized on-site interaction; in the halting case its departure from $-2^k$ starts at a step $k_h(\varphi)$ fixed by the halting computation (the least $k$ with $4^{n_0}+1<2^k$, where $n_0$ is the first segment scale with $4^{n_0}+1>2^{k_0(\varphi)}$ at which the encoded computation halts, so that $\lambda_0(H_q(4^n))>0$ for all $n\ge n_0$; then, since eq. (6.76) in the proof of Theorem 48 gives $\tau_2(k)=-2^k+4^k\sum_{2^{k_0(\varphi)}<4^n+1<2^k}4^{-2n-1}\lambda_0(H_q(4^n))$, the scales below $2^{k_0(\varphi)}$ having cancelled against $\alpha_2(\varphi)$, $\tau_2(k)+2^k\ge4^{k-k_h(\varphi)}\lambda_0(H_q(4^{n_0}))>0$ for every $k\ge k_h(\varphi)$); whether such a step exists is the halting problem, and no computable function of $n$ bounds it. A good expansion links pages for the Robinson tiling and its block renormalization and for the structure of the history-state Hamiltonian under renormalization.

## Sources

- J. D. Watson, E. Onorati and T. S. Cubitt, "Uncomputably complex renormalisation group flows", *Nature Communications* 13, 7618, 2022, doi:[10.1038/s41467-022-35179-4](https://doi.org/10.1038/s41467-022-35179-4); read in arXiv:2102.05145v1 ([arXiv](https://arxiv.org/abs/2102.05145v1)), whose numbering is used: Theorem 1 (informal statement), Theorems 8 and 9, Corollary 10, Definitions 2 and 3 (gapped and gapless), Definition 5 (the interactions for each natural number $n$), Theorem 13 (renormalization of the Robinson tiling Hamiltonian), Corollary 40 with the remark after it ($k_0$), and Section 6.6 (Theorem 48 and eq. (6.76), the definition of $k_h$).
- T. Cubitt, D. Perez-Garcia and M. M. Wolf, "Undecidability of the spectral gap", *Forum of Mathematics, Pi* 10, e14, 2022, doi:[10.1017/fmp.2021.15](https://doi.org/10.1017/fmp.2021.15): the Hamiltonian $H(\varphi)$ being renormalized.
