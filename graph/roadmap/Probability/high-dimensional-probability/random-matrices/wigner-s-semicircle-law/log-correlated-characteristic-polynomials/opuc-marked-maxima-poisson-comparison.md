# Sequential Poisson comparison for marked OPUC maxima

Fix $\beta>0$. Use the real marked arc process $\operatorname{Ex}_{n}^{k}$ on $\mathbb T\times\mathbb R\times\mathcal C_k$ and the limiting real derivative measure $\mathscr D_\infty$ from the same Szegő construction. The comparison below retains the exceedance information used for the characteristic-polynomial maximum.

There is a sequence of deterministic finite Borel measure triples $(\nu_k^-,\nu_k^0,\nu_k^+)_{k\geq 2}$ on the respective mark spaces $\mathbb R\times\mathcal C_k$, with $\nu_k^-\leq\nu_k^0\leq\nu_k^+$. Each measure is carried by pairs $(w,f)$ with $f\ne 0$ and $w=\log\|f\|_\infty$, and is invariant under multiplying $f$ by a constant of modulus one. For $s\in\{-,0,+\}$ let $\Pi_k^s$ be a point process that, conditional on $\mathscr D_\infty$, is Poisson of intensity $\mathscr D_\infty\otimes\nu_k^s$. For every $b>0$, write $S_{k,b}=\mathbb T\times[-b,b]\times\mathcal C_k$. For every such $b$ and $s$,

$$
\limsup_{k\to\infty}\limsup_{n\to\infty}\partial_2\bigl(\operatorname{Ex}_{n}^{k}|_{S_{k,b}},\Pi_k^s|_{S_{k,b}}\bigr)=0.
$$

The vertical bar denotes restriction. The point distance is the shorter angular distance plus absolute height difference plus supremum-norm profile difference, truncated at $1$. The distance between finite configurations of the same positive size is the minimum, over bijections of their points counted with multiplicity, of the maximum matched point distance. It is $0$ for two empty configurations and $1$ for unequal sizes. The distance $\partial_2$ is the infimum of the expected configuration distance over couplings of the two laws.

For these same measures, let $L_k^s(x)=\nu_k^s(\{(w,f):H_{k,1}(f;\alpha)\geq x\})$ for $x\in\mathbb R$ and $|\alpha|=1$, where $H_{k,1}$ is the phase-corrected height. Rotation invariance makes this number independent of $\alpha$. For each fixed $x$ there are nonnegative $\varepsilon_k(x)\to 0$ as $k\to\infty$ such that, for all sufficiently large $k$,

$$
(1-\varepsilon_k(x))L_k^-(0)\leq e^{\sqrt{2\beta}x}L_k^0(x)\leq(1+\varepsilon_k(x))L_k^+(0).
$$

## Depends on

- [Dyadic convergence of the real OPUC derivative measures](opuc-real-derivative-measure-convergence.md)
- [Marked arc maxima of the real OPUC field](opuc-marked-arc-maxima.md)
- [Phase reconstruction of the circular characteristic-polynomial maximum](opuc-phase-reconstruction-of-circular-maximum.md) (the height functional)

## Proof depends on

- Theorem 1.10 for the finite-coarse-scale comparison after the change of marks (1.22); that comparison sends $n$, then the arc-window parameter $k_1$, then the dyadic coarse cutoff $k_2$ to infinity.
- Dyadic weak convergence of the derivative measures, the compact-height intensity bound (1.34) from Lemma 2.24, and the Poisson comparison of Theorem A.2 for replacing the coarse spatial measure by its weak limit.
- The regularity estimate for the decoration kernel used in the proof of (1.31), Corollary 10.3.

## Proof outline

Take the three mark measures to be the pushforwards in (1.22)–(1.23), using respectively the narrower, nominal, and wider deficit intervals in (1.21). The rotation in (2.78) preserves norms and makes each mark measure invariant under constant phase rotations. Theorem 1.11 gives the compact-height comparison for all three. For the exceedance bound, apply the kernel estimate after shifting the deficit variable by $\sqrt{\beta/4}x$. At fixed $x$, the shifted nominal interval is eventually between the narrower and wider intervals, and the ratio of the linear deficit prefactors tends uniformly to one there. This gives (1.31) with the rate $\sqrt{2\beta}$. The mark laws depend on $k$; the comparison does not require convergence of the local profiles as $k\to\infty$.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the C$\beta$E ensemble*, Forum of Mathematics, Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129), §1.3, (1.21)–(1.27), Theorems 1.10–1.11, (1.31), (1.33)–(1.34), Lemma 2.24, (2.78), Corollary 10.3, and Appendix A, Theorem A.2.
