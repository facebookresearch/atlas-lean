# Conditional Poisson approximation of the circular beta-ensemble coarse peak process

Fix $\beta>0$ and use the reversed OPUC polynomials $\Phi_n^*$ and the field $\varphi_n$ from the infinite Verblunsky recursion. Take $\sigma=1$ or $\sigma=i$ in (1.10). Let $m_n=\log n-\tfrac34\log\log n$ for $n\ge3$. For an integer $k_1>1$, use the arcs $2\pi[(j-1)k_1/n,jk_1/n)$ of (1.13), indexed by $j\in\mathcal J_{n,k_1}=\{1,\ldots,\lceil n/k_1\rceil\}$, with right endpoints $\theta_j$ (angles are taken modulo $2\pi$). Write $E_{k_1}=C([-2\pi k_1,0],\mathbb C)$. For $u\in[-2\pi k_1,0]$ define the local decoration by (1.14):

$$
D_j(u)=
\begin{cases}
\bigl(\Phi_n^*(e^{i(\theta_j+u/n)})\bigr)^2 e^{-i(n+1)\theta_j-\sqrt{8/\beta}\,m_n},&\sigma=1,\\
\exp\!\bigl(\varphi_n(\theta_j+u/n)-\sqrt{8/\beta}\,m_n\bigr),&\sigma=i.
\end{cases}
$$

Set $k_1^+=k_1\exp((\log k_1)^{29/30})$ and $n_1^+=\lfloor n/k_1^+\rfloor$. Take $n$ large enough that $n_1^+\ge3$, and set $V_j=\sqrt2\,m_{n_1^+}-\sqrt{\beta/4}\,\varphi_{n_1^+}(\theta_j)$. On the marked space $\Gamma=[0,2\pi]\times\mathbb R\times E_{k_1}$ use the point measure

$$
\operatorname{Ext}_n^{k_1}=\sum_{j\in\mathcal J_{n,k_1}}\delta_{(\theta_j,V_j,D_je^{\sqrt{4/\beta}\,V_j})},
$$

where $\delta$ is unit mass at the indicated triple. For $k_2$ a power of two, condition on the first $k_2$ Verblunsky coefficients. Write $\Pi^{k_1,k_2}$ for the conditional Poisson random measure with intensity

$$
\mathcal D_{k_2}(\theta)\,d\theta\; I(v)\,dv\;\mathfrak p_{k_1}(v,df).
$$

Here $\mathcal D_{k_2}$ is the OPUC derivative weight, $\mathfrak p_{k_1}$ is the decoration kernel from (2.78) for the stated mode $\sigma$, with the auxiliary barrier cutoff $k_4$ and mesh parameter $k_5$ suppressed, and $I(v)=\sqrt{2/\pi}\,v e^{\sqrt2 v}$ on $[L^{1/10},L^{9/10}]$, zero elsewhere, with $L=\log k_1^+$. The wider and narrower comparisons $\Pi^{k_1,k_2,\prime}$ and $\Pi^{k_1,k_2,\prime\prime}$ use $I'$ and $I''$ instead, with supports $[(L/2)^{1/10},(2L)^{9/10}]$ and $[(2L)^{1/10},(L/2)^{9/10}]$, respectively, and the same density on their supports.

On marks $(\theta,h,f)$ use the distance $\partial_0$ equal to the sum of circular location distance, $|h-h'|$, and $\|f-f'\|_\infty$, truncated at one. The configuration distance $\partial_1$ is zero for two empty configurations, one for different point counts, and the minimum over bijections of the largest matched $\partial_0$ distance otherwise. The distance $\partial_2$ between the laws of two point measures is the infimum of the expected $\partial_1$ distance over couplings of their laws.

For $b>0$ restrict to $\Gamma_b=\{(\theta,v,f):e^{-b}\le\|fe^{-\sqrt{4/\beta}\,v}\|_\infty\le e^b\}$. There define

$$
\iota(\theta,v,f)=\bigl(\theta,\log\|fe^{-\sqrt{4/\beta}\,v}\|_\infty,fe^{-\sqrt{4/\beta}\,v}\bigr).
$$

Writing $\iota_\#Q$ for pushforward, the successive upper limits satisfy

$$
\limsup_{k_2\to\infty}\ \limsup_{k_1\to\infty}\ \limsup_{n\to\infty}
\partial_2\!\left(\iota_\#(\Pi^{k_1,k_2}|_{\Gamma_b}),\iota_\#(\operatorname{Ext}_n^{k_1}|_{\Gamma_b})\right)=0,
$$

with the dyadic limit along powers of two. As in §1.3 and the approximation regime of Proposition 2.15, the displayed limits suppress the auxiliary scales: choose them independently of $n$, taking the scales large in the order $n$, $k_1$, dyadic $k_2$, then the barrier cutoff $k_4$ and mesh parameter $k_5$. The statement also holds for each of the wider and narrower Poisson intensity windows.

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Dyadic convergence of the circular beta-ensemble derivative measure](cbe-derivative-measure-dyadic-convergence.md)
- [Finite-window decoration kernel for the circular beta-ensemble](cbe-decoration-kernel/cbe-decoration-kernel-definition.md)
- [Poisson point process with finite intensity](../../../../point-processes/poisson-point-processes/poisson-point-process.md)
- [Wasserstein distance as an infimum over couplings](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)

## Proof depends on

- [Dyadic convergence of the circular beta-ensemble derivative measure](cbe-derivative-measure-dyadic-convergence.md): in particular, finiteness and nonatomicity.
- [Local diffusion coupling for circular beta-ensemble Prüfer phases](cbe-prufer-local-diffusion-coupling.md)

## Remarks

The [Tightness of the centered maximum of the CUE and circular beta-ensemble characteristic polynomial](cue-and-cbe-characteristic-polynomial-maximum-tightness.md) concerns the characteristic polynomial rather than the reversed-OPUC field. The [Bramson–Aïdékon branching random walk extremum](bramson-aidekon-maximum-of-branching-random-walk.md) is a related limit in a different model.

## Expansion

State the preliminary truncation and replacement bounds (Propositions 2.15 and 2.18), the one- and two-ray estimates (Proposition 2.20 and §2.8), the conditional Poisson estimate (Proposition 2.22 with Appendix A, Theorem A.1), and the intensity concentration and comparison (Lemma 2.24, Proposition 2.25 and Theorem A.2). State the centered reversed-OPUC maximum tightness (Theorem 1.3, p. 4), used after (2.70), p. 45, and the entropic-window estimate (1.12), p. 5, used in the proof of Lemma 3.3, p. 51. State the unaveraged-kernel comparison in Lemma 10.2, used in (2.72), p. 46, and the phase-mixing estimate used in Proposition 2.25 (Corollary 10.5, p. 100).

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Section 1.3, pp. 5–8, (1.13)–(1.25) defines the marks, intensity windows, matching and coupling distances, and states Theorem 1.10 with the order of limits. Table 2, p. 17, records the kernel’s dependence on the auxiliary scales; Proposition 2.15, p. 33, displays their order in the approximation. Section 1.6, pp. 15–16, locates the scale splitting, two-moment comparison and concentration steps; §2.4, §2.7–2.9 and Appendix A give those estimates.
