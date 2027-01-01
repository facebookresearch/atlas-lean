# Stationary first gap of a continuous symmetric walk via ladder heights

Let $(X_j)_{j\ge1}$ be independent, identically distributed real random variables with a continuous probability density $f$ satisfying $f(x)=f(-x)$ for every $x\in\mathbb R$. Set $S_0=0$ and $S_n=\sum_{j=1}^n X_j$ for $n\ge1$. For each integer $n\ge1$, write $M_{0,n}\le\cdots\le M_{n,n}$ for the sorted list of $S_0,\ldots,S_n$, counted with multiplicity, and put $d_{1,n}=M_{n,n}-M_{n-1,n}$.

Let $T_0=0$ and, for each integer $m\ge0$, let $T_{m+1}=\inf\{j>T_m:S_j>S_{T_m}\}$ when $T_m$ is finite, with $\inf\varnothing=\infty$ and $T_{m+1}=\infty$ if $T_m=\infty$. All these epochs are almost surely finite. Write $H=S_{T_1}$ for the first strict ascending ladder height and define the ascending ladder renewal function by $U(y)=\sum_{m=0}^{\infty}\mathbb P(T_m<\infty,\ S_{T_m}\le y)$ for $y\ge0$, where the event involving $S_{T_m}$ is evaluated only on $\{T_m<\infty\}$.

If $H_1,H_2$ are independent random variables each with the law of $H$, then the laws of $d_{1,n}$ converge in total variation to the law of $D=\min(H_1,H_2)$ as $n\to\infty$. In particular, $\mathbb P(0<D<\infty)=1$. For every real $\delta\ge0$,

$$
\mathbb P(D>\delta)=\mathbb P(H>\delta)^2=\left(\int_0^\infty f(\delta+y)U(y)\,dy\right)^2.
$$

The integral is the nonnegative Lebesgue integral and is finite; at $\delta=0$ it equals one before squaring. No moment assumption on the increments is needed. This is a limit of laws of finite-path gaps, not a gap between maxima of an infinite trajectory.

## Proof sketch

The Sparre Andersen survival probabilities tend to zero, so the first positive passage and, by reflection, the first negative passage are finite almost surely. Restarting at successive strict ladder epochs gives independent positive height increments on the ascending side and the same conclusion after reflection on the descending side. The sums of these positive increments diverge, so the walk oscillates. The finite-vector gap limit at rank one is the smaller of the two minima of the Feller chains after excluding their starting positions and reflecting the downward chain. These minima are independent and have the strict ascending and reflected weak descending first ladder-height laws, respectively. At each positive time the walk has probability zero of being at zero, so the weak descending passage agrees almost surely with the strict descending passage. Reflection symmetry makes its reflected height have the law of $H$. The single-height renewal integral then gives the displayed tail.

- Prove that for the walk above with i.i.d. increments of continuous symmetric density the laws of $d_{1,n}$ converge in total variation to the law of a variable $W_1$ with $\mathbb P(W_1>w)=\mathbb P(S_{\tau^+}>w)\,\mathbb P(-S_{\tau_0^-}>w)$ for $w>0$, where $\tau_0^-=\inf\{j\ge1:S_j\le0\}$ (Pitman and Tang, 2023, arXiv:2007.13991v2, Corollary 1.4 and §3.3).
- Prove that for i.i.d. increments with a continuous symmetric density, $-S_{\tau_0^-}$ has the law of $H=S_{\tau^+}$ (not covered in Pitman and Tang, 2023, arXiv:2007.13991v2, Corollary 1.4).
- Prove that $\mathbb P(H>\delta)=\int_0^\infty f(\delta+y)\,U(y)\,dy$ for every $\delta\ge0$ (stated without proof in Godrèche and Luck, 2025, arXiv:2502.18391v2, §2, Eq. (18)).

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)
- [Ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Integration](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Independence of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)
- [Finite vectors of top gaps via Feller chains](finite-vectors-of-top-gaps-via-feller-chains.md)
- [Feller chain minima and first ladder heights](feller-chain-minima-and-first-ladder-heights.md)
- [First ladder-height tail from the renewal function](first-ladder-height-tail-from-renewal-function.md)

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/pdf/2007.13991v2), authors' version: Theorem 1.1(i), p. 2; Theorem 1.3 and Eq. (1.7), p. 3; Corollary 1.4 and Eq. (1.13), p. 4; Proposition 2.3, Eqs. (2.7)–(2.8), p. 9; §3.3, Eqs. (3.9)–(3.10), p. 12. The renewal integral follows by conditioning on the last jump, using the stopped occupation function in Theorem 1.3, p. 3, and its renewal interpretation in §3.4, p. 13.
