# Bolthausen's iterative Gaussian conditioning lemma

Conditioning a GOE matrix $W$ on the linear observations $WQ=Y$ decomposes $W$ into an explicit deterministic projection onto the column space of $Q$ plus an independent GOE matrix acting on its orthogonal complement.

Let $n\geq2$ and $1\leq t<n$, let $W\sim\operatorname{GOE}(n)$ be a real symmetric Gaussian matrix with independent entries on and above the diagonal having $\operatorname{Var}(W_{ij})=(1+\delta_{ij})/n$, and let $Q\in\mathbb R^{n\times t}$ be deterministic with full column rank. Let $P_Q=Q(Q^\top Q)^{-1}Q^\top$ and $P_Q^\perp=I_n-P_Q$.

**Lemma (Bolthausen, 2014, Lemma 2).** Consider the linear constraint $WQ=Y$, where $Y\in\mathbb R^{n\times t}$ satisfies $Q^\top Y=Y^\top Q$. If $\widetilde W\sim\operatorname{GOE}(n)$ is an independent copy of $W$, then

$$
W\mid\{WQ=Y\}\ \stackrel d=\ P_Q^\perp\widetilde W P_Q^\perp+W_{\mathrm{det}}(Q,Y),
$$

where

$$
\begin{aligned}
W_{\mathrm{det}}(Q,Y)
&=P_QW+WP_Q-P_QWP_Q\\
&=Y(Q^\top Q)^{-1}Q^\top+Q(Q^\top Q)^{-1}Y^\top
-Q(Q^\top Q)^{-1}(Q^\top Y)(Q^\top Q)^{-1}Q^\top.
\end{aligned}
$$

In particular, for every deterministic $m\in\mathbb R^n$, decomposed as $m=P_Qm+P_Q^\perp m$,

$$
Wm\mid\{WQ=Y\}\ \stackrel d=\ P_Q^\perp\widetilde W(P_Q^\perp m)
+Q(Q^\top Q)^{-1}Y^\top(P_Q^\perp m)
+Y(Q^\top Q)^{-1}Q^\top m.
$$

## Depends on

- [Approximate Message Passing (AMP) and the Onsager reaction term](approximate-message-passing-and-onsager-term.md): AMP and Onsager-correction terminology

## Proof depends on

- [Gaussian conditioning](../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-of-has-gaussian-law.md): Gaussian conditioning on linear observations

## Sources

- E. Bolthausen, "An Iterative Construction of Solutions of the TAP Equations for the Sherrington–Kirkpatrick Model", *Communications in Mathematical Physics* 325 (2014), 333–366, Lemma 2, [doi:10.1007/s00220-013-1862-3](https://doi.org/10.1007/s00220-013-1862-3).
