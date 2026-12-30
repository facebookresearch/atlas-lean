# The supremum of the random walk is a stationary law of Lindley's recursion

Let $X_1,X_2,\ldots$ be i.i.d. real random variables on a probability space. Put $S_0=0$, $S_k=X_1+\cdots+X_k$ and $M_\infty=\sup_{k\ge0}S_k$, and assume that $M_\infty$ is finite almost surely. If $W$ has the law of $M_\infty$ and $X$ is independent of $W$ with the law of $X_1$, then $\max(0,W+X)$ has the law of $M_\infty$. Thus this law is stationary for Lindley's recursion $W_{n+1}=\max(0,W_n+X_{n+1})$ when the initial workload is independent of the increments.

## Depends on

- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Running and all-time maxima of a walk](running-and-all-time-walk-maxima.md)

## Proof depends on

- [Shift invariance of the i.i.d. product measure](../../random-walks/drift-and-oscillation-of-random-walks/map-shift-seq-infinite-pi.md)
- [Independence of an initial segment and the remaining path](../../random-walks/gumbel-limit-of-the-maximal-segment-score/indep-past-path-shift.md)
- [Measurability of countable suprema](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)

## Background

- [Reversal identifies the finite-horizon workload law](finite-horizon-lindley-reversal-law.md) gives the finite-time maximum representation when the recursion starts empty.

The dependent-increment stationary construction of Loynes is a separate result. This statement concerns invariance only, not uniqueness or convergence from another initial law.

## Expansion

A source or checked Lean proof is still needed for the forward-supremum fixed point with an independent fresh increment when $M_\infty$ is finite almost surely, without any moment or drift hypothesis.

## Sources

- D. J. Aldous and A. Bandyopadhyay, *A survey of max-type recursive distributional equations*, *The Annals of Applied Probability* 15(2) (2005), 1047–1110, DOI 10.1214/105051605000000142 (electronic reprint arXiv:math/0401388v3), §1.1.3, Example 2, (3) and (5), for the forward-supremum fixed point in the negative-mean case; §2.1, Definition 3(iii), for independence of the fresh input; §2.7 for the stationary-law interpretation.
- L. Györfi and G. Morvai, *Queueing for ergodic arrivals and services*, in *Limit Theorems in Probability and Statistics*, Vol. II (2002), 127–141, [author copy](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), §2.1, Theorem 1, proof Steps 1–2 (pp. 2–3 of the author copy). Step 1 proves finiteness under the negative-mean hypothesis. Step 2 gives the shift identity for the backward workload.
- O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions via Lindley-type recursions*, *Stochastic Processes and their Applications* 165 (2023), 316–336, <https://doi.org/10.1016/j.spa.2023.09.004>, §3, (15)–(16), p. 321, for the finite-time recursion and maximum representation.
