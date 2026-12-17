# Half-line Skorokhod compactness and finite-state tightness

The local Skorokhod $J_1$ topology treats restrictions only at continuity horizons of a limiting path. The Euclidean compactness and tightness criteria use a half-open partition whose last endpoint covers the horizon. The endpoint-aware finite-state condition uses a different modulus and is sufficient only.

## Statements

- [Local Skorokhod J1 topology on the half-line](local-j1-metric.md)
- [Half-line Skorokhod space with Euclidean values is Polish](local-j1-polish.md)
- [Half-line oscillation modulus for Euclidean-valued paths](half-line-oscillation-modulus.md)
- [Vanishing and measurability of the Euclidean half-line oscillation modulus](half-line-modulus-regularity.md)
- [Relative compactness of Euclidean-valued path families on the half-line](half-line-path-relative-compactness.md)
- [Tightness of sequences of Euclidean-valued half-line Skorokhod laws](half-line-sequence-law-relative-compactness.md)

## Finite-state sufficient hypotheses

Let $E$ be a finite metric space and $H\subseteq(0,\infty)$ unbounded. Write $w'_T$ for the [endpoint-aware modulus](../endpoint-aware-modulus-w-t-of-finite-valued-cadl.md) of a path restricted to $[0,T]$, with the last interval closed and $0<\delta<T$. The finite-state use of the half-line criteria is:

- **Deterministic.** A family $A\subseteq D_E[0,\infty)$ is relatively compact if $\lim_{\delta\downarrow0}\sup_{x\in A}w'_T(x,\delta)=0$ for every $T\in H$.
- **Probabilistic.** The laws of $(X^m)$ in $D_E[0,\infty)$ are tight if $\lim_{\delta\downarrow0}\limsup_{m\to\infty}\mathbb P(w'_T(X^m,\delta)>0)=0$ for every $T\in H$.

Compact containment is automatic for finite $E$. The separation test involves the first gap, every gap between jumps, and the last gap to $T$; a jump at $T$ is counted. The pulses $\mathbf 1_{[1,1+1/m)}$ fail the test. The compact family $\{\mathbf 1_{\{t\ge s\}}:s\ge1\}\cup\{0\}$ in the two-state discrete metric shows why there is no converse: its supremum of $w'_T$ is $1$ for every $T\ge1$ and $0<\delta<T$.

## Background

- [Compact-interval Skorokhod topology](../skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md).
- [Compact-interval modulus criterion](../tightness-in-d-via-the-modulus-w-prime.md), with its own endpoint convention.

## Sources

- N. Freeman and J. M. Swart, [*Skorokhod’s topologies on path space*](https://alea.impa.br/articles/v23/23-34.pdf), ALEA 23 (2026), 919–961, §1.7, Lemma 1.17 and (1.41), for the local half-line topology and restriction at continuity horizons.
- R. J. Williams, [*Summary of results on path spaces and convergence in distribution for stochastic processes*](https://mathweb.ucsd.edu/~williams/courses/m28917/pathspaceconv.pdf), October 2, 2017, §C.2, Definition C.1 and Proposition C.3, p. 6, and §D.2, Theorem D.7, p. 8, for the half-open modulus and Euclidean compactness and tightness. The endpoint-aware finite-state test is not stated as a theorem of either source.
