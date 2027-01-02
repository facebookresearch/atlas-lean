# Exact-time existential eventuality in parametric timed CTL

Fix a discrete-time one-clock parametric timed automaton with a finite parameter set $\Theta$, and a valuation $v:\Theta\to\mathbb N$, where $\mathbb N=\{0,1,\ldots\}$. Let $\alpha=c+\sum_{\theta\in\Theta}c_\theta\theta$ with $c,c_\theta\in\mathbb N$, and let $P$ be a quantifier-free PTCTL formula, evaluated at configurations under $v$. Under the [discrete edge rule](../timed-and-infinite-state-verification/parametric-timed-ctl-model-checking-is-undecidable.md), time advances only by the increment on a traversed edge; there are no independent delays. The formula $\mathsf{EF}_{=\alpha}P$ holds at a configuration $C$ if there is an infinite sequence of legal transitions at valuation $v$, starting at $C$, with time increments $\tau_r\in\{0,1\}$ for $r\ge0$ and $\sum_{r\ge0}\tau_r=\infty$, such that for some index $j\ge0$ the configuration at index $j$ satisfies $P$ and $\sum_{0\le r<j}\tau_r=v(\alpha)$. The configuration at index zero is $C$ and has elapsed time zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Bruyère and J.-F. Raskin, "Real-time model-checking: parameters everywhere", Logical Methods in Computer Science 3(1), paper 7 (2007), doi:10.2168/LMCS-3(1:7)2007, arXiv:cs/0701138v2, Definitions 2.3–2.5, pp. 4–5.
