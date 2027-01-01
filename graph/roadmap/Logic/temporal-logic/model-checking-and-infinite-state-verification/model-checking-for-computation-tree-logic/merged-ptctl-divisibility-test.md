# An exact-time CTL formula tests divisibility in the merged automaton

Let $m$ be a positive integer, and for each $1\le\ell\le m$ let $z_\ell,z'_\ell$ belong to a finite set of natural-number parameters; parameters may repeat. Take a disjoint copy of the one-clock divisibility gadget with divisor parameter $z_\ell$ for each $\ell$, using a common clock $x$, and identify just their initial states to obtain one state $q$. Choose pairwise distinct atomic propositions $\sigma_{1,\ell},\sigma_{2,\ell}$ for all $\ell$. Put all the labels $\sigma_{1,\ell}$ on $q$, put $\sigma_{2,\ell}$ only on the final state of gadget $\ell$, and give the other states no labels. Add one fresh unlabeled sink with no invariant restriction, an unguarded zero-time edge from each final state to the sink, and an unguarded unit-time loop on the sink, all without resets. Under the [discrete edge rule](../timed-and-infinite-state-verification/parametric-timed-ctl-model-checking-is-undecidable.md), time advances only by the increment on a traversed edge; there are no independent delays. An atomic proposition holds at a configuration if and only if its state carries the proposition and an infinite legal run of infinite total duration starts at that configuration. For every valuation $v$ and every $\ell$ with $v(z'_\ell)>0$, the formula $\sigma_{1,\ell}\wedge\mathsf{EF}_{=z'_\ell}\sigma_{2,\ell}$ holds at $(q,0)$ under $v$ if and only if $v(z'_\ell)=k\,v(z_\ell)$ for some nonnegative integer $k$.

## Depends on

- [The one-clock divisibility gadget](one-clock-divisibility-gadget.md)
- [Exact-time existential eventuality in parametric timed CTL](exact-time-parametric-eventuality.md)

## Proof depends on

- [Finite-run durations of the one-clock divisibility gadget](one-clock-divisibility-gadget-durations.md)

## Sources

- V. Bruyère and J.-F. Raskin, "Real-time model-checking: parameters everywhere", Logical Methods in Computer Science 3(1), paper 7 (2007), doi:10.2168/LMCS-3(1:7)2007, arXiv:cs/0701138v2, Definition 2.5, p. 5, and proof of Theorem 3.2, pp. 7–8, Figure 2.
