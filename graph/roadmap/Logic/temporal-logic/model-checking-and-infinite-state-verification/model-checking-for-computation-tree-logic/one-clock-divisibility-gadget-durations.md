# Finite-run durations of the one-clock divisibility gadget

Take the one-clock divisibility gadget with divisor parameter $z$, initial state $i$, and final state $f$. Under the [discrete edge rule](../timed-and-infinite-state-verification/parametric-timed-ctl-model-checking-is-undecidable.md), time advances only by the increment on a traversed edge; there are no independent delays. For every valuation $z=a$ and every positive integer $D$, there exists a finite sequence of legal transitions from $(i,0)$ to $(f,a)$ whose time increments sum to $D$ if and only if $D=ka$ for some nonnegative integer $k$. In each configuration pair the second coordinate is the clock value.

## Depends on

- [The one-clock divisibility gadget](one-clock-divisibility-gadget.md)

## Proof depends on

None.

## Sources

- V. Bruyère and J.-F. Raskin, "Real-time model-checking: parameters everywhere", Logical Methods in Computer Science 3(1), paper 7 (2007), doi:10.2168/LMCS-3(1:7)2007, arXiv:cs/0701138v2, Definition 2.3, p. 4, and proof of Theorem 3.2, pp. 7–8, Figure 2.
