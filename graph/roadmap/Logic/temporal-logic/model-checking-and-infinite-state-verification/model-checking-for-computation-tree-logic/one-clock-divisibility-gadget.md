# The one-clock divisibility gadget

The one-clock divisibility gadget with divisor parameter $z$ is a discrete-time parametric timed automaton with one clock $x$ and three distinct states: an initial state $i$, an intermediate state $p$, and a final state $f$. The parameter and clock values lie in $\mathbb N=\{0,1,\ldots\}$. Its only edges are an unguarded zero-time edge from $i$ to $p$ resetting $x$; an unguarded unit-time loop at $p$ without a reset; a zero-time loop at $p$ guarded by $x=z$ and resetting $x$; and a zero-time edge from $p$ to $f$ guarded by $x=z$ and not resetting $x$. The invariant at $p$ is $x\le z$; the invariants at $i$ and $f$ impose no restriction. Under the [discrete edge rule](../timed-and-infinite-state-verification/parametric-timed-ctl-model-checking-is-undecidable.md), no independent delay is allowed. On each transition, add the time increment to the clock, check the guard, and then apply the reset if specified. The clock values at the source and destination configurations must satisfy their respective invariants. Proposition labels can be assigned separately.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Bruyère and J.-F. Raskin, "Real-time model-checking: parameters everywhere", Logical Methods in Computer Science 3(1), paper 7 (2007), doi:10.2168/LMCS-3(1:7)2007, arXiv:cs/0701138v2, Definitions 2.2–2.3, p. 4, and proof of Theorem 3.2, pp. 7–8, Figure 2.
