# Singleton models of the recurrence sentence and recurrent computations

Let $M$ be a nondeterministic two-counter machine with a finite set of control states, transition set $\Delta$, initial transition $\delta_{\mathrm{init}}$ incrementing counter 1 and designated recurrent transition $\delta_{\mathrm{rec}}$. Let $\varphi_M$ be its [two-variable recurrence sentence](two-variable-recurrence-sentence.md) over the segment alphabet $AP$.

A configuration consists of a transition in $\Delta$ and the two counter values in $\mathbb N$, including zero. In a computation the target state of each transition is the source state of the next. The transition acts on one counter, leaving the other unchanged: an increment adds one, a decrement requires a positive value and subtracts one, and a zero test requires and preserves zero.

The following conditions are equivalent:

- There is an infinite computation starting with $(\delta_{\mathrm{init}},(0,0))$ in which $\delta_{\mathrm{rec}}$ occurs infinitely often.
- There is a trace $\pi\in(2^{AP})^\omega$ with $\{\pi\}\models\varphi_M$. Both variables read $\pi$ from position zero along one trajectory that advances at least one pointer at every step and each pointer infinitely often.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)
- [A two-variable asynchronous HyperLTL sentence for counter-machine recurrence](two-variable-recurrence-sentence.md)

## Proof depends on

- [Segment code for a two-counter configuration](counter-machine-configuration-segment.md)
- [Common stuttering expansions preserve the configuration sequence](stuttering-preserves-configurations.md)
- [Temporal test for one-segment-shifted alignment](shifted-segment-alignment.md)
- [Temporal test for a machine step between aligned segments](aligned-counter-successor-test.md)

## Sources

- L. Bozzelli, A. Peron and C. Sánchez, *Expressiveness and Decidability of Temporal Logics for Asynchronous Hyperproperties*, CONCUR 2022, LIPIcs 243, article 27, doi:10.4230/LIPIcs.CONCUR.2022.27; arXiv:2207.02956v1, §3.1, pp. 5–6 (fair trajectories) and pp. 7–8 (recurrence problem and proof of Theorem 3.6), Appendix 7.3, pp. 20–22 (initial increment on p. 21 and singleton-model equivalence on p. 22).
