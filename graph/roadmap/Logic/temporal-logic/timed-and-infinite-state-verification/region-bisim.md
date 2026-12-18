# Timed and infinite-state verification

Region equivalence is a bisimulation for the time-abstract semantics.
Two configurations of the same finite typed `A` are related exactly when
they have the same location and their valuations are region-equivalent at
`A.ceil`; each abstract delay or exact action transition is matched in both
directions under the same action/anonymous-delay label, and relatedness holds
at the targets. Time labels erase duration.

## Sources

- derived here for the native separate-step/duration-erasing semantics with bounded Boolean invariants and zero delay, following clock regions in R. Alur and D. L. Dill (1994), Def. 4.3 and the representation after Example 4.4, and positive time successors in the sense of Def. 4.6. No validity, reachability, or determinism hypothesis is needed.
