# Converting a succinct one-counter net to unary updates

Let $N$ be a real-time one-counter net with integer counter updates encoded in
binary. One can construct, with at most an exponential increase in size, a
real-time one-counter net with unary updates ($-1$, $0$, or $+1$)
that recognizes the same language. The conversion preserves history-determinism:
if $N$ is history-deterministic, so is the resulting net. Both nets start with
counter zero and accept by final control state, irrespective of the final
counter value.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)

## Proof depends on

No additional proof prerequisites.

## Sources

- Keya Prakash and K. S. Thejaswini, [“On History-Deterministic One-Counter Nets”](https://doi.org/10.1007/978-3-031-30829-1_11), FoSSaCS 2023, §2, pp. 221–222 (one-counter nets and Remark 1), and §5.1, p. 233 (conversion immediately before Proposition 24).
