# Szykuła’s explicit cubic reset-threshold bound

For $n\ge 1$, let $C(n)$ be the maximum reset threshold of a synchronizing complete deterministic finite automaton with $n$ states over a finite nonempty alphabet. Then

$$
C(n)\le\frac{85059n^3+90024n^2+196504n-10648}{511104}.
$$

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Proof depends on

- [Szykuła’s parameterized reset-word bound](szykula-parametrized-reset-bound.md)
- [A quadratic reset bound for automata with a sink](reset-threshold-with-a-unique-sink.md)
- [The Pin–Frankl cubic bound on the reset threshold](pin-frankl-reset-threshold-bound.md)

## Sources

- M. Szykuła, [“Improving the Upper Bound on the Length of the Shortest Reset Words”](https://doi.org/10.4230/LIPIcs.STACS.2018.56), *STACS 2018*, LIPIcs 96, article 56, §3, Theorem 11, pp. 56:8–56:10 (the proof uses the classical bound for $n<9$).
- M. V. Volkov, [“Synchronization of finite automata”](https://doi.org/10.4213/rm10005e), *Russian Mathematical Surveys* 77 (2022), 819–891, §3.3, equation (9).
