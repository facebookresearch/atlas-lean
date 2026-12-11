# The Pin–Frankl cubic bound on the reset threshold

For each $n\ge 1$, every synchronizing complete deterministic finite automaton with $n$ states over a finite nonempty alphabet has a reset word of length at most $(n^3-n)/6$. Equivalently, the maximum reset threshold $C(n)$ among these automata satisfies

$$
C(n)\le \frac{n^3-n}{6}.
$$

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Proof depends on

- [The Pin–Frankl bound for compressing a subset](pin-frankl-subset-compression.md)
- [Hockey-stick identity (the classical case)](../../../Combinatorics/binomial-coefficients/binomial-sums/hockey-stick-identity/sum-choose-succ-mul-add.md)

## Sources

- M. V. Volkov, [“Synchronization of finite automata”](https://doi.org/10.4213/rm10005e), *Russian Mathematical Surveys* 77 (2022), 819–891, §3.2, Algorithm 1 and equations (6)–(7); the one-state case is recorded before (8).
- M. V. Volkov, [“List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata”](https://arxiv.org/abs/2508.15655v4), §1.2 (the Pin–Frankl bound).
