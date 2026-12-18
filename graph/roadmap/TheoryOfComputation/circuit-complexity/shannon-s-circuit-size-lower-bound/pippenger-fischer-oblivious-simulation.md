# Pippenger–Fischer: oblivious simulation and circuits of size O(t log t)

Pippenger and Fischer showed that multitape Turing machines can be simulated obliviously with only a logarithmic slowdown, so time t computations have circuits of size O(t log t).

**Theorem (Pippenger–Fischer, 1979).** For every multitape Turing machine $M$ running in time $t(n) \ge n$ there is an oblivious two-tape Turing machine $M'$ (whose head positions at each step depend only on the input length) that computes the same function in time $O(t(n) \log t(n))$. Consequently every language in $\mathrm{DTIME}(t(n))$ is decided by a family of Boolean circuits of fan-in two with $O(t(n) \log t(n))$ gates.

## Expansion

The simulation keeps each tape of $M$ on a track divided into blocks of sizes $2^i$ around a fixed head position and moves the contents rather than the head, as in Hennie and Stearns' two-tape simulation, so that the head motion of $M'$ follows a fixed recursive schedule. Each block of size $2^i$ is rearranged once every $2^i$ steps at cost $O(2^i)$, giving $O(\log t)$ amortized cost per step. Oblivious machines translate directly into circuits by unrolling time.

Key unstated prerequisites needed before this node is ready for formalization:

- Hennie–Stearns block-buffer simulation of many tapes on two tapes.
- Oblivious Turing machines and their translation into circuits.

## Depends on

- [Oblivious simulation of a Turing machine in quadratic time](../../turing-machines/multi-tape-and-multi-stack/oblivious-simulation-in-quadratic-time.md)

## Proof depends on

- [Oblivious simulation of a Turing machine in quadratic time](../../turing-machines/multi-tape-and-multi-stack/oblivious-simulation-in-quadratic-time.md)

## Sources

- N. Pippenger and M. J. Fischer, "Relations among complexity measures", Journal of the ACM 26(2) (1979), 361–381, [doi:10.1145/322123.322138](https://doi.org/10.1145/322123.322138) (main theorem, stated in the abstract and Section 1).
