# Cubic-time multitape simulation of a constant-cost RAM

Let $A$ be a language over a finite alphabet. Suppose a fixed-program Cook–Reckhow RAM whose cost function $l$ is identically constant recognizes $A$ within time $T(n)$, where $T(n)>n$ for every input length $n$. Then some multitape Turing machine recognizes $A$ within $T(n)^3$ steps.

## Depends on

- [Cook–Reckhow RAM programs, instruction costs, and recognition](cook-reckhow-ram-model.md)
- [Multitape recognizers in the Cook–Reckhow simulation](cook-reckhow-multitape-recognizers.md)

## Proof depends on

- [Simulating RAM instructions by passes over a register table](register-table-simulation.md)
- [Space occupied by the RAM register table](register-table-space.md) (constant-cost case)
- [Linear speedup in the Cook–Reckhow simulation](multitape-speedup-for-ram-simulation.md)

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §4, Theorem 2(a)(ii), p. 361; proof, pp. 362–363.
