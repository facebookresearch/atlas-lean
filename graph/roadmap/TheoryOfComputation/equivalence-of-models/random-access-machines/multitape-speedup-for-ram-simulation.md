# Linear speedup in the Cook–Reckhow simulation

The last step of Theorem 2(a) uses linear speedup for multitape Turing machines. For the logarithmic-cost simulation the bound before speedup is $O(T(n)^2)$; for the constant-cost simulation it is $O(T(n)^3)$. Here $n$ is input length and $T(n)>n$ is the original RAM time bound. Cook and Reckhow invoke speedup, noting that $T(n)^2>n$, to obtain $T(n)^2$ and $T(n)^3$ steps, respectively, for machines recognizing the same language.

The proof obligation is to supply the multitape speedup result in the form used for these two bounds. It is not a change in the cost assigned to a RAM instruction.

## Depends on

- [Multitape recognizers in the Cook–Reckhow simulation](cook-reckhow-multitape-recognizers.md)
- [Cook–Reckhow RAM programs, instruction costs, and recognition](cook-reckhow-ram-model.md)

## Proof depends on

- [Simulating RAM instructions by passes over a register table](register-table-simulation.md)
- [Space occupied by the RAM register table](register-table-space.md)

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §4, final paragraph of the proof of Theorem 2(a), pp. 362–363.
