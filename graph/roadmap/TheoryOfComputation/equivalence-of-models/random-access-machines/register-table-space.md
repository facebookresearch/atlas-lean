# Space occupied by the RAM register table

Let $P$ be a fixed Cook–Reckhow RAM recognizing a language over a finite alphabet within time $T(n)>n$, where $n$ is the input length. On the simulating Turing machine's work tape, the registers written so far are listed in increasing address order, with their addresses and current contents in binary. Throughout the computation, the nonblank portion of **this tape** occupies $O(T(n))$ squares if the RAM cost function is logarithmic, and $O(T(n)^2)$ squares if it is identically constant.

## Depends on

- [Cook–Reckhow RAM programs, instruction costs, and recognition](cook-reckhow-ram-model.md)
- [The register table used in the multitape simulation](register-table-simulation.md)

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §4, the lemma in the proof of Theorem 2(a), p. 362.
