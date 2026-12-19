# Simulating RAM instructions by passes over a register table

In Cook and Reckhow's simulation, one work tape of the multitape Turing machine records the registers that the simulated RAM program has stored into so far. Each entry contains an address and its current contents, both written in binary. The entries are separated by markers and sorted in increasing order of address. With the help of other work tapes, the machine simulates each RAM instruction in a fixed number of passes over the table, independent of the input length.

An expansion should give the work-tape encoding and the simulation of the individual instructions with this bound on the number of passes.

## Depends on

- [Cook–Reckhow RAM programs, instruction costs, and recognition](cook-reckhow-ram-model.md)
- [Multitape recognizers in the Cook–Reckhow simulation](cook-reckhow-multitape-recognizers.md)

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §4, proof of Theorem 2(a), p. 362 (work-tape format and the paragraph following the proof of the lemma).
