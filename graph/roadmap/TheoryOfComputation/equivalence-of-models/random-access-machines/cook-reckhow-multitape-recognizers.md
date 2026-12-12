# Multitape recognizers in the Cook–Reckhow simulation

The Turing machine in Cook and Reckhow's comparison has finite control and a fixed finite number of tapes. Each head moves at most one square per step; a tape has a left and a right half. For a language $A$ over a finite alphabet, recognition within time $T(n)$ means that on every word of length $n$ the machine gives the correct membership decision in at most $T(n)$ steps. The bound counts Turing-machine steps, not RAM instruction charges.

An expansion should specify the tape configurations and one-step transitions, then the recognition predicate with this step bound. The input alphabet belongs to the recognition problem; the statement is not restricted to Boolean input words.

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §1, pp. 356–357 (recognition of sets of strings), and §4, Theorem 2 and the first paragraph of its proof, pp. 361–362 (multitape model and step count).
