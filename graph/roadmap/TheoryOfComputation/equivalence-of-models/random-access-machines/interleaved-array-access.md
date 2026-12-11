# Tape arrays in the RAM simulation

Cook and Reckhow's RAM simulation represents the $k$ tapes of a multitape Turing machine by $2k$ arrays: one for the left half and one for the right half of each tape, with one symbol per array entry. The finite control takes a fixed time per simulated step apart from array access. In $T(n)$ steps on an input of length $n$, a tape head reaches at most $T(n)$ squares from its starting position. With RAM cost function $l$, accessing the farthest square takes $O(l(T(n)))$ time.

The array implementation uses interleaved registers. For a program using a fixed number $q$ of arrays, entry $z\ge 0$ of array $A_i$, where $1\le i\le q$, occupies register $(q+1)z+i$. Reading that entry costs $O(l(z)+l(A_i[z]))$ and storing a value $y$ there costs $O(l(z)+l(y))$, under the paper's standing assumptions on $l$.

An expansion should separate the implementation of array reads and writes from the representation of a tape step by accesses to the two half-tapes.

## Depends on

- [Cook–Reckhow RAM programs, instruction costs, and recognition](cook-reckhow-ram-model.md)
- [Multitape recognizers in the Cook–Reckhow simulation](cook-reckhow-multitape-recognizers.md)

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §2, pp. 357–358 (array layout and access costs), and §4, proof of Theorem 2(b), p. 362 (the tape representation and access bound).
