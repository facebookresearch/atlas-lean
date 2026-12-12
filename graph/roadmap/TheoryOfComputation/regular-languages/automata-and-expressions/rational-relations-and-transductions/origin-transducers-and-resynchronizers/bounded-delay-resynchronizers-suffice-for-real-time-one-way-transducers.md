# Bounded-delay resynchronizers suffice for real-time one-way transducers

Let $T_1,T_2$ be real-time one-way transducers. A synchronized word interleaves an input word with the output blocks produced while its letters are read. For two synchronized words with the same input and output projections, their *lag* is the maximum, over the prefixes through corresponding input positions, of the length of the reduced free-group difference between their output prefixes. For $d\in\mathbb N$, the $d$-delay resynchronizer $D_d$ relates the pairs whose lag is at most $d$.

Given a rational resynchronizer $R$ such that $T_1\subseteq_o R(T_2)$, one can compute from $T_1,T_2$ and $R$ a number $d\in\mathbb N$ such that $T_1\subseteq_o D_d(T_2)$.

## Depends on

- [Real-time one-way transducers and rational resynchronizers](real-time-one-way-transducers-and-rational-resynchronizers.md)
- [Recursive functions are the Turing-computable functions](../../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/turing-recursive-equiv.md)

## Proof depends on

None.

## Remarks

For every fixed $d$, the $d$-delay resynchronizer is rational (Filiot–Jecker–Löding–Winter, Proposition 8). This is separate from the bounded-delay sufficiency theorem.

## Sources

- E. Filiot, I. Jecker, C. Löding and S. Winter, “On Equivalence and Uniformisation Problems for Finite Transducers”, in *43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016)*, LIPIcs 55, paper 125, pp. 125:1–125:14, 2016, doi:[10.4230/LIPIcs.ICALP.2016.125](https://doi.org/10.4230/LIPIcs.ICALP.2016.125): Section 3, pp. 125:8–125:10, for lag and $D_d$; Proposition 8 for rationality; Theorem 11 for the computable bound.
- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): Theorem 8, restating the result for origin containment.
