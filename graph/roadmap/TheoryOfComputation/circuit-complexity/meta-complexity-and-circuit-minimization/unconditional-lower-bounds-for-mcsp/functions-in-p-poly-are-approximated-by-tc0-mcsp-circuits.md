# Functions in P/poly are approximated by polynomial-size TC0 circuits with MCSP oracle gates

All circuit classes here are non-uniform, as in the source: "whenever we talk about circuit classes such as $\mathrm{AC}^0$, $\mathrm{ACC}^0$, and $\mathrm{TC}^0$, we mean non-uniform circuit classes" (Section 5).

**Theorem (Carmosino–Impagliazzo–Kabanets–Kolokolova).** Every function $f \in$ [P/poly](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md) has a non-uniform $(\mathrm{TC}^0)^{\mathrm{MCSP}}$ circuit of polynomial size that agrees with $f$ on all but an inverse polynomial fraction of inputs.

## Expansion

A good expansion fixes the quantifiers (for every polynomial bound on the error fraction, a polynomial bound on the size), defines $\mathrm{TC}^0$ circuits with [MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md) oracle gates, and proves the statement from the learning algorithm of Carmosino, Impagliazzo, Kabanets and Kolokolova.

## Depends on

- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *46th International Colloquium on Automata, Languages, and Programming (ICALP 2019)*, LIPIcs 132, 66:1–66:15, https://doi.org/10.4230/LIPIcs.ICALP.2019.66: proof sketch of Theorem 5.3, p. 66:8 ("It follows from [7] that any function $f \in \mathrm{P/poly}$ has a non-uniform $(\mathrm{TC}^0)^{\mathrm{MCSP}}$ circuit $C$ of polynomial size that agrees with $f$ on all but an inverse polynomial fraction of inputs.").
- M. L. Carmosino, R. Impagliazzo, V. Kabanets and A. Kolokolova, "Learning algorithms from natural proofs", *31st Conference on Computational Complexity (CCC 2016)*, LIPIcs 50, 10:1–10:24, https://doi.org/10.4230/LIPIcs.CCC.2016.10; cited by Golovnev et al. as [7]; not read.
