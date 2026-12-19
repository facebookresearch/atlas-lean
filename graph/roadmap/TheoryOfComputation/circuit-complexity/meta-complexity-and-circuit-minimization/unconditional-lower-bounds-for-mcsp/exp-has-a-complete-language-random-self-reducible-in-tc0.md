# EXP has a complete language that is random-self-reducible via a TC0-computable reduction

All circuit classes here are non-uniform, as in the source: "whenever we talk about circuit classes such as $\mathrm{AC}^0$, $\mathrm{ACC}^0$, and $\mathrm{TC}^0$, we mean non-uniform circuit classes" (Section 5).

**Theorem.** [EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md) contains a complete language that is random-self-reducible via a $\mathrm{TC}^0$-computable reduction.

## Expansion

A good expansion defines random self-reducibility via a $\mathrm{TC}^0$-computable reduction and the reductions under which the language is complete (the $\mathrm{TC}^0$-computable reductions of Golovnev et al. Theorem 5.3), and derives the language by encoding an EXP-complete language with the $\mathrm{TC}^0$-computable locally list-decodable binary codes of Goldwasser, Gutfreund, Healy, Kaufman and Rothblum.

## Depends on

- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *46th International Colloquium on Automata, Languages, and Programming (ICALP 2019)*, LIPIcs 132, 66:1–66:15, https://doi.org/10.4230/LIPIcs.ICALP.2019.66: proof of Theorem 5.5, p. 66:8 ("Using $\mathrm{TC}^0$-computable locally list-decodable binary codes of [10], we get that EXP contains a complete language that is random-self-reducible via a $\mathrm{TC}^0$-computable reduction.").
- S. Goldwasser, D. Gutfreund, A. Healy, T. Kaufman and G. N. Rothblum, "Verifying and decoding in constant depth", *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC)*, 2007, 440–449, https://doi.org/10.1145/1250790.1250855; cited by Golovnev et al. as [10]; not read.
