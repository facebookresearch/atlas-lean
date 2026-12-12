# Undecidability of ordered matrix-exponential equations

No algorithm decides the following problem on every input: given square matrices $A_1,\ldots,A_k,C$ of a common dimension with real algebraic entries, determine whether there are nonnegative real times $t_1,\ldots,t_k$ such that

$$
\exp(A_1t_1)\cdots\exp(A_kt_k)=C.
$$

The factors occur once each in the indicated order. Both their number and the matrix dimension are part of the input; there is no assumption that the $A_i$ commute.

## Proof sketch

A polynomial with integer coefficients is first encoded as a constrained equation whose solutions correspond to the existence of a nonnegative integer zero. Eliminating its time constraints gives an ordinary matrix-exponential equation with the same answer. A decision procedure for the latter would decide Hilbert's tenth problem over the natural numbers.

## Depends on

- [The matrix-exponential problem](the-matrix-exponential-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine zero by exponential times](encoding-diophantine-zeros.md)
- [Eliminating all three classes of time constraints](eliminate-all-time-constraints.md)
- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §1.2, Definition 4; §2.6, Definition 7 and Theorem 9 (citing Yuri Matiyasevich, *Hilbert’s Tenth Problem*, MIT Press, 1993); §5.2, Theorem 15.
