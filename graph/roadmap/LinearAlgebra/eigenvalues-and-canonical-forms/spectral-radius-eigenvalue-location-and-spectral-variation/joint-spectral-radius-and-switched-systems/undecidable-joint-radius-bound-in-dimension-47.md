# Undecidability of the unit joint spectral radius bound in dimension 47

No Turing machine halts on every pair of $47\times47$ matrices $A,B$ with
nonnegative rational entries given as fractions of integers and correctly
decides on every such input whether

$$
\rho(A,B)\le1.
$$

Equality is a yes instance. This statement does not concern the decision
problem for $\rho(A,B)<1$.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Fixed-size probabilistic automaton emptiness](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/probabilistic-automata/probabilistic-automaton-emptiness-is-undecidable.md): use four letters, seven states, one accepting state and strict cut-point $1/7$.
- [Growth from a word above the cut-point](growth-from-a-cutpoint-crossing.md)
- [A uniform row-sum bound for products with a reset](row-sum-bound-between-resets.md)
- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md): pass from bounded products to the non-strict threshold.
- [The unit threshold under a cyclic shift of blocks](cyclic-block-shift-at-the-unit-threshold.md)
- [Joint spectral radius of a block upper triangular family](joint-radius-of-block-triangular-families.md)
- [Closure of decidability under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md): complement the matrix predicate $\rho(A,B)\le1$, giving $\rho(A,B)>1$.
- [Computable mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): some word exceeds $1/7$ if and only if the constructed pair satisfies $\rho(A,B)>1$.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): use the complemented predicate as the target.

## Sources

- A. A. Ahmadi and R. M. Jungers, [*Lower bounds on complexity of Lyapunov functions for switched linear systems*](https://arxiv.org/pdf/1504.03761v1), Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, read in arXiv:1504.03761v1, §4, Theorem 8, p. 14, and references 11 and 13, pp. 18–19.
- G. Rote, [*Probabilistic Finite Automaton Emptiness Is Undecidable for a Fixed Automaton*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf), MFCS 2025, LIPIcs 345, article 86, §1.1, (1), Table 1 and Theorem 1(a), pp. 86:1–86:3, and §2.9, p. 86:10, for the strict cut-point input.
- V. D. Blondel and J. N. Tsitsiklis, [*The boundedness of all products of a pair of matrices is undecidable*](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), Systems & Control Letters 41 (2000), §2, Theorem 1 and its proof, pp. 137–138, for the two matrix constructions.
- C. Heuberger, D. Krenn and T. Lechner, [*Analysis of Regular Sequences: Summatory Functions and Divide-And-Conquer Recurrences*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol302-aofa2024/LIPIcs.AofA.2024.24/LIPIcs.AofA.2024.24.pdf), AofA 2024, LIPIcs 302, proof of Theorem 5, p. 24:9, diagonal-block formula.
- V. D. Blondel and V. Canterini, [*Undecidable Problems for Probabilistic Automata of Fixed Dimension*](https://doi.org/10.1007/s00224-003-1061-2), Theory of Computing Systems 36 (2003), 231–245, cited by Ahmadi and Jungers as reference 11 for Theorem 8 (not read; unverified).
