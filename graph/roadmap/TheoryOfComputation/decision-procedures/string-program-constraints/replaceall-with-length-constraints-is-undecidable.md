# replaceAll with length constraints is undecidable

Adding one length equation $|x| = |y|$ to straight-line replaceAll constraints with single-letter patterns and variable replacements makes satisfiability undecidable, since replaceAll then multiplies numbers written in unary; character or indexOf constraints have the same effect.

Work in the single-letter case of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md) (every pattern one letter; subjects and replacements variables or constants), and add constraints over integer variables ranging over $\mathbb{N}$:

- *integer constraints*: Boolean combinations of $a_1 t_1 + \dots + a_n t_n \le d$ with integer constants in binary, each $t_i$ an integer variable, a length $|x|$, or a letter count $|x|_a$;
- *character constraints*: Boolean combinations of atoms $x[t_1] = y[t_2]$, where $x, y$ are string variables or constant words, $t_1, t_2$ integer variables or positive constants, and $x[t]$ is the $t$-th letter of $x$ counting from $1$; an atom is false when one of its positions does not exist (the atom, not the whole formula);
- *indexOf constraints*: Boolean combinations of $t \ge \mathrm{IndexOf}(s_1, s_2)$ and $t \le \mathrm{IndexOf}(s_1, s_2)$, where $s_1, s_2$ are string variables or constant words, $t$ is an integer variable, a positive integer constant or $0$, and $\mathrm{IndexOf}(s_1, s_2)$ is the first position (from $1$) at which $s_1$ occurs in $s_2$, and $0$ if it does not occur.

Then satisfiability is undecidable for each of the following extensions:

1. with integer constraints, even if the only integer constraint is a single equation $|x| = |y|$, or a single equation $|x|_a = |y|_a$;
2. with character constraints only, or with indexOf constraints only.

The source also states undecidability with integer constraints when the straight-line part has a dependency graph of depth at most one (its Theorem 9.5); that claim is not included here, because its proof rests on a Diophantine normal form (its Theorem G.1) whose reference is unresolved in the source.

By contrast, length and letter-count constraints keep [straight-line transducer constraints](straight-line-constraints-with-length-and-character-constraints.md) decidable; there replaceAll can only have constant replacements and cannot multiply.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [Polynomial equations over the natural numbers reduce to replaceAll with one length, character or indexOf test](natural-polynomial-equations-reduce-to-replaceall-with-one-length-test.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 1 (contributions), Section 9, Definitions 9.1–9.3, Theorem 9.4, Theorem 9.5, Proposition 9.6, and Appendix G (proof of Theorem 9.4, Propositions G.2 and G.3; Theorem 9.5 and Theorem G.1 noted only).
