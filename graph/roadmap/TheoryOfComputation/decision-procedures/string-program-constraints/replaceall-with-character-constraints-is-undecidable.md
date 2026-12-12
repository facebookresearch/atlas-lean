# replaceAll with character constraints is undecidable

Satisfiability of single-letter straight-line replaceAll constraints extended with character constraints, comparisons of letters at positions held in integer variables, is undecidable.

Work in the single-letter case of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md). Integer variables range over $\mathbb{N} = \{0, 1, 2, \dots\}$, and positions of a word are counted from $1$. An *atomic character constraint* is an equation $x[t_1] = y[t_2]$, where each of $x, y$ is a string variable or a constant word, and each of $t_1, t_2$ is an integer variable or a positive integer constant; $x[t]$ is the $t$-th letter of $x$. When $x$ has no $t_1$-th letter or $y$ has no $t_2$-th letter, the atom is false, and only that atom, not the whole formula. A *character constraint* is a Boolean combination of atomic character constraints. A formula of the extension is the conjunction of a formula $\Phi$ of $\mathrm{SL}[\mathrm{replaceAll}]$ with a character constraint, and is satisfiable when words for the string variables and natural numbers for the integer variables satisfy both.

There is no algorithm that decides whether such a formula is satisfiable. In the reduction of the source, the character constraint is $z_f[n] = \sharp[1] \wedge z_g[n] = \sharp[1]$, where $z_f, z_g$ are string variables of $\Phi$, $n$ is an integer variable, and $\sharp$ is a fresh letter (written `$` in the source) distinct from $a$, so that $\sharp[1]$ is the first letter of the one-letter constant word $\sharp$.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

- [Polynomial equations reduce to replaceAll constraints with one length equation](polynomial-equations-reduce-to-replaceall-and-a-length-equation.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

The source's claims beyond the statement above (quoted with the mathematics typeset). Proposition 9.6, Section 9: "For the extension of $\mathrm{SL}[\mathrm{replaceAll}]$ with either the character constraints or the IndexOf constraints, the satisfiability problem is undecidable." Appendix G.3 gives the reduction from the formula $C_f \wedge C_g \wedge |y_f| = |y_g|$ of the proof of Theorem 9.4: "Let `$` ≠ a. Suppose `z_f = y_f ∘ $`, and `z_g = y_g ∘ $`. Then `|y_f| = |y_g|` can be captured by `z_f[n] = $[1] ∧ z_g[n] = $[1]`, where `n` is a variable of type Int." The source concludes: "Therefore, we get a reduction from Hilbert's tenth problem to the satisfiability problem for the extension of $\mathrm{SL}[\mathrm{replaceAll}]$ with character constraints." This page writes $\sharp$ for the source's letter `$`.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 1 (contributions, the bullet on character constraints), Definition 9.2, Proposition 9.6, and Appendix G.3 (Proposition G.2).
