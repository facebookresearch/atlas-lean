# replaceAll with IndexOf constraints is undecidable

Satisfiability of single-letter straight-line replaceAll constraints extended with IndexOf constraints, bounds on the first position at which one string occurs in another, is undecidable.

Work in the single-letter case of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md). Integer variables range over $\mathbb{N} = \{0, 1, 2, \dots\}$, and positions of a word are counted from $1$. An *atomic IndexOf constraint* is $t \ge \mathrm{IndexOf}(s_1, s_2)$ or $t \le \mathrm{IndexOf}(s_1, s_2)$, where each of $s_1, s_2$ is a string variable or a constant word, and $t$ is an integer variable, a positive integer constant, or $0$. Here $\mathrm{IndexOf}(s_1, s_2)$ is the first position of $s_2$ at which $s_1$ occurs, and $0$ stands for "no occurrence of $s_1$ in $s_2$". An *IndexOf constraint* is a Boolean combination of atomic IndexOf constraints. A formula of the extension is the conjunction of a formula $\Phi$ of $\mathrm{SL}[\mathrm{replaceAll}]$ with an IndexOf constraint, and is satisfiable when words for the string variables and natural numbers for the integer variables satisfy both.

There is no algorithm that decides whether such a formula is satisfiable. In the reduction of the source, the IndexOf constraint is $1 = \mathrm{IndexOf}(y_f, y_g) \wedge 1 = \mathrm{IndexOf}(y_g, y_f)$ for two string variables $y_f, y_g$ of $\Phi$ that take words over the one-letter alphabet $\{a\}$, each equation $1 = \mathrm{IndexOf}(s_1, s_2)$ being the conjunction of the atoms with $1 \ge \mathrm{IndexOf}(s_1, s_2)$ and $1 \le \mathrm{IndexOf}(s_1, s_2)$.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

- [Polynomial equations reduce to replaceAll constraints with one length equation](polynomial-equations-reduce-to-replaceall-and-a-length-equation.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

The source's claims beyond the statement above (quoted with the mathematics typeset). Proposition 9.6, Section 9: "For the extension of $\mathrm{SL}[\mathrm{replaceAll}]$ with either the character constraints or the IndexOf constraints, the satisfiability problem is undecidable." The reduction, Appendix G.4: "For any two string variables $x, y$ over a unary alphabet, $1 = \mathrm{IndexOf}(x, y)$ iff $x$ is a prefix of $y$. Therefore, $|x| = |y|$ iff $1 = \mathrm{IndexOf}(x, y) \wedge 1 = \mathrm{IndexOf}(y, x)$. This implies that in the proof of Theorem 9.4, we can replace $|y_f| = |y_g|$ with $1 = \mathrm{IndexOf}(y_f, y_g) \wedge 1 = \mathrm{IndexOf}(y_g, y_f)$ and get a reduction from Hilbert's tenth problem to the satisfiability problem for the extension of $\mathrm{SL}[\mathrm{replaceAll}]$ with the IndexOf constraints." The source does not say what $\mathrm{IndexOf}(s_1, s_2)$ is when $s_1$ is the empty word; Definition 9.3 gives only the first-occurrence reading above.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 1 (contributions, the bullet on IndexOf constraints), Definition 9.3, Proposition 9.6, and Appendix G.4 (Proposition G.3).
