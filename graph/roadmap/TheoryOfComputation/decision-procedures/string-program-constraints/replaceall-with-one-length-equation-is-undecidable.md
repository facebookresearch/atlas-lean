# replaceAll with one length equation is undecidable

Satisfiability of single-letter straight-line replaceAll constraints extended with integer constraints is undecidable, even when the only integer constraint is one length equation $|x| = |y|$ between two string variables.

Work in the single-letter case of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md): every pattern is one letter, and subjects and replacements are variables or constant words. Integer variables range over $\mathbb{N} = \{0, 1, 2, \dots\}$. An *atomic integer constraint* is an inequality $a_1 t_1 + \dots + a_n t_n \le d$ with integer constants $a_1, \dots, a_n, d$ written in binary, where each term $t_i$ is an integer variable, a length $|x|$ of a string variable $x$, or the number $|x|_b$ of occurrences of a constant letter $b$ in a string variable $x$. An *integer constraint* is a Boolean combination of atomic integer constraints. A formula of the extension is the conjunction of a formula $\Phi$ of $\mathrm{SL}[\mathrm{replaceAll}]$ with an integer constraint $\theta$, and is satisfiable when there is an assignment of words to the string variables and of natural numbers to the integer variables that satisfies $\Phi$ and $\theta$.

There is no algorithm that decides, given a formula $\Phi$ of the single-letter case and an integer constraint $\theta$, whether $\Phi \wedge \theta$ is satisfiable. This already holds when $\theta$ is a single equation $|x| = |y|$ between two string variables of $\Phi$, that is, the conjunction of the atomic constraints $|x| - |y| \le 0$ and $|y| - |x| \le 0$.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

- [Polynomial equations reduce to replaceAll constraints with one length equation](polynomial-equations-reduce-to-replaceall-and-a-length-equation.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

The source's claims beyond the statement above. They are quoted with the mathematics typeset. Theorem 9.4, Section 9: "For the extension of $\mathrm{SL}[\mathrm{replaceAll}]$ with integer constraints, the satisfiability problem is undecidable, even if only a single integer constraint of the form $|x| = |y|$ or $|x|_a = |y|_a$ is used." The proof printed in Appendix G.1 treats the constraint $|y_f| = |y_g|$. The source says it starts from the problem of solving $f = g$ in the natural numbers (Section 9): "We will show that the extension of $\mathrm{SL}[\mathrm{replaceAll}]$ with integer constraints entails undecidability, by a reduction from (a variant of) the Hilbert's 10th problem, which is well-known to be undecidable [Matiyasevich 1993]." The source also states, as Theorem 9.5 (Section 9): "For the extension of $\mathrm{SL}[\mathrm{replaceAll}]$ with integer constraints, even if $\mathrm{SL}[\mathrm{replaceAll}]$ formulae are restricted to those whose dependency graphs are of depth at most one, the satisfiability problem is still undecidable." Its proof (Appendix G.2) is a reduction from the problem it prints as "Theorem G.1 ([?])", a reference left unresolved in the version read, so the claim is not stated here. Section 10 contrasts it with an earlier decidability result: "It was shown in [Lin and Barceló 2016] that the length constraints (in fact, letter-counting) can be added to the subclass of $\mathrm{SL}[\mathrm{replaceAll}]$ where the pattern/replacement are constants, while preserving decidability. In contrast, if we allow variables on the replacement parameters of formulas in $\mathrm{SL}[\mathrm{replaceAll}]$, we can easily encode the Hilbert's 10th problem with length (integer) constraints." The decidability side is [straight-line constraints with length and character constraints](straight-line-constraints-with-length-and-character-constraints.md).

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 1 (contributions, the bullet on the string-length constraint with a constant-letter pattern), Section 9 (Definition 9.1, Theorem 9.4 and the paragraph before it), Appendix G.1 (proof of Theorem 9.4); Theorem 9.5 and Theorem G.1 are noted only.
