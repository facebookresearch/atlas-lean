# Polynomial equations reduce to replaceAll constraints with one length equation

Given two polynomials $f, g$ in $x_1, \dots, x_n$ with positive coefficients, one constructs two single-letter straight-line replaceAll formulas, over the one-letter alphabet $\{a\}$ plus fresh letters, that share only the source variables $x_1, \dots, x_n$, such that $f = g$ has a solution in the natural numbers exactly when the two formulas together with the length equation $|y_f| = |y_g|$ on their output variables are satisfiable.

Work in the single-letter case of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md), with the concatenation conjuncts allowed by its definition and eliminated as it describes. Let $f, g$ be polynomials in $x_1, \dots, x_n$ with positive coefficients, and let $\mathbb{N} = \{0, 1, 2, \dots\}$. The construction yields formulas $C_f'$ and $C_g'$ of $\mathrm{SL}[\mathrm{replaceAll}]$ over the alphabet $\{a\}$ together with the fresh letters that the elimination of concatenation adds, such that:

- $C_f'$ and $C_g'$ share only the source variables $x_1, \dots, x_n$, each constrained to $a^*$, so that $C_f' \wedge C_g'$ is again a formula of $\mathrm{SL}[\mathrm{replaceAll}]$;
- $y_f$ is a variable of $C_f'$ and $y_g$ a variable of $C_g'$, both constrained to $a^*$;
- $f(x_1, \dots, x_n) = g(x_1, \dots, x_n)$ has a solution $(x_1, \dots, x_n) \in \mathbb{N}^n$ if and only if there is an assignment of words to the variables that satisfies $C_f' \wedge C_g'$ and gives $y_f$ and $y_g$ words of the same length.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. On how the formulas are built (quoted with the mathematics typeset), Section 9: "We can use the length of string variables over a unary alphabet $\{a\}$ to represent integer variables, addition can be performed with concatenation, and multiplication of $x$ and $y$ with $\mathrm{replaceAll}(x, a, y)$." The proof, Appendix G.1: "The natural numbers are represented by the strings over the alphabet $\{a\}$. A string variable is introduced for each subexpression of $f(x_1, \dots, x_n)$. The numerical addition operator + is simulated by the string operation $\circ$ and the multiplication operator $*$ is simulated by replaceAll." The source carries this out for one example, $f(x_1, x_2) = x_1^2 + 2x_1x_2 + 5$, and states of the general construction: "Since it is easy to figure out how the simulation proceeds, we will only use an example to illustrate it and omit the details here." The source's coefficients are described only as positive (Section 9: "where $f$ and $g$ are polynomials with positive coefficients"). The source prints the construction for this example only.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 9 (the paragraph after Definition 9.3), Proposition 3.6, and Appendix G.1 (the proof of Theorem 9.4: the simulation of polynomials, the formulas $C_f'$ and $C_g'$ obtained by Proposition 3.6, and the final equivalence).
