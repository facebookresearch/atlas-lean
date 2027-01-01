# Essentially uninterpreted clause set

Fix a type $\sigma$ of sorts, a many-sorted first-order signature $L$ over $\sigma$ (with function symbols indexed by their argument-sort lists and result sort, and relation symbols indexed by their argument-sort lists), a family $V = (V_s)_{s \in \sigma}$ of free-variable types, and a partition $U$ specifying which function symbols and which relation symbols of $L$ are *uninterpreted* (built-in equality within each sort is always interpreted).

An *atomic formula* over $(L, V)$ is either an equality $t_1 = t_2$ between two terms of the same sort (with no bound variables) or a predicate application $r(t_1, \dots, t_n)$ to sort-matched terms. A *clause* is a finite list of signed atomic formulas (each marked positive or negative, representing a finite disjunction of literals whose free variables are implicitly universally quantified). A *site* in a clause $C$ pairs a subterm occurrence in some literal of $C$ (regardless of polarity) with its immediate parent argument position: no position for either side of a built-in equality, the $j$-th argument position of $r$ for an argument of a predicate atom $r$, and the $j$-th argument position of $f$ for an argument of a function application $f$.

A finite list $F$ of clauses over $(L, V)$ is *essentially uninterpreted* with respect to $U$ if, for every clause $C$ in $F$, every sort $s \in \sigma$, every variable $x \in V_s$, and every site at which $x$ occurs in $C$, the immediate parent of that occurrence is an argument position of an uninterpreted function or relation symbol. In particular, no variable may occur directly as a side of built-in equality or as an immediate argument of an interpreted function or relation symbol, whereas an interpreted symbol may appear higher above a variable whose immediate parent is uninterpreted.

If $F$ is empty, or if every clause in $F$ is empty or ground (contains no variables), the condition holds vacuously (vacuity applies per clause: an empty or ground clause imposes no constraint on itself, but does not waive the requirement for variables occurring in other clauses of $F$). The definition depends only on the signature $L$ and the uninterpreted-symbol predicate $U$, rather than on a background theory $T$ directly.

## Remarks

The source's claims beyond the statement above. Ge and de Moura (Section 3, Example 1, p. 4 of the authors' copy) give $f(g(x_1) + a) \le h(x_1) \vee p(f(x_1) + b, x_2)$ as an essentially uninterpreted clause when $+$ and $\le$ are interpreted by arithmetic and $a, b, f, g, h, p$ are uninterpreted.

## Related topics

- [Set-constraint system for a clause set](set-constraint-system.md)
- [Relevant domains of a clause set](relevant-domains.md)
- [Ground instantiation of a clause set](ground-instantiation.md)
- [Finite essentially uninterpreted fragment](finite-essentially-uninterpreted-fragment.md)

## Sources

- [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo Theories* (authors' copy, Section 3, definition of essentially uninterpreted formulas and Example 1, p. 4; Section 4.1, p. 10, for the many-sorted setting)][ge2009complete]. Representing clauses as finite lists over a many-sorted signature with an explicit uninterpreted-symbol partition is a convention of the formalization.

[ge2009complete]: https://leodemoura.github.io/files/ci.pdf
