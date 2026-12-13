# Satisfiability of Word Equations with Linear Length Constraints

Is it decidable whether a word equation, together with linear arithmetic constraints on the lengths of its variables, has a solution? Word equations alone are decidable by Makanin's theorem, but for the extension by length constraints neither a decision procedure nor an undecidability proof is known.

Let $A$ be a finite alphabet of constants with $|A| \ge 2$ and $X$ a finite set of variables disjoint from $A$. A word equation is a pair $\alpha = \beta$ of words $\alpha, \beta \in (A \cup X)^*$; a solution is a map $\sigma : X \to A^*$, extended to $(A \cup X)^*$ as the monoid morphism fixing every constant, with $\sigma(\alpha) = \sigma(\beta)$. Variables may take the empty word. A linear length constraint is a quantifier-free Boolean combination of atoms $c_0 + \sum_{x \in X} c_x |x| \le 0$ with integer coefficients, satisfied by $\sigma$ when it holds with each $|x|$ read as the length $|\sigma(x)|$.

**Question.** Is there an algorithm that, given $A$, $X$, a word equation $\alpha = \beta$ and a linear length constraint $\varphi$, decides whether some $\sigma$ solves $\alpha = \beta$ and satisfies $\varphi$?

Over a one-letter alphabet a word is determined by its length, an equation becomes a linear equation between lengths, and the problem is decidable by Presburger arithmetic; this is why the question assumes $|A| \ge 2$. Systems of equations reduce to a single equation, so the question covers finite conjunctions of word equations.

## Depends on

- [Word equations with length and regular constraints](../../word-equations-with-length/length-and-regular-constraints.md)

## Proof depends on

- [Quadratic word equations in at most two unknowns with Presburger length constraints are decidable](../../word-equation-algorithms/satisfiability/quadratic-two-unknowns-presburger-length-satisfiability-is-decidable.md)
- [Regular-ordered equations with length constraints are decidable](../../word-equations-with-length/regular-ordered-with-length-is-decidable.md)
- [One-terminal word equations with length constraints are NP-complete](../../word-equations-with-length/one-terminal-equations-with-length-np.md)

## What would settle it

A positive answer is a decision procedure for all word equations with linear length constraints over alphabets with at least two letters. A negative answer is a reduction from an undecidable problem, for instance a reduction from Hilbert's tenth problem along the route Matiyasevich proposed. Decision procedures for restricted classes, such as quadratic or regular-ordered equations, and undecidability for richer constraints, such as letter-counting constraints, do not settle it.

## Status

As of 2026-12-12, the cited sources state the decidability of word equations with length constraints as a well-known open problem in the versions cited; this page does not certify its present status. Decidability is known for restricted classes, including quadratic equations with at most two unknowns and regular-ordered equations, while adding constraints that count individual letters makes the problem undecidable.

## Sources

- A. W. Lin and R. Majumdar, "Quadratic word equations with length constraints, counter systems, and Presburger arithmetic with divisibility", *Logical Methods in Computer Science* 17(4), 2021, read as the accepted version arXiv:2007.15478v6, Section 1.
- J. D. Day, V. Ganesh, P. He, F. Manea and D. Nowotka, "The satisfiability of word equations: decidable and undecidable theories", *Reachability Problems (RP 2018)*, LNCS 11123, Springer, 2018, doi:10.1007/978-3-030-00250-3_2.
- L. Ciobanu, "Word equations, constraints, and formal languages", *Developments in Language Theory (DLT 2024)*, LNCS 14791, Springer, 2024, doi:10.1007/978-3-031-66159-4_1, read as arXiv:2406.02160v1, Section 2.
