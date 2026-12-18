# Gabbay–Pnueli–Shelah–Stavi expressive completeness of future LTL

Over infinite words, every temporal formula with past and future modalities separates into pure past, present and pure future parts, so future-only linear temporal logic expresses every first-order property evaluated at the initial position.

**Theorem (Gabbay, Pnueli, Shelah and Stavi, 1980).** Let $\Sigma$ be a finite set of propositions, and identify an infinite word $w \in (2^\Sigma)^\omega$ with the structure $(\mathbb N, <, (P)_{P \in \Sigma})$. Consider temporal formulas built from propositions by Boolean connectives and the strict binary modalities $\mathrm U$ (until) and $\mathrm S$ (since). Call a formula *pure future* if it is a Boolean combination of formulas $\alpha\, \mathrm U\, \beta$ in which $\alpha, \beta$ contain no $\mathrm S$, *pure past* if it is a Boolean combination of formulas $\alpha\, \mathrm S\, \beta$ in which $\alpha, \beta$ contain no $\mathrm U$, and *present* if it is propositional. (i) Separation: every temporal formula is equivalent over $(\mathbb N, <)$ to a Boolean combination of pure past, present and pure future formulas. (ii) For every first-order formula $\varphi(x)$ over $<$ and $\Sigma$ with exactly one free variable $x$, there is a formula $\psi$ of future temporal logic, built with $\mathrm X$ and $\mathrm U$ only, such that for every $w$, $w \models \varphi(0)$ if and only if $w, 0 \models \psi$.

## Expansion

The separation theorem is proved by syntactic rewriting: nested occurrences of $\mathrm S$ inside $\mathrm U$ and vice versa are pulled apart by a finite set of equivalences, measured by a nesting complexity that decreases. For (ii), Kamp's theorem first translates $\varphi(x)$ into an equivalent temporal formula with $\mathrm U$ and $\mathrm S$; separating it, every pure past part is constant at position $0$ (it refers to no earlier positions), so the separated formula collapses at $0$ to a Boolean combination of present and pure future formulas, a future formula.

Key unstated prerequisites needed before this node is ready for formalization:

- Strict until and since over the natural numbers
- Rewriting rules separating nested past and future modalities
- Kamp's expressive completeness theorem as the source of the temporal translation

## Depends on

- [First-order logic of order over infinite words](../temporal-specification/first-order-logic-of-order-over-infinite-words.md)

## Proof depends on

- [Kamp's theorem](kamp-expressive-completeness-ltl.md)
- [First-order logic of order over infinite words](../temporal-specification/first-order-logic-of-order-over-infinite-words.md)

## Sources

- D. Gabbay, A. Pnueli, S. Shelah and J. Stavi, "On the temporal analysis of fairness", in *Proceedings of the 7th ACM Symposium on Principles of Programming Languages* (1980), 163–173, [doi:10.1145/567446.567462](https://doi.org/10.1145/567446.567462) (separation theorem and expressive completeness of future temporal logic).
