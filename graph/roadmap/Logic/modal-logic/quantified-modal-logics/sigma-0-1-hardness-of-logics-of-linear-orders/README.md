# Σ⁰₁-hardness of first-order modal logics of linear orders

Rybakov and Shkatov state that the first-order modal logics of the rationals and of the reals, ordered by $\leq$ or by $<$, with expanding or with constant domains, are $\Sigma^0_1$-hard already in a language with only two individual variables, one monadic letter and one proposition letter, and that the finitely axiomatizable logics $\mathbf{QS4.3}$, $\mathbf{QK4.3.D.X}$ and $\mathbf{QK4.3}$ are $\Sigma^0_1$-complete in that language.

- [The two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md)
- [The modal logic S4.3](s4-3.md)
- [The modal logic K4.3](k4-3.md)
- [The modal logic K4.3.D.X](k4-3-d-x.md)
- [Satisfiability is Π⁰₁-hard for logics between $\mathbf{L}(W, R)$ and $\mathbf{L}_c(W, R)$ of a linear order with an infinite ascending chain](satisfiability-is-pi-0-1-hard-over-linear-orders.md)
- [First-order modal logics of (ℚ, ≤), (ℚ, <), (ℝ, ≤) and (ℝ, <) are Σ⁰₁-hard with two variables, one monadic letter and one proposition letter](logics-of-the-rationals-and-the-reals-are-sigma-0-1-hard.md)
- [QS4.3 and QK4.3.D.X are Σ⁰₁-complete with two variables, one monadic letter and one proposition letter](qs4-3-and-qk4-3-d-x-are-sigma-0-1-complete.md)
- [QK4.3 is Σ⁰₁-complete with two variables, one monadic letter and one proposition letter](qk4-3-is-sigma-0-1-complete.md)

The source obtains hardness from a modification of the tiling construction used for $(\mathbb{N}, \leq)$, where the [first-order modal logics of the naturals](../first-order-modal-logic-of-omega-is-pi-1-1.md) encode the recurrent tiling problem. An infinite ascending chain of worlds suffices to represent the $\mathbb{N} \times \mathbb{N}$ grid, but without well-foundedness the recurrence condition is not enforced, so the construction encodes the ordinary tiling problem for the quadrant, which is $\Pi^0_1$-complete (Berger), for $\Pi^0_1$-hardness of satisfiability. Membership in $\Sigma^0_1$ holds because the three logics are finitely axiomatizable. For $\mathbf{QS4.3}$ and $\mathbf{QK4.3.D.X}$, the source obtains hardness from the logics of the rationals through Corsi's identities $\mathbf{QS4.3} = \mathbf{L}(\mathbb{Q}, \leq)$ and $\mathbf{QK4.3.D.X} = \mathbf{L}(\mathbb{Q}, <)$; for $\mathbf{QK4.3}$, the logic of strict linear orders, the source modifies the argument.
- [The modal successor test on natural-number columns](modal-successor-test-on-natural-number-columns.md)
- [Exact separator counts decode the monadic predicates](exact-separator-counts-decode-the-monadic-predicates.md)

## Sources

M. Rybakov and D. Shkatov, *Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages*, *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: Sections 5 and 6, pp. 19–22 (Lemma 5.1, Theorem 5.2 and Corollaries 5.3, 5.4 and 6.3), with the tiling problem of Section 3.1, p. 6. The source cites R. Berger, *The Undecidability of the Domino Problem*, Memoirs of the AMS 66, 1966, and E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Appendix A.4, for the tiling problem, and G. Corsi, *Quantified modal logics of positive rational numbers and some related systems*, *Notre Dame Journal of Formal Logic* 34(2):263–283, 1993, doi:[10.1305/ndjfl/1093634657](https://doi.org/10.1305/ndjfl/1093634657), for the identities.
