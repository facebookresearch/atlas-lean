# QS4.3 and QK4.3.D.X are Σ⁰₁-complete with two variables, one monadic letter and one proposition letter

Let $\mathbf{QS4.3}$ and $\mathbf{QK4.3.D.X}$ be the [quantified modal logics](../quantified-modal-logic-ql.md) of the propositional modal logics [S4.3](s4-3.md) and [K4.3.D.X](k4-3-d-x.md): for a propositional modal logic $L$, $\mathbf{Q}L$ is the least normal predicate modal logic containing the validities of classical first-order predicate logic and the formulas of $L$. Rybakov and Shkatov state (Corollary 5.4, p. 21) that, for each of $\mathbf{QS4.3}$ and $\mathbf{QK4.3.D.X}$, the set of formulas of the [two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md) that belong to it is $\Sigma^0_1$-complete: that it is in the class [$\Sigma_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md), and that every set of natural numbers in $\Sigma_1$ is many-one reducible to it by a total computable function; since $\Sigma_1$ is the class of [recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md), the statement says that this set is [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md). In the source the corollary follows from Theorem 5.2, through Corollary 5.3 and the identities $\mathbf{QS4.3} = \mathbf{L}(\mathbb{Q}, \leq)$ and $\mathbf{QK4.3.D.X} = \mathbf{L}(\mathbb{Q}, <)$ that it credits to Corsi (p. 21); the printed proof of Theorem 5.2 has a gap at the elimination of the binary letter (proof of Lemma 3.2, p. 12), for the element of Lemma 3.1's model that bears no tile (p. 10).

## Remarks

The source's claims beyond the statement above. The source infers that $\mathbf{L}(\mathbb{Q}, \leq)$ and $\mathbf{L}(\mathbb{Q}, <)$ are $\Sigma^0_1$-complete in the same restricted language (p. 21). This rests on the identities $\mathbf{QS4.3} = \mathbf{L}(\mathbb{Q}, \leq)$ and $\mathbf{QK4.3.D.X} = \mathbf{L}(\mathbb{Q}, <)$, which it calls well known and credits to G. Corsi, *Notre Dame Journal of Formal Logic* 34(2):263–283, 1993 (p. 21). The page reads hardness with many-one reductions, as for [Theorem 5.2](satisfiability-is-pi-0-1-hard-over-linear-orders.md).

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](../quantified-modal-logic-ql.md)
- [The modal logic S4.3](s4-3.md)
- [The modal logic K4.3.D.X](k4-3-d-x.md)
- [The two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Recursively enumerable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md), for membership predicates on formula codes.

## Proof depends on

- [First-order modal logics of (ℚ, ≤), (ℚ, <), (ℝ, ≤) and (ℝ, <) are Σ⁰₁-hard with two variables, one monadic letter and one proposition letter](logics-of-the-rationals-and-the-reals-are-sigma-0-1-hard.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Recursive enumerability under pointwise equivalence](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursive-enumerability-under-pointwise-equivalence.md), for the $\Sigma_1$ membership transfer in the remarks, conditional on the two logic identities.

## Expansion

The source obtains the corollary in three steps (p. 21): Corollary 5.3, for $\mathbf{L}(\mathbb{Q}, \leq)$ and $\mathbf{L}(\mathbb{Q}, <)$, which rests on Theorem 5.2 and its gap; the identities $\mathbf{QS4.3} = \mathbf{L}(\mathbb{Q}, \leq)$ and $\mathbf{QK4.3.D.X} = \mathbf{L}(\mathbb{Q}, <)$, which it calls well known and attributes to Corsi; and the finite axiomatizability of the two logics, from which it concludes that they are recursively enumerable and so in $\Sigma^0_1$. Two of these steps have no page: the identities, and the recursive enumerability of finitely axiomatizable predicate modal logics, which with [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md) gives membership in $\Sigma_1$. A good expansion links pages for both.

Sources to check for the two steps: Corsi's paper, whose abstract says that the Kripke models with nested domains over the positive rationals, ordered by $<$ and by $\leq$ respectively, determine $\mathbf{QK4.3.D.X}$ and $\mathbf{QS4.3}$ (p. 263), and whose Theorem 4.3 gives, for every set of formulas consistent with either logic, a model of that kind that satisfies it (p. 276); and footnote 7 of Rybakov and Shkatov's survey of the Kripke trick, which restates the identities for expanding domains and cites Corsi, writing KS4.3.D.X for QK4.3.D.X (*Studia Logica* 113, 2025, p. 18).

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: Section 5, p. 21 ($\mathbf{Q}L$, the finite axiomatizability of $\mathbf{QS4.3}$ and $\mathbf{QK4.3.D.X}$, the identities attributed to Corsi, and Corollary 5.4).
- G. Corsi, "Quantified modal logics of positive rational numbers and some related systems", *Notre Dame Journal of Formal Logic* 34(2):263–283, 1993, doi:[10.1305/ndjfl/1093634657](https://doi.org/10.1305/ndjfl/1093634657): the abstract, p. 263, and Theorem 4.3, p. 276.
- M. Rybakov and D. Shkatov, "Variations on the Kripke trick", *Studia Logica* 113:1–48, 2025, doi:[10.1007/s11225-023-10093-y](https://doi.org/10.1007/s11225-023-10093-y): footnote 7, p. 18.
