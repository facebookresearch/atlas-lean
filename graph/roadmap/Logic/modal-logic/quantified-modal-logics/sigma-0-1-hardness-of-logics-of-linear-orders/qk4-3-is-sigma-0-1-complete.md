# QK4.3 is Σ⁰₁-complete with two variables, one monadic letter and one proposition letter

Let $\mathbf{QK4.3}$ be the [quantified modal logic](../quantified-modal-logic-ql.md) of the propositional modal logic [K4.3](k4-3.md), the least normal predicate modal logic containing the validities of classical first-order predicate logic and the formulas of $\mathbf{K4.3}$. The set of formulas of the [two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md) that belong to $\mathbf{QK4.3}$ is $\Sigma^0_1$-complete: it is in the class [$\Sigma_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md), and every set of natural numbers in $\Sigma_1$ is many-one reducible to it by a total computable function; since $\Sigma_1$ is the class of [recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md), this says that it is [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-complete.md).

## Remarks

The source states: "Corollary 6.3 The logic $\mathbf{QK4.3}$ is $\Sigma^0_1$-complete in languages with two individual variables, one monadic predicate letter and one proposition letter." (p. 22). It defines $\mathbf{Q}L$ as "the minimal predicate modal logic containing $\mathbf{QCl} \cup L$" (p. 21). The page reads hardness with many-one reductions, as for [Theorem 5.2](satisfiability-is-pi-0-1-hard-over-linear-orders.md).

The source's claims beyond the statement above. It introduces the result as "a slight modification of the argument of Section 5 gives us the following result on $\mathbf{QK4.3}$, the logic of strict linear orders" (p. 22), attributing the last description to G. Corsi, *Notre Dame Journal of Formal Logic* 34(2):263–283, 1993.

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](../quantified-modal-logic-ql.md)
- [The modal logic K4.3](k4-3.md)
- [The two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: Section 6, p. 22 ($\mathbf{K4.3}$, the finite axiomatizability of $\mathbf{QK4.3}$, and Corollary 6.3 with its proof), and Section 5, p. 21 ($\mathbf{Q}L$).
