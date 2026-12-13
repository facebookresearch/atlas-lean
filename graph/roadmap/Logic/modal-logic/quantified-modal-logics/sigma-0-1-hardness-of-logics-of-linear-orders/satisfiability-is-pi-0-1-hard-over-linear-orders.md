# Satisfiability is Π⁰₁-hard for logics between $\mathbf{L}(W, R)$ and $\mathbf{L}_c(W, R)$ of a linear order with an infinite ascending chain

Let $\langle W, < \rangle$ be a strict linear order such that $W$ contains an infinite ascending chain $w_0 < w_1 < w_2 < \cdots$ of pairwise distinct elements, let $\leq$ be the reflexive closure of $<$, and let $R$ be a binary relation on $W$ with ${<} \subseteq R \subseteq {\leq}$. Let $L$ be a normal predicate modal logic, that is, a set of formulas of the [first-order modal language](../first-order-modal-logics-of-linear-frames.md) that contains the validities of classical first-order predicate logic and every formula $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ and is closed under predicate substitution, modus ponens, generalization and necessitation, such that

$$
\mathbf{L}(W, R) \subseteq L \subseteq \mathbf{L}_c(W, R),
$$

where $\mathbf{L}(W, R)$ and $\mathbf{L}_c(W, R)$ are the [logics of the frame](../first-order-modal-logics-of-linear-frames.md) $\langle W, R \rangle$ with expanding and with constant domains. Then the set of formulas $\varphi$ of the [two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md) that are satisfiable for $L$, that is, with $\neg\varphi \notin L$, is $\Pi^0_1$-hard: every set of natural numbers in the class [$\Pi_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) is many-one reducible to it, that is, reduces to it by a total computable function. Hence the set of formulas of that language that belong to $L$ is $\Sigma^0_1$-hard: every set of natural numbers in the class [$\Sigma_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) is many-one reducible to it.

## Remarks

The source states: "Theorem 5.2 Let $\langle W, < \rangle$ be a strict linear order containing an infinite ascending chain of pairwise distinct elements of $W$. Let $\leqslant$ be the reflexive closure of $<$ and $R$ a binary relation between $<$ and $\leqslant$. Let $L$ be a logic such that $\mathbf{L}(W, R) \subseteq L \subseteq \mathbf{L}_{c} (W, R)$. Then, satisfiability for $L$ is $\Pi^0_1$-hard—hence, $L$ is $\Sigma^0_1$-hard—in languages with two individual variables, one monadic predicate letter and one proposition letter." (p. 20). Its notion of a logic is: "A normal predicate modal logic is a set of formulas containing the validities of the classical first-order predicate logic $\mathbf{QCl}$, as well as the formulas of the form $\Box (\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$, and closed under predicate substitution, modus ponens, generalisation and necessitation." (p. 4); the page reads "a logic" in this sense. The source does not define satisfiability for a logic or hardness, and refers the reader to Rogers's textbook for "the basic concepts of computability theory" (p. 1, footnote 1); the page reads satisfiability as on the linked page and hardness with many-one reductions.

## Depends on

- [First-order modal logics of single Kripke frames](../first-order-modal-logics-of-linear-frames.md)
- [The two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: Section 2, pp. 4–6 (normal predicate modal logics and the logics $\mathbf{L}(\mathfrak{C})$ and $\mathbf{L}_c(\mathfrak{C})$), and Section 5, pp. 19–20 (the $\mathbb{N} \times \mathbb{N}$ tiling problem with conditions $(T_1)$ and $(T_2)$ of Section 3.1, p. 6, Lemma 5.1 and Theorem 5.2).
