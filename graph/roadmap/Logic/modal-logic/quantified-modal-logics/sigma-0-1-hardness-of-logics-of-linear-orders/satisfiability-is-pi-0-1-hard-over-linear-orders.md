# Satisfiability is Π⁰₁-hard for logics between $\mathbf{L}(W, R)$ and $\mathbf{L}_c(W, R)$ of a linear order with an infinite ascending chain

Let $\langle W, < \rangle$ be a strict linear order with pairwise distinct elements $w_0 < w_1 < w_2 < \cdots$ of $W$, that is, an infinite ascending chain in $W$; write $\leq$ for the reflexive closure of $<$, and let $R$ be a binary relation on $W$ with ${<} \subseteq R \subseteq {\leq}$. Let $L$ be a normal predicate modal logic, that is, a set of formulas of the [first-order modal language](../first-order-modal-logics-of-linear-frames.md) that includes the validities of classical first-order predicate logic and every formula $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ and is closed under substitution for predicate letters and under the rules of modus ponens, generalization and necessitation, such that

$$
\mathbf{L}(W, R) \subseteq L \subseteq \mathbf{L}_c(W, R),
$$

where $\mathbf{L}(W, R)$ and $\mathbf{L}_c(W, R)$ are the [logics of the frame](../first-order-modal-logics-of-linear-frames.md) $\langle W, R \rangle$ with expanding and with constant domains. Rybakov and Shkatov state (Theorem 5.2, p. 20) that the set of formulas $\varphi$ of the [two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md) that are satisfiable for $L$, that is, with $\neg\varphi \notin L$, is $\Pi^0_1$-hard: every set of natural numbers in the class [$\Pi_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) is many-one reducible to it, that is, reduces to it by a total computable function; and that hence the set of formulas of that language that belong to $L$ is $\Sigma^0_1$-hard: every set of natural numbers in the class [$\Sigma_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) is many-one reducible to it. Their printed proof has a gap at the elimination of the binary letter, which the source prints only for $\langle \mathbb{N}, \leq \rangle$, in the proof of Lemma 3.2 (p. 12): that proof does not cover the element of Lemma 3.1's model that bears no tile (p. 10), and the model of Lemma 5.1 has the same element (p. 20).

## Remarks

The source's claims beyond the statement above. The source defines normal predicate modal logics in Section 2 (p. 4), and the page reads the logic $L$ of Theorem 5.2 as one of them. The source defines neither satisfiability for a logic nor hardness, and for background on computability theory it refers to Rogers's textbook (p. 1, footnote 1); the page reads satisfiability as on the linked page and hardness with many-one reductions.

## Depends on

- [First-order modal logics of single Kripke frames](../first-order-modal-logics-of-linear-frames.md)
- [The two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Computable predicates are closed under negation](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-pred-not.md)

## Expansion

- **Binary letter.** Elimination of $\lhd$ for the domain element that bears no tile in the model of Lemma 5.1.
- **Complement step.** The complement of a $\Sigma_1$ set is $\Pi_1$.

The source obtains the theorem from Lemma 5.1, which reduces the $\mathbb{N} \times \mathbb{N}$ tiling problem with conditions $(T_1)$ and $(T_2)$ to satisfiability of a formula $B$ with a binary predicate letter $\lhd$, monadic predicate letters $M$ and $P_t$ and a proposition letter $p$ (pp. 19–20), and from the eliminations of the letters of $B$ and the passage to $\Box^+$, which it prints only for $\langle \mathbb{N}, \leq \rangle$ and $\langle \mathbb{N}, R \rangle$ (Lemmas 3.2, 3.3 and 4.1, pp. 11–17) and applies to $B$ without printing them (p. 20). The step to expand is the elimination of $\lhd$, at the element of the domain that bears no tile (pp. 10, 12 and 20). A good expansion links pages for Lemma 5.1; for eliminations of the letters of $B$ whose proofs cover that element; for the passage to $\Box^+$ and to every $L$ between $\mathbf{L}(W, R)$ and $\mathbf{L}_c(W, R)$, which the source makes for $\mathbb{N}$ (p. 17); for the $\Pi^0_1$-completeness of the $\mathbb{N} \times \mathbb{N}$ tiling problem, stated through [the quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) and [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md); and for the transitivity of many-one reducibility.

Sources to check for the step: the conference version of the source (*Advances in Modal Logic* 13, 2020) states $\Sigma^1_1$-hardness of satisfiability for the logics of $\langle \mathbb{N}, < \rangle$ and $\langle \mathbb{N}, \leq \rangle$ in the fragment with two variables and two monadic letters, plus one proposition letter for $\leq$ (Theorems 3.7 and 4.5, pp. 534 and 537), with models whose domain is $\mathbb{N}$ at every world (pp. 529, 533 and 535), and states no result for other linear orders. Rybakov and Shkatov's survey of the Kripke trick proves that the logics of $\langle A, < \rangle$ and $\langle A, \leq \rangle$, for $A$ the naturals, the rationals or the reals, with expanding or with constant domains, are $\Sigma^0_1$-hard for formulas in three individual variables over two monadic predicate letters (*Studia Logica* 113, 2025, Corollary 4.6, p. 18). Their note arXiv:2307.02800v1, a preprint that outlines its proof, states that $\mathbf{QK4.3}$, $\mathbf{QS4.3}$ and $\mathbf{QK4.3.D.X}$ are $\Sigma^0_1$-complete in the restricted language of these pages (Theorem 1, p. 2).

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: Section 2, pp. 4–6 (normal predicate modal logics and the logics $\mathbf{L}(\mathfrak{C})$ and $\mathbf{L}_c(\mathfrak{C})$); Section 5, pp. 19–20 (the $\mathbb{N} \times \mathbb{N}$ tiling problem with conditions $(T_1)$ and $(T_2)$ of Section 3.1, p. 6, Lemma 5.1 and Theorem 5.2); and Sections 3 and 4, pp. 7–17 (the formula $A$, the model of Lemma 3.1, Lemmas 3.2, 3.3 and 4.1, and Theorem 4.2).
- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of the natural number line in restricted languages", in *Advances in Modal Logic* 13, College Publications, 2020, pp. 523–539, [volume PDF](http://www.aiml.net/volumes/volume13/Rybakov-Shkatov.pdf), the conference version of the source: Theorems 3.7 and 4.5, pp. 534 and 537, and the models of Lemmas 3.1, 3.6 and 4.1, pp. 529, 533 and 535.
- M. Rybakov and D. Shkatov, "Variations on the Kripke trick", *Studia Logica* 113:1–48, 2025, doi:[10.1007/s11225-023-10093-y](https://doi.org/10.1007/s11225-023-10093-y): Corollary 4.6, p. 18.
- M. Rybakov and D. Shkatov, *Algorithmic properties of QK4.3 and QS4.3*, [arXiv:2307.02800v1](https://arxiv.org/abs/2307.02800v1), 2023, a preprint whose arXiv listing connects it with the Smirnov Readings held in Moscow in 2021: Theorem 1, p. 2.
