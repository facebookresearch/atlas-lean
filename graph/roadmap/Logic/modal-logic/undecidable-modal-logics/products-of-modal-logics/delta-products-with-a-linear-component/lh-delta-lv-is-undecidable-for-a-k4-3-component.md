# Lₕ ×δ Lᵥ is undecidable for every Kripke complete Lₕ containing K4.3 with ⟨ω, <⟩ among its frames and every Kripke complete Lᵥ with an ω-fan among its frames

Let $L_h$ be a Kripke complete unimodal logic, in the language with $\Diamond_h$, such that $L_h$ contains $\mathbf{K4.3}$ and $\langle\omega, < \rangle$ is a frame for $L_h$, and let $L_v$ be a Kripke complete unimodal logic, in the language with $\Diamond_v$, such that some $\omega$-fan is a frame for $L_v$. Then the [δ-product](../delta-products-of-modal-logics.md) $L_h \times^\delta L_v$ is undecidable: no multi-stack machine [decides](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\varphi$, whether $\varphi \in L_h \times^\delta L_v$.

Here $\mathbf{K4.3}$ is the source's name for [the unimodal logic of strict linear orders](logic-of-strict-linear-orders.md), written with $\Box_h$, $\langle\omega, < \rangle$ is the set of natural numbers with its strict order, and $L_h \times^\delta L_v$ is the set of formulas valid in every δ-product $\mathfrak F_h \times^\delta \mathfrak F_v$ of a frame $\mathfrak F_h$ for $L_h$ and a frame $\mathfrak F_v$ for $L_v$. The page assumes that the propositional variables are $P_0, P_1, \dots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "**Theorem 4.** Let $L_h$ be any Kripke complete logic such that $L_h$ contains $\mathbf{K4.3}$ and $\langle\omega, <\rangle$ is a frame for $L_h$. Let $L_v$ be any Kripke complete logic having an $\omega$-fan among its frames. Then $L_h \times^\delta L_v$ is undecidable." (p. 475), where "If this problem is (un)decidable, we simply say that ‘$L$ is (un)decidable’." (p. 462) of the problem "$L$-validity: Given a formula $\varphi$, does it belong to $L$?" (p. 462). Its proof opens "We prove Theorem 4 by reducing the ‘CM non-termination’ problem to $L_h \times^\delta L_v$-satisfiability." (p. 475) and closes "Now Theorem 4 follows from Proposition 3, Lemmas 4.3 and 4.4." (p. 480).

The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The unimodal logic of strict linear orders](logic-of-strict-linear-orders.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The non-termination problem for counter machines](../delta-products-with-a-k-component/counter-machine-non-termination.md)
- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Every frame for a Kripke complete logic containing K4.3 with ⟨ω, <⟩ among its frames is transitive and weakly connected](frames-for-k4-3-are-transitive-and-weakly-connected.md)
- [Grid generation in δ-products with a transitive and weakly connected horizontal component](grid-generation-with-a-linear-component.md)
- [A model of the linear grid and run formulas yields lossy and insertion-error runs along one instruction sequence](linear-run-emulation.md)
- [A reliable run along an instruction sequence exists if and only if lossy and insertion-error runs along it exist](../delta-products-with-a-k-component/faulty-approximation-of-reliable-runs.md)
- [An infinite reliable run gives a model of the linear grid and run formulas on the δ-product of ⟨ω, <⟩ with any ω-fan](soundness-of-the-linear-run-formula.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, pp. 460–462, δ-products of logics, $L$-validity and $L$-satisfiability; Section 6, p. 475, Theorem 4, and pp. 475–480, its proof.
