# Lₕ ×δ Lᵥ is undecidable for every Kripke complete Lₕ containing K4.3 with ⟨ω, <⟩ among its frames and every Kripke complete Lᵥ with an ω-fan among its frames

Suppose that $L_h$ is a Kripke complete unimodal logic, written with $\Diamond_h$, that contains $\mathbf{K4.3}$ and for which $\langle\omega, < \rangle$ is a frame, and that $L_v$ is a Kripke complete unimodal logic, written with $\Diamond_v$, for which some $\omega$-fan is a frame. Then the [δ-product](../delta-products-of-modal-logics.md) $L_h \times^\delta L_v$ is undecidable: no multi-stack machine [decides](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\varphi$, whether $\varphi \in L_h \times^\delta L_v$.

Here $\mathbf{K4.3}$ is the source's name for [the unimodal logic of strict linear orders](logic-of-strict-linear-orders.md), written with $\Box_h$, $\langle\omega, < \rangle$ is the set of natural numbers with its strict order, and $L_h \times^\delta L_v$ is the set of formulas valid in every δ-product $\mathfrak F_h \times^\delta \mathfrak F_v$ of a frame $\mathfrak F_h$ for $L_h$ and a frame $\mathfrak F_v$ for $L_v$. The page assumes that the propositional variables are $P_0, P_1, \dots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states the theorem as Theorem 4 (p. 475), and it calls a logic $L$ undecidable when no algorithm decides, for a given formula, whether the formula belongs to $L$ (p. 462). Its proof reduces CM non-termination to $L_h \times^\delta L_v$-satisfiability (p. 475) and ends by deriving the theorem from Proposition 3 and Lemmas 4.3 and 4.4 (p. 480).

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

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, pp. 460–462, δ-products of logics, $L$-validity and $L$-satisfiability; Section 6, p. 475, Theorem 4, and pp. 475–480, its proof.
