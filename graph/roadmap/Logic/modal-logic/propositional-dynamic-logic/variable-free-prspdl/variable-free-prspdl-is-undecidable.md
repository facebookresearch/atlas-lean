# The variable-free fragment of PRSPDL over ∗-separated models is undecidable

Consider [PRSPDL](../pdl-with-parallel-composition-prspdl.md) with the set $\mathit{Var} = \{p_1, p_2, \dots\}$ of propositional variables and the set $\mathit{AP} = \{a_1, a_2, \dots\}$ of atomic program terms. The page assumes that $\mathit{Var}$ and $\mathit{AP}$ are countably infinite. The page assumes that the models are $\ast$-separated in the sense of Balbiani and Tinchev, that is, that they satisfy the condition of [∗-separated PRSPDL models](star-separated-prspdl-models.md). A formula is [variable-free](../propositional-dynamic-logic-with-parallel-compos/variable-free.md) when no propositional variable occurs in it, in its program terms included, and *valid over $\ast$-separated models* when it holds at every state of every $\ast$-separated model. Formulas are identified with natural numbers through a computable coding. Then the set of variable-free formulas valid over $\ast$-separated models is not [decidable](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

Theorem 3.10 of the source (p. 10): over $\ast$-separated models, the variable-free fragment of PRSPDL is undecidable. For the source a logic in this language is its set of valid formulas (p. 4), and a variable-free fragment keeps only the formulas of the logic in which no propositional variable occurs (p. 5). The theorem comes right after Theorem 3.9, and the source credits the undecidability of satisfiability for PDL with parallel composition to its reference [2], Balbiani and Tinchev's paper (p. 3).

The source describes the models of PRSPDL with no condition on $\ast$, and then says (p. 5) that [2] calls such models $\ast$-separated, that [2] studies several logics in this language that differ in the constraints on $\ast$, and that one of them suffices for its purposes, the others being treatable in a similar way. Balbiani and Tinchev's $\ast$-separated frames satisfy the condition the page assumes (Balbiani and Tinchev, p. 19), and their hardness result, which the page's proof prerequisites include, is proved for classes of such frames (Balbiani and Tinchev, p. 28).

The source introduces a countable set $\mathit{Var} = \{p_1, p_2, \dots\}$ of propositional variables and a countable set $\mathit{AP} = \{a_1, a_2, \dots\}$ of atomic program terms (p. 3). Balbiani and Tinchev's syntax of PRSPDL takes both sets countably infinite, program variables and propositional variables alike (Balbiani and Tinchev, p. 18).

## Depends on

- [PDL with parallel composition (PRSPDL)](../pdl-with-parallel-composition-prspdl.md)
- [Variable-free formulas of PRSPDL](../propositional-dynamic-logic-with-parallel-compos/variable-free.md)
- [∗-separated PRSPDL models](star-separated-prspdl-models.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Validity of storing-free PRSPDL formulas over ∗-separated models is Π¹₁-hard](storing-free-prspdl-validity-is-pi-1-1-hard.md)
- [Halting is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- M. Rybakov and D. Shkatov, "Complexity and expressivity of propositional dynamic logics with finitely many variables", *Logic Journal of the IGPL* 26(5):539–547, 2018, doi:[10.1093/jigpal/jzy014](https://doi.org/10.1093/jigpal/jzy014); read as [arXiv:1901.06407v1](https://arxiv.org/abs/1901.06407v1), whose page numbers are used: Section 1, p. 3 (the undecidability of PRSPDL, cited from Balbiani and Tinchev), Section 2, pp. 3–5 (the languages, models and variable-free fragments), and Section 3, Theorem 3.10, p. 10.
- P. Balbiani and T. Tinchev, "Definability and computability for PRSPDL", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic* 10, College Publications, 2014, pp. 16–33, [PDF](http://www.aiml.net/volumes/volume10/Balbiani-Tinchev.pdf): Section 2.1, p. 18 (syntax), Section 2.2, p. 19 ($\ast$-separated frames), and Section 6, Proposition 6.1, p. 28.
