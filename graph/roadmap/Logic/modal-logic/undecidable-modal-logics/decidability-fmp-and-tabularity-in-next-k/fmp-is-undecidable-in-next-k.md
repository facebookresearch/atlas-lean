# The finite model property of finitely axiomatized normal modal logics is undecidable

No algorithm decides, given a modal formula $\varphi$, whether the normal modal logic $\mathbf K \oplus \varphi$ has the finite model property: the set of formulas $\varphi$ such that $\mathbf K \oplus \varphi$ has the finite model property is undecidable.

Formulas are the [modal formulas](../../kripke-semantics/formula.md) over the atoms $p_0, p_1, \dots$, one for each natural number. For a formula $\varphi$, $\mathbf K \oplus \varphi$ is the least normal modal logic containing $\varphi$, closed under modus ponens, uniform substitution and necessitation: the [theorems](../../normal-modal-logics/derivable.md) of $\mathbf K \oplus \Lambda$ for $\Lambda$ the closure of $\{\varphi\}$ under [substitution](../../kripke-semantics/subst.md); that page has no substitution rule. A finite set of axioms can be joined into one formula, so the problem is that of finitely axiomatized normal modal logics given by a finite axiomatization. A normal modal logic $L$ has the *finite model property* when $L$ is the set of formulas valid in some class of finite Kripke frames, frames and validity being those of [Kripke models](../../kripke-semantics/kripke-model.md): a formula is valid in a frame when it is true at every world under every valuation. The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Kracht and Wolter's Theorem 58 names five properties that no algorithm decides for a finitely axiomatizable monomodal logic presented by a finite axiomatization: local decidability, the local and the global finite model property, tabularity, and finite codimension in $\mathcal E\mathbf K$ (§12, p. 42). The page states item 2, the local finite model property, read as validity in a class of finite Kripke frames; items 1 and 4 are [decidability](decidability-is-undecidable-in-next-k.md) and [tabularity](tabularity-is-undecidable-in-next-k.md). Its proof obtains these results from the Simulation Theorem together with their bimodal counterparts (p. 42). The introduction says that word problems settle the undecidability of decidability and of the finite model property quickly for bimodal logics, and that the simulation method carries these results over to monomodal logics (§1, p. 1). Chen and Takahashi report that Chagrov and his coauthors developed, over several papers, a general method for proving properties undecidable, which covers among others the finite model property, decidability, tabularity, first-order definability and coincidence with a given tabular logic, and that Kracht and Wolter reached the undecidability of decidability, the finite model property and tabularity in $\mathsf{NExtK}$ independently, through the Thomason simulation (Section 1, p. 189). The page adds the reading of the local finite model property, the formulation by one axiom, and the assumptions on the variables and the coding.

## Depends on

- [Modal formulas](../../kripke-semantics/formula.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Theorems of K with extra axioms](../../normal-modal-logics/derivable.md)
- [Substitution of a formula for an atom](../../kripke-semantics/subst.md)

## Proof depends on

- [The finite model property of finitely axiomatized normal bimodal logics is undecidable](fmp-of-bimodal-logics-is-undecidable.md)
- [The Thomason simulation transfers decidability, the finite model property and tabularity](thomason-simulation-transfers-decidability-fmp-tabularity.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §1, p. 1, and §12, Theorem 58 and its proof, pp. 42–43.
- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers: Section 1, p. 189, and Table 1, p. 190.
