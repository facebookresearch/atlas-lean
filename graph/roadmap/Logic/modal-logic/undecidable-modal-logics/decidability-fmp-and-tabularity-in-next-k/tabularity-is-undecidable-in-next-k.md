# Tabularity of finitely axiomatized normal modal logics is undecidable

No algorithm decides, given a modal formula $\varphi$, whether the normal modal logic $\mathbf K \oplus \varphi$ is tabular: the set of formulas $\varphi$ such that $\mathbf K \oplus \varphi$ is tabular is undecidable.

Formulas are the [modal formulas](../../kripke-semantics/formula.md) over the atoms $p_0, p_1, \dots$, one for each natural number. For a formula $\varphi$, $\mathbf K \oplus \varphi$ is the least normal modal logic containing $\varphi$, closed under modus ponens, uniform substitution and necessitation: the [theorems](../../normal-modal-logics/derivable.md) of $\mathbf K \oplus \Lambda$ for $\Lambda$ the closure of $\{\varphi\}$ under [substitution](../../kripke-semantics/subst.md); that page has no substitution rule. A finite set of axioms can be joined into one formula, so the problem is that of finitely axiomatized normal modal logics given by a finite axiomatization. A normal modal logic is *tabular* when it is the set of formulas valid in some finite Kripke frame, frames and validity being those of [Kripke models](../../kripke-semantics/kripke-model.md) except that the set of worlds may be empty, as in the source; a formula is valid in a frame when it is true at every world under every valuation. The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "Theorem 58 The following properties of logics are undecidable for finitely axiomatizable monomodal logics on the basis of a finite axiomatization 1. local decidability, 2. local finite model property, 3. global finite model property, 4. tabularity, 5. being of finite codimension in $\mathcal E\mathbf K$." and its proof begins: "By the Simulation Theorem and the fact that these properties are undecidable for bimodal logics." (Kracht and Wolter, p. 42). The page states item 4; items 1 and 2 are [decidability](decidability-is-undecidable-in-next-k.md) and [the finite model property](fmp-is-undecidable-in-next-k.md). The source adds: "That tabularity is undecidable has independently been proved by Alexander Chagrov in [4]." (p. 43). For the frames it allows, it writes: "There is a small quirk concerning the possibility that $f$ is empty. In that case, $f^w$ and $f^b$ are empty as well, while $f^t = \{*\}$. This exceptional case never causes any trouble in the theorems. So it will never be excluded, although one has to take care with the notation here." (p. 18), and its frames are pairs "where $f$ is a set" (p. 5).

In its introduction the source states: "Other problems, such as the decidability of finite model property or of decidability itself have a straightforward solution in bimodal logics (using word problems). By appealing to the simulation method, the same is proved for monomodal logic." (p. 1).

Chen and Takahashi state: "Kracht and Wolter [16] proved independently that decidability, the FMP, and tabularity are undecidable in $\mathsf{NExtK}$ via the Thomason-Simulation [25, 26]." (p. 189), after "a series of works by Chagrov and his co-authors [5, 6, 10, 8, 7] introduced a general method to show the undecidability of various properties, including the FMP, first-order definability, decidability, tabularity, and the coincidence with a fixed tabular logic." (p. 189).

The page adds the formulation by one axiom and the assumptions on the variables and the coding.

## Depends on

- [Modal formulas](../../kripke-semantics/formula.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Theorems of K with extra axioms](../../normal-modal-logics/derivable.md)
- [Substitution of a formula for an atom](../../kripke-semantics/subst.md)

## Proof depends on

- [Tabularity of finitely axiomatized normal bimodal logics is undecidable](tabularity-of-bimodal-logics-is-undecidable.md)
- [The Thomason simulation transfers decidability, the finite model property and tabularity](thomason-simulation-transfers-decidability-fmp-tabularity.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §1, p. 1; §3.2, p. 5; §8, p. 18; and §12, Theorem 58 and its proof, pp. 42–43.
- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers: Section 1, p. 189, and Table 1, p. 190.
