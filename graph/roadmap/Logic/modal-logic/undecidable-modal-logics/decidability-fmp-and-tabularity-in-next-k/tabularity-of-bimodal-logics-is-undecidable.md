# Tabularity of finitely axiomatized normal bimodal logics is undecidable

No algorithm decides, given a bimodal formula $\chi$, whether the normal bimodal logic $\mathbf K_2 \oplus \chi$ is tabular: the set of codes of the bimodal formulas $\chi$ such that $\mathbf K_2 \oplus \chi$ is tabular is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here formulas and $\mathbf K_2 \oplus \chi$, the least normal bimodal logic containing $\chi$, are as for [normal polymodal logics](../completeness-undecidability/normal-polymodal-logic.md) in a signature of two boxes; a finite set of axioms can be joined into one formula. A normal bimodal logic is *tabular* when it is the set of bimodal formulas valid on some finite [Kripke frame for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\Box = \Box_1$ and $\blacksquare = \Box_2$ and validity as on that page, except that the set of points may be empty. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's claims beyond the statement above. Theorem 58 of Kracht and Wolter concerns finitely axiomatizable monomodal logics presented by a finite axiomatization and lists tabularity as its fourth item. In its proof they obtain the undecidability of tabularity for bimodal logics, like that of local decidability, from Theorem 55 and Proposition 57, and they note that for the logics $\Lambda(\mathfrak T)$ tabularity coincides with finite codimension (§12, p. 42). The page states the bimodal case for tabularity. In the proof of Theorem 59 they take a tabular logic $\Theta$ to be the theory $\mathsf{Th}\,\mathfrak f$ of a finite Kripke frame $\mathfrak f$ (p. 43). Their Kripke $n$-frames have an arbitrary set of points (§3.2, p. 5), and in defining simulations they keep the case of an empty frame, in which $f^w$ and $f^b$ are empty and $f^t = \{*\}$, saying that this case never causes trouble in their theorems but needs care with the notation (§8, p. 18). The page adds the formulation by one axiom and the assumptions on the variables and the coding, and it admits the empty frame, which the linked page on Kripke frames excludes.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness is undecidable for Thue processes over two letters](finiteness-is-undecidable-for-thue-processes.md)
- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [The bimodal logic of a Thue process is tabular exactly when the presented monoid is finite](logic-of-a-thue-process-tabular-iff-finite.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Theorem 58 and its proof, p. 42, and the proof of Theorem 59, p. 43.
