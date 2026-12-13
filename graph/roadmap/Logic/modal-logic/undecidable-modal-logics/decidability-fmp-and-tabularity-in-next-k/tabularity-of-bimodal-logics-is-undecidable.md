# Tabularity of finitely axiomatized normal bimodal logics is undecidable

No algorithm decides, given a bimodal formula $\chi$, whether the normal bimodal logic $\mathbf K_2 \oplus \chi$ is tabular: the set of codes of the bimodal formulas $\chi$ such that $\mathbf K_2 \oplus \chi$ is tabular is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here formulas and $\mathbf K_2 \oplus \chi$, the least normal bimodal logic containing $\chi$, are as for [normal polymodal logics](../completeness-undecidability/normal-polymodal-logic.md) in a signature of two boxes; a finite set of axioms can be joined into one formula. A normal bimodal logic is *tabular* when it is the set of bimodal formulas valid on some finite [Kripke frame for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\Box = \Box_1$ and $\blacksquare = \Box_2$ and validity as on that page, except that the set of points may be empty. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states, in the proof of Theorem 58: "That they are undecidable for bimodal logic we will show now. Local decidability is undecidable by Theorem 55 and Proposition 57, likewise tabularity. For logics of the form $\Lambda(\mathfrak T)$, tabularity and finite codimension coincide." (Kracht and Wolter, p. 42), where Theorem 58 concerns properties "undecidable for finitely axiomatizable monomodal logics on the basis of a finite axiomatization" and its fourth item is "tabularity" (p. 42). The page states the bimodal case for tabularity.

For tabularity the source writes: "$\Theta$ is tabular, $\Theta = \mathsf{Th}\,\mathfrak f$ for a finite kripke frame." (p. 43). In defining simulations the source writes: "There is a small quirk concerning the possibility that $f$ is empty. In that case, $f^w$ and $f^b$ are empty as well, while $f^t = \{*\}$. This exceptional case never causes any trouble in the theorems. So it will never be excluded, although one has to take care with the notation here." (p. 18), and its kripke $n$-frames are pairs "where $f$ is a set" (p. 5). The page adds the formulation by one axiom and the assumptions on the variables and the coding, and it admits the empty frame, which the linked page on Kripke frames excludes.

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
