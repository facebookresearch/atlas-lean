# The finite model property of finitely axiomatized normal bimodal logics is undecidable

No algorithm decides, given a bimodal formula $\chi$, whether the normal bimodal logic $\mathbf K_2 \oplus \chi$ has the finite model property: the set of codes of the bimodal formulas $\chi$ such that $\mathbf K_2 \oplus \chi$ has the finite model property is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here formulas and $\mathbf K_2 \oplus \chi$, the least normal bimodal logic containing $\chi$, are as for [normal polymodal logics](../completeness-undecidability/normal-polymodal-logic.md) in a signature of two boxes; a finite set of axioms can be joined into one formula. A normal bimodal logic $L$ has the *finite model property* when $L$ is the set of bimodal formulas valid on some class of finite [Kripke frames for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\Box = \Box_1$ and $\blacksquare = \Box_2$, validity being as on that page. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 58, Kracht and Wolter reduce triviality of Thue processes to the finite model property. Assuming the latter decidable, they take a Thue process $\mathfrak T$. If $\Lambda(\mathfrak T)$ lacks the finite model property, it is in any case not tabular. If it has the property, it is decidable, since besides its theorems its nontheorems are recursively enumerable too, $\Lambda(\mathfrak T)$ being finitely axiomatizable so that its finite frames can be listed. By Proposition 57, $\mathfrak T$ is trivial exactly when both $\Diamond p \leftrightarrow p$ and $\blacklozenge p \leftrightarrow p$ belong to $\Lambda(\mathfrak T)$; both questions are then decidable, so triviality would be decidable, a contradiction (§12, pp. 42–43). Theorem 58 concerns finitely axiomatizable monomodal logics presented by a finite axiomatization, and its second item is the local finite model property (p. 42). Among the properties of Theorem 54 the source lists completeness, local and global, for Kripke frames and for finite frames (§11, p. 38). In its Definition 4, a logic is complete for a class of frames when each formula $P$ not derivable from a finite set $X$ fails at a point where $X$ holds, in a model on a frame of the class that validates the logic (§3.2, p. 7). The page adds the reading of the local finite model property as validity in a class of finite Kripke frames, the formulation by one axiom, and the assumptions on the variables and the coding.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Triviality is undecidable for Thue processes over two letters](triviality-is-undecidable-for-thue-processes.md)
- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [The bimodal logic of a Thue process is tabular exactly when the presented monoid is finite](logic-of-a-thue-process-tabular-iff-finite.md)
- [The bimodal logic of a Thue process is decidable when it has the finite model property](logic-of-a-thue-process-with-fmp-is-decidable.md)
- [A Thue process is trivial exactly when its bimodal logic makes both diamonds the identity](trivial-thue-process-in-its-bimodal-logic.md)
- [Decidability transfers down Turing reducibility](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/of-turing-reducible.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §3.2, Definition 4, p. 7; §11, Theorem 54, p. 38; and §12, Theorem 58 and its proof, pp. 42–43.
