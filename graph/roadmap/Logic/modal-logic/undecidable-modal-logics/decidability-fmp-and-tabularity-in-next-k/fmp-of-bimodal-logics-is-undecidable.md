# The finite model property of finitely axiomatized normal bimodal logics is undecidable

No algorithm decides, given a bimodal formula $\chi$, whether the normal bimodal logic $\mathbf K_2 \oplus \chi$ has the finite model property: the set of codes of the bimodal formulas $\chi$ such that $\mathbf K_2 \oplus \chi$ has the finite model property is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here formulas and $\mathbf K_2 \oplus \chi$, the least normal bimodal logic containing $\chi$, are as for [normal polymodal logics](../completeness-undecidability/normal-polymodal-logic.md) in a signature of two boxes; a finite set of axioms can be joined into one formula. A normal bimodal logic $L$ has the *finite model property* when $L$ is the set of bimodal formulas valid on some class of finite [Kripke frames for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\Box = \Box_1$ and $\blacksquare = \Box_2$, validity being as on that page. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states, in the proof of Theorem 58: "The undecidability of the finite model property is proved thus. Suppose that the finite model property is decidable. Then a decision procedure can be given that decides whether $\mathfrak T$ presents a one–element semigroup. Namely, take $\mathfrak T$. If $\Lambda(\mathfrak T)$ fails to have the finite model property, it is anyway not tabular. If $\Lambda(\mathfrak T)$ has the finite model property, however, it is decidable, because not only the theorems are recursively enumerable, but also the nontheorems. (Namely, $\Lambda(\mathfrak T)$ is finitely axiomatizable, and so the finite frames are enumerable.) Now, by Proposition 57, $\mathfrak T$ is trivial exactly when $\Diamond p \leftrightarrow p \in \Lambda(\mathfrak T)$ as well as $\blacklozenge p \leftrightarrow p \in \Lambda(\mathfrak T)$. Since both problems are decidable, it can be decided whether or not $\mathfrak T$ is trivial. Contradiction. Therefore, the finite model property is not decidable." (Kracht and Wolter, pp. 42–43), where Theorem 58 concerns properties "undecidable for finitely axiomatizable monomodal logics on the basis of a finite axiomatization" and its second item is "local finite model property" (p. 42). The page states the bimodal case for the finite model property.

The source lists among the properties of its Theorem 54 "local (global) completeness with respect to kripke frames (finite frames)" (p. 38), and defines completeness: "$\Lambda$ is called compact (complete) with respect to $\mathfrak X$ if for every (finite) set $X$ and every formula $P$, if $X \nvdash_\Lambda P$ there exists a model $\langle\mathfrak F, \beta, x\rangle$ such that $\mathfrak F \in \mathfrak X$, and $\mathfrak F \models \Lambda$ and $\langle\mathfrak F, \beta, x\rangle \models X; \neg P$." (Definition 4, p. 7). The page adds the reading of the local finite model property as validity in a class of finite Kripke frames, the formulation by one axiom, and the assumptions on the variables and the coding.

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
