# The bimodal logic of a Thue process is decidable when it has the finite model property

There is an algorithm that, given a Thue process $\mathfrak T$ over $A = \{w, b\}$ whose [bimodal logic](bimodal-logic-of-a-thue-process.md) $\Lambda(\mathfrak T)$ has the finite model property, and given a bimodal formula $\varphi$, decides whether $\varphi \in \Lambda(\mathfrak T)$. In particular, $\Lambda(\mathfrak T)$ is decidable whenever it has the finite model property.

Here a normal bimodal logic $L$ has the *finite model property* when $L$ is the set of bimodal formulas valid on some class of finite [Kripke frames for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\Box = \Box_1$ and $\blacksquare = \Box_2$, validity being as on that page. Decidability is by [multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that bimodal formulas and Thue processes are coded by natural numbers through codings computable in both directions: the code of an object is computable from the object, and from a number one can compute whether it is a code and, if it is, the object it codes.

## Remarks

The source states: "If $\Lambda(\mathfrak T)$ has the finite model property, however, it is decidable, because not only the theorems are recursively enumerable, but also the nontheorems. (Namely, $\Lambda(\mathfrak T)$ is finitely axiomatizable, and so the finite frames are enumerable.)" (Kracht and Wolter, proof of Theorem 58, p. 43).

Zakharyaschev, Wolter and Chagrov state Harrop's theorem that every finitely axiomatizable logic with the finite model property is decidable, and explain its procedure: no bound on the size of refuting frames is needed, because one checks the axioms in finite frames and constructs all derivations, and after finitely many steps either a finite frame separates the tested formula from the logic or the formula is derived (§1.7, Theorem 1.45 and the paragraph after it, p. 41 of the copy read, paraphrased).

The page adds the uniform form of the algorithm, the reading of the finite model property as validity in a class of finite Kripke frames, and the assumptions on the variables and the codings.

## Depends on

- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, proof of Theorem 58, p. 43.
- M. Zakharyaschev, F. Wolter and A. Chagrov, "Advanced Modal Logic", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 3, Kluwer, 2001, pp. 83–266, <https://doi.org/10.1007/978-94-017-0454-0_2>; read in the authors' preprint (TeX output dated April 23, 1997) at <http://www.csc.liv.ac.uk/~frank/publ/paper7.ps>, whose numbering is used: §1.7, Theorem 1.45 and the paragraph after it, p. 41. It credits the theorem to R. Harrop, "On the existence of finite models and decision procedures for propositional calculi", *Proceedings of the Cambridge Philosophical Society* 54, 1–13 (1958), which was not read.
