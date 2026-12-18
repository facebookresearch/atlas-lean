# The bimodal logic of a Thue process is tabular exactly when the presented monoid is finite

Let $\mathfrak T$ be a Thue process over $A = \{w, b\}$ and $\Lambda(\mathfrak T)$ [its bimodal logic](bimodal-logic-of-a-thue-process.md). Then $\Lambda(\mathfrak T)$ is tabular if and only if the monoid presented by $\mathfrak T$ ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)) is finite.

Here a normal bimodal logic is *tabular* when it is the set of bimodal formulas valid on some finite [Kripke frame for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\Box = \Box_1$ and $\blacksquare = \Box_2$ and validity as on that page, except that the set of points may be empty.

## Remarks

The source's claims beyond the statement above. Kracht and Wolter's Proposition 57, credited to Grefe, also says that $\Lambda(\mathfrak T)$ is the theory of $\mathfrak{Sgr}(\mathfrak T)$ and of $\mathfrak{Sgr}(\mathfrak T)$ rooted at $[\epsilon]$, and that it is decidable exactly when $\mathfrak T$ is (§12, p. 42). The page states the third claim; the first is [the logic of the frame](logic-of-a-thue-process-is-the-logic-of-its-frame.md). Their proof ends by calling the facts about tabularity straightforward as well (p. 42). In the proof of Theorem 59 they take a tabular logic $\Theta$ to be the theory $\mathsf{Th}\,\mathfrak f$ of a finite Kripke frame $\mathfrak f$ (p. 43). Their Kripke $n$-frames have an arbitrary set of points (§3.2, p. 5), and in defining simulations they keep the case of an empty frame, in which $f^w$ and $f^b$ are empty and $f^t = \{*\}$, saying that this case never causes trouble in their theorems but needs care with the notation (§8, p. 18). The page adds the reading of the semigroup the source attaches to $\mathfrak T$ as the monoid presented by $\mathfrak T$, and it admits the empty frame, which the linked page on Kripke frames excludes.

## Depends on

- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)

## Proof depends on

- [The bimodal logic of a Thue process is the logic of its frame](logic-of-a-thue-process-is-the-logic-of-its-frame.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Proposition 57 and its proof, p. 42, and the proof of Theorem 59, p. 43. The source credits the proposition to C. Grefe, *Modale Logiken funktionaler Frames*, Master's thesis, FU Berlin, 1994 (its reference [15]), which was not read.
