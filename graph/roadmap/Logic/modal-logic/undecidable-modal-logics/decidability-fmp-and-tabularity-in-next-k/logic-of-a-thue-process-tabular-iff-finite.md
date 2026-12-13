# The bimodal logic of a Thue process is tabular exactly when the presented monoid is finite

Let $\mathfrak T$ be a Thue process over $A = \{w, b\}$ and $\Lambda(\mathfrak T)$ [its bimodal logic](bimodal-logic-of-a-thue-process.md). Then $\Lambda(\mathfrak T)$ is tabular if and only if the monoid presented by $\mathfrak T$ ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)) is finite.

Here a normal bimodal logic is *tabular* when it is the set of bimodal formulas valid on some finite [Kripke frame for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\Box = \Box_1$ and $\blacksquare = \Box_2$ and validity as on that page, except that the set of points may be empty.

## Remarks

The source states: "Proposition 57 (Grefe) $\Lambda(\mathfrak T) = \mathsf{Th}\,\mathfrak{Sgr}(\mathfrak T) = \mathsf{Th}\,\langle\mathfrak{Sgr}(\mathfrak T), [\epsilon]\rangle$. $\Lambda(\mathfrak T)$ is decidable iff $\mathfrak T$ is decidable. $\Lambda(\mathfrak T)$ is tabular iff $\mathfrak T$ presents a finite semigroup." (Kracht and Wolter, p. 42). The page states the third claim; the first is [the logic of the frame](logic-of-a-thue-process-is-the-logic-of-its-frame.md). The source's proof ends: "The facts about tabularity are also straightforward." (p. 42).

For tabularity the source writes, in the proof of Theorem 59: "Assume that containment of $\Theta$ is decidable, and $\Theta$ is tabular, $\Theta = \mathsf{Th}\,\mathfrak f$ for a finite kripke frame." (p. 43). In defining simulations the source writes: "There is a small quirk concerning the possibility that $f$ is empty. In that case, $f^w$ and $f^b$ are empty as well, while $f^t = \{*\}$. This exceptional case never causes any trouble in the theorems. So it will never be excluded, although one has to take care with the notation here." (p. 18), and its kripke $n$-frames are pairs "where $f$ is a set" (p. 5).

The page adds the reading of "the semigroup presented by $\mathfrak T$" as the monoid presented by $\mathfrak T$, and it admits the empty frame, which the linked page on Kripke frames excludes.

## Depends on

- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)

## Proof depends on

- [The bimodal logic of a Thue process is the logic of its frame](logic-of-a-thue-process-is-the-logic-of-its-frame.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Proposition 57 and its proof, p. 42, and the proof of Theorem 59, p. 43. The source credits the proposition to C. Grefe, *Modale Logiken funktionaler Frames*, Master's thesis, FU Berlin, 1994 (its reference [15]), which was not read.
