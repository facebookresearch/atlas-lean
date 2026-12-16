# The bimodal logic of a Thue process is the logic of its frame

Let $\mathfrak T$ be a Thue process over $A = \{w, b\}$, let $\Lambda(\mathfrak T)$ be [its bimodal logic](bimodal-logic-of-a-thue-process.md) and $\mathfrak{Sgr}(\mathfrak T)$ [its frame](frame-of-a-thue-process.md), and let $[\epsilon]$ be the point of $\mathfrak{Sgr}(\mathfrak T)$ represented by the empty word. For every bimodal formula $\varphi$ the following are equivalent:

1. $\varphi \in \Lambda(\mathfrak T)$;
2. $\varphi$ is [valid](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md) on $\mathfrak{Sgr}(\mathfrak T)$: $\theta(\varphi)$ is the set of all points for every valuation $\theta$;
3. $[\epsilon] \in \theta(\varphi)$ for every valuation $\theta$ for $\mathfrak{Sgr}(\mathfrak T)$.

## Remarks

The source's claims beyond the statement above. Kracht and Wolter's Proposition 57, credited to Grefe, also gives the [decidability](logic-of-a-thue-process-decidable-iff-word-problem.md) and the [tabularity](logic-of-a-thue-process-tabular-iff-finite.md) of $\Lambda(\mathfrak T)$ (§12, p. 42). Their proof of the first claim runs as follows (p. 42). The rooted frame $\langle\mathfrak{Sgr}(\mathfrak T), [\epsilon]\rangle$ validates $\Lambda(\mathfrak T)$, which gives one inclusion. For each rooted Kripke frame $\langle\mathfrak f, x\rangle$ that validates $\Lambda(\mathfrak T)$, a p-morphism $\pi$ from $\mathfrak{Sgr}(\mathfrak T)$ onto $\mathfrak f$ with $\pi([\epsilon]) = x$ is built along words: when $\pi([\vec u]) = y$, it sends $[\vec u \cdot w]$ to a point $z$ with $y \triangleleft z$ and $[\vec u \cdot b]$ to a point $z$ with $y \blacktriangleleft z$; the proof then checks that $\pi$ is a p-morphism. By Proposition 56, $\Lambda(\mathfrak T)$ is complete, so each formula $P \notin \Lambda(\mathfrak T)$ fails at the root of a rooted Kripke model whose frame validates $\Lambda(\mathfrak T)$; with the valuation $\gamma(p) = \{[\vec u] : \pi([\vec u]) \in \beta(p)\}$, $P$ then fails at $[\epsilon]$ in $\mathfrak{Sgr}(\mathfrak T)$. The proof closes with the observation $\langle\mathfrak{Sgr}(\mathfrak T), x\rangle \models \Lambda(\mathfrak T)$. The source calls $\mathsf{Th}\,\mathfrak A$, the set of formulas valid in $\mathfrak A$, the theory of $\mathfrak A$ (§3.2, p. 6).

## Depends on

- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [The frame of the monoid presented by a Thue process](frame-of-a-thue-process.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)

## Proof depends on

- [Every normal extension of polymodal K.Alt₁ is Kripke complete](extensions-of-polymodal-alt1-are-kripke-complete.md)

## Informally uses

- [Invariance of modal satisfaction under bounded morphisms](../../kripke-semantics/satisfies-iff.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §3.2, pp. 5–6 (validity and theories), and §12, Proposition 57 and its proof, p. 42. The source credits the proposition to C. Grefe, *Modale Logiken funktionaler Frames*, Master's thesis, FU Berlin, 1994 (its reference [15]), which was not read.
