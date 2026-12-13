# The bimodal logic of a Thue process is the logic of its frame

Let $\mathfrak T$ be a Thue process over $A = \{w, b\}$, let $\Lambda(\mathfrak T)$ be [its bimodal logic](bimodal-logic-of-a-thue-process.md) and $\mathfrak{Sgr}(\mathfrak T)$ [its frame](frame-of-a-thue-process.md), and let $[\epsilon]$ be the point of $\mathfrak{Sgr}(\mathfrak T)$ represented by the empty word. For every bimodal formula $\varphi$ the following are equivalent:

1. $\varphi \in \Lambda(\mathfrak T)$;
2. $\varphi$ is [valid](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md) on $\mathfrak{Sgr}(\mathfrak T)$: $\theta(\varphi)$ is the set of all points for every valuation $\theta$;
3. $[\epsilon] \in \theta(\varphi)$ for every valuation $\theta$ for $\mathfrak{Sgr}(\mathfrak T)$.

## Remarks

The source states: "Proposition 57 (Grefe) $\Lambda(\mathfrak T) = \mathsf{Th}\,\mathfrak{Sgr}(\mathfrak T) = \mathsf{Th}\,\langle\mathfrak{Sgr}(\mathfrak T), [\epsilon]\rangle$." (Kracht and Wolter, p. 42). The page states this first claim; the other two claims are [decidability](logic-of-a-thue-process-decidable-iff-word-problem.md) and [tabularity](logic-of-a-thue-process-tabular-iff-finite.md).

The source's proof reads: "First of all, $\langle\mathfrak{Sgr}(\mathfrak T), [\epsilon]\rangle \models \Lambda(\mathfrak T)$, and so $\Lambda(\mathfrak T) \subseteq \mathsf{Th}\,\langle\mathfrak{Sgr}(\mathfrak T), [\epsilon]\rangle$, as is easily checked. Now, take a rooted kripke frame $\langle\mathfrak f, x\rangle$ such that $\langle\mathfrak f, x\rangle \models \Lambda(\mathfrak T)$. We claim that there is a p–morphism $\pi : \mathfrak{Sgr}(\mathfrak T) \twoheadrightarrow \mathfrak f$ such that $\pi([\epsilon]) = x$. Namely, put $\pi([\epsilon]) := x$. Furthermore, assume $\pi$ is defined on $[\vec u]$ and $\pi([\vec u]) = y$. If $y \triangleleft z$ put $\pi([\vec u \cdot w]) := z$. If $y \blacktriangleleft z$ put $\pi([\vec u \cdot b]) := z$. In this way, $\pi$ is defined on all strings and is onto." It continues with the check that $\pi$ is a p-morphism and ends: "By Proposition 56, $\Lambda(\mathfrak T)$ is complete. Hence, if $P \notin \Lambda(\mathfrak T)$ there exists a rooted kripke model $\langle\mathfrak f, \beta, x\rangle$ such that $\langle\mathfrak f, x\rangle \models \Lambda(\mathfrak T)$ and $\langle\mathfrak f, \beta, x\rangle \nvDash P$. Then let $\pi : \mathfrak{Sgr}(\mathfrak T) \twoheadrightarrow \mathfrak f$ be a p–morphism such that $\pi([\epsilon]) = x$. Put $\gamma(p) := \{[\vec u] : \pi([\vec u]) \in \beta(p)\}$. With this valuation, $\langle\mathfrak{Sgr}(\mathfrak T), \gamma, [\epsilon]\rangle \nvDash P$. The first claim is now proved, since we also note that $\langle\mathfrak{Sgr}(\mathfrak T), x\rangle \models \Lambda(\mathfrak T)$." (p. 42).

The source defines: "We put $\mathsf{Th}\,\mathfrak A := \{P | \mathfrak A \models P\}$; this is called the theory of $\mathfrak A$." (p. 6), and "Furthermore, we write $\langle\mathfrak F, x\rangle \models P$ if for all valuations $\beta$, $\langle\mathfrak F, \beta, x\rangle \models P$, and $\mathfrak F \models P$ if $\langle\mathfrak F, x\rangle \models P$ for all $x \in f$." (p. 5).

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
