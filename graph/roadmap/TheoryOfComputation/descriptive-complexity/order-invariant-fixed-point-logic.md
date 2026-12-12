# Order-invariant fixed-point logic

Let $\mathrm{FP}$ be fixed-point logic (for this purpose it is safe to think of least fixed-point logic). For a vocabulary $\tau$ let $\le_\tau\notin\tau$ be a binary relation symbol. A sentence $\varphi$ of vocabulary $\tau\cup\{\le_\tau\}$ is *order invariant on* a $\tau$-structure $\mathfrak A$ if for any two linear orders $\le_1,\le_2$ on $\mathfrak A$, $(\mathfrak A,\le_1)\models\varphi$ iff $(\mathfrak A,\le_2)\models\varphi$.

The logic $\mathrm{OFP}$ has $\mathrm{OFP}[\tau]=\mathrm{FP}[\tau\cup\{\le_\tau\}]$ for every $\tau$, and for a $\tau$-structure $\mathfrak A$ and $\varphi\in\mathrm{OFP}[\tau]$, $\mathfrak A\models_{\mathrm{OFP}}\varphi$ iff $\varphi$ is order invariant on all $\tau$-structures $\mathfrak B$ with $|\mathfrak B|\le|\mathfrak A|$ and $(\mathfrak A,\le)\models_{\mathrm{FP}}\varphi$ for some, and hence for all, linear orders $\le$ of $\mathfrak A$.

**Theorem.** $\mathrm{OFP}$ is a [logic](logics-and-capturing-polynomial-time.md) satisfying (C1) and (C2'') of the [conditions for capturing polynomial time](weaker-conditions-for-capturing-polynomial-time.md). Grohe (LICS 2008, author copy) states that it is an open question whether $\mathrm{OFP}$ satisfies (C2) or (C2'); this page does not certify its present status.

## Depends on

- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)
- [Weaker conditions for capturing polynomial time](weaker-conditions-for-capturing-polynomial-time.md)

## Proof depends on

None.

## Expansion

The page is not ready because the proof is only outlined in the source: $\mathrm{OFP}$ satisfies (L1) and (L2) because $\mathrm{FP}$ does, satisfies (C1) by the Immerman–Vardi theorem, and satisfies (C2'') by it as well, the key argument being that if a sentence of $\mathrm{FP}[\tau\cup\{\le_\tau\}]$ is not order invariant, then there are only finitely many $\tau$-structures $\mathfrak A$ with $\mathfrak A\models_{\mathrm{OFP}}\varphi$. The expansion needs a page for fixed-point logic on finite structures and a page with the details of this argument. The open status is the source's, as of its LICS 2008 version: "Remarkably, it is still an open question whether the logic OFP satisfies (C2) or (C2')."

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: the example after the condition (C2'') in the section "Logics capturing PTIME", credited there to Gurevich [28] and to Nash, Remmel and Vianu [43].
