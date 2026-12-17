# Herbrand's theorem

Let $L$ be a first-order language that has at least one ground term, with its function and relation symbols in any universes, and let $\varphi(x)$ be a [quantifier-free](is-quantifier-free.md) formula of $L$ in which no variable other than $x$ occurs ($x$ itself need not occur). Suppose the sentence $\exists x\, \varphi$ holds in every $L$-structure whose carrier is a nonempty type in universe $0$. Then there are finitely many ground terms $t_1, \dots, t_r$ of $L$ such that the sentence $\varphi(t_1) \vee \dots \vee \varphi(t_r)$ holds in every $L$-structure whose carrier is a nonempty type in universe $0$. Both judgments are validity with no axioms, over the same structures: nonempty carriers in universe $0$, whatever the universes of the symbols of $L$.

The hypothesis on ground terms excludes languages without constant symbols, which have no ground terms at all, although $\exists x\, \varphi$ can still hold in every nonempty structure there, for example $\exists x\, (x = x)$ in the language of pure equality; the usual remedy is to add a fresh constant symbol to the language.

## Classical statement

Buss states the basic form of Herbrand's theorem for a theory $T$ axiomatized by purely universal formulas: if $T \vDash \forall \bar x\, \exists y_1 \dots \exists y_k\, B(\bar x, \bar y)$ with $B$ quantifier-free, then there are terms $t_{i,j} = t_{i,j}(\bar x)$, for $1 \le i \le r$ and $1 \le j \le k$, such that $T \vdash \forall \bar x\, \bigl(B(\bar x, t_{1,1}, \dots, t_{1,k}) \vee \dots \vee B(\bar x, t_{r,1}, \dots, t_{r,k})\bigr)$. There the hypothesis is semantic consequence from $T$, over all structures, each of which has a non-empty universe in Buss's definition (§2.1.2, p. 27), and the conclusion is provability. The theorem above has the shape of the case with no axioms, no universal quantifiers and $k = 1$, but both of its judgments are validity over nonempty carriers in universe $0$.

## Sources

- S. R. Buss, "An introduction to proof theory", in S. R. Buss (ed.), *Handbook of Proof Theory*, Elsevier, 1998, Chapter I, Section 2.1.2, p. 27 (structures have a non-empty universe), Section 2.5.1, p. 48 (Herbrand's theorem, basic form) and the remarks on instances that follow it on p. 49, <https://www.math.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf>
- J. Herbrand, *Recherches sur la théorie de la démonstration*, thesis, University of Paris, 1930
