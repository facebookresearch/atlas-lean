# Markings of modal μ-calculus tableaux

Let $T$ be a tableau with root $r$ and labelling function $L$. Let a transition system have a nonempty state set $S$, a relation $R_a\subseteq S\times S$ for each action $a$, and a valuation assigning each propositional letter a subset of $S$. Fix $s_0\in S$. A marking at $s_0$ is a relation $H$ between states and nodes of $T$ with the following properties. First, $(s_0,r)\in H$. Second, whenever $(s,m)\in H$ and $m$ was expanded by a nonmodal rule, some child $n$ of $m$ has $(s,n)\in H$. Third, whenever $(s,m)\in H$ and the modal rule was used at $m$, consider each action $a$ for which $L(m)$ contains a cover $a\to A$. For every $a$-child $n$ of $m$ there must be a state $t$ with $(s,t)\in R_a$ and $(t,n)\in H$; conversely, every state $t$ with $(s,t)\in R_a$ must satisfy $(t,n)\in H$ for some $a$-child $n$ of $m$. The third condition applies also when a cover is present but there are no $a$-children. A marking by itself imposes no literal-truth or infinite-path condition.

## Depends on

- [Tableaux for guarded modal μ-calculus formulas](mu-calculus-tableau.md)
- [The cover construction and disjunctive formulas of the modal μ-calculus](cover-modality-and-disjunctive-mu-formulas.md)

## Proof depends on

None.

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, pp. 552–562; extended version BRICS RS-95-27, doi:10.7146/brics.v2i27.19929, Section 2 and Definitions 3.6 and 3.10.
