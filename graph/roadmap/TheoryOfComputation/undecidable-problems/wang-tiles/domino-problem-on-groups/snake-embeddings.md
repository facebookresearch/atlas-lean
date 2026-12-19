# Snake embeddings between finitely generated groups

A snake embedding maps one finitely generated group into another through a finite-state transducer that rewrites each generator of a word as a generator of the target group, so that two words name the same element before the rewriting exactly when they do after it.

An *invertible-reversible transducer* is a tuple $\mathcal M=(Q,S,T,q_0,\delta,\eta)$ of a finite set $Q$ of states, finite alphabets $S$ and $T$, an initial state $q_0\in Q$, a transition function $\delta:Q\times S\to Q$ and an output function $\eta:Q\times S\to T$ such that $\eta(q,\cdot):S\to T$ is injective for every $q\in Q$ and, for all $q\in Q$ and $s\in S$, there is a unique $q'\in Q$ with $\delta(q',s)=q$. For that $q'$ one sets $\delta(q,s^{-1})=q'$ and $\eta(q,s^{-1})=\eta(q',s)^{-1}$, which extends $\delta$ and $\eta$ to the inverse letters. For a word $w$ over $S\cup S^{-1}$, let $q_w$ be the state reached from $q_0$ by reading $w$ letter by letter. The transducer computes the map $f_{\mathcal M}:(S\cup S^{-1})^*\to(T\cup T^{-1})^*$ given by $f_{\mathcal M}(\varepsilon)=\varepsilon$ and $f_{\mathcal M}(ws^{\pm1})=f_{\mathcal M}(w)\,\eta(q_w,s^{\pm1})$.

Let $G$ and $H$ be groups with finite generating sets $S$ and $T$. A map $\phi:G\to H$ is a *snake embedding* of $(G,S)$ into $(H,T)$ if there is an invertible-reversible transducer $\mathcal M$ with input alphabet $S$ and output alphabet $T$ such that

- for every word $w$ over $S\cup S^{-1}$ that represents an element $g\in G$, the word $f_{\mathcal M}(w)$ represents $\phi(g)$ in $H$, and
- two words $w,w'$ over $S\cup S^{-1}$ represent the same element of $G$ if and only if $f_{\mathcal M}(w)$ and $f_{\mathcal M}(w')$ represent the same element of $H$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)

## Proof depends on

None.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 5 (Snake Embeddings), Definitions 7 and 8.
