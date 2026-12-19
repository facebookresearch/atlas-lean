# A frame formula satisfiable in a product frame makes its 3-frame a p-morphic image of a universal product S5³-frame

Let $\mathcal{F} = (F, R_0, R_1, R_2)$ be a finite $3$-frame such that $R_0$, $R_1$ and $R_2$ are equivalence relations on $F$ and, for all $p, p' \in F$, there are $s_0, s_1 \in F$ with $p R_0 s_0$, $s_0 R_1 s_1$ and $s_1 R_2 p'$. Choose distinct propositional variables, one for each point of $F$ and denoted by that point, and write $\varphi_{\mathcal{F}}$ for the *Yankov–Fine frame formula* of $\mathcal{F}$, the $3$-modal formula

$$
\Box^+ \bigvee_{p \in F} \Bigl(p \wedge \neg \bigvee_{p' \in F \setminus \{p\}} p'\Bigr) \wedge \Box^+ \bigwedge_{\substack{i < 3,\ p, p' \in F \\ p R_i p'}} (p \to \Diamond_i p') \wedge \Box^+ \bigwedge_{\substack{i < 3,\ p, p' \in F \\ \text{not } p R_i p'}} (p \to \neg\Diamond_i p'),
$$

where $\Box_i^+ \psi$ abbreviates $\psi \wedge \Box_i \psi$ and $\Box^+ \psi$ abbreviates $\Box_0^+ \Box_1^+ \Box_2^+ \psi$. Let $n \ge 3$ and let $\mathcal{H}$ be an $n$-ary product frame in which $\varphi_{\mathcal{F}}$ is satisfiable. Then some universal product $\mathbf{S5}^3$-frame $\mathcal{H}^-$ admits a p-morphism onto $\mathcal{F}$, and $\mathcal{H}^-$ can be taken finite when $\mathcal{H}$ is finite.

Here $n$-modal formulas have the boxes $\Box_0, \dots, \Box_{n-1}$, indexed from $0$ as in the source, with $\Diamond_i = \neg\Box_i\neg$, and a $3$-modal formula, one whose boxes are among $\Box_0$, $\Box_1$ and $\Box_2$, is also an $n$-modal formula; $n$-frames, product frames and truth at a point of a model are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md). A formula is *satisfiable* in an $n$-frame when it is true at some point of some model on that frame, and a frame is *finite* when its set of points is. A *universal product $\mathbf{S5}^3$-frame* is a product $(U, U \times U) \times (V, V \times V) \times (W, W \times W)$ of three frames whose relations are universal, and it is *finite* when $U$, $V$ and $W$ are. A *p-morphism* from a $3$-frame $\mathcal{G} = (G, S_0, S_1, S_2)$ onto $\mathcal{F}$, the frame form of a [bounded morphism](../../../kripke-semantics/bounded-morphism.md), is a map $h$ from $G$ onto $F$ such that, for each $i < 3$ and all $x, y \in G$ and $q \in F$: if $x S_i y$ then $h(x) R_i h(y)$, and if $h(x) R_i q$ then $q = h(y)$ for some $y$ with $x S_i y$.

## Remarks

The source's claims beyond the statement above. The source notes that $\mathbf{S5}^n$ is the set of $n$-modal formulas valid in all $n$-ary products of frames whose relations are universal, and it calls such products universal product $\mathbf{S5}^n$-frames (p. 2). It observes that $\mathcal{H}^-$ is in general far from a subframe of $\mathcal{H}$, even when $\mathcal{H}$ is ternary, although the points of $\mathcal{H}^-$ correspond one-to-one to some of the points of $\mathcal{H}$ (p. 4). The source does not define p-morphisms; the page states them by the conditions that the proof of the claim checks for its map $h$ (p. 4).

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Frame](../../frame-2.md)
- [Bounded morphism](../../../kripke-semantics/bounded-morphism.md)

## Proof depends on

None.

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, *On modal logics between K × K × K and S5 × S5 × S5*, *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators refer to that preprint: Section 1, pp. 1–2 (satisfiability and universal product frames), and Section 2, pp. 3–4 (property (1), the Yankov–Fine frame formula, and Claim 7 with its proof).
