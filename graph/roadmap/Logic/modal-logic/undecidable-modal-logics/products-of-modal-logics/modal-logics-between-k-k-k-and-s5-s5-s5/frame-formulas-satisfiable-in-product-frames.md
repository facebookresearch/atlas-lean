# A frame formula satisfiable in a product frame gives a p-morphism from a universal product S5³-frame onto the frame

Let $\mathcal{F} = (F, R_0, R_1, R_2)$ be a finite $3$-frame such that $R_0$, $R_1$ and $R_2$ are equivalence relations on $F$ and, for all $p, p' \in F$, there are $s_0, s_1 \in F$ with $p R_0 s_0$, $s_0 R_1 s_1$ and $s_1 R_2 p'$. Choose distinct propositional variables, one for each point of $F$ and denoted by that point, and let $\varphi_{\mathcal{F}}$ be the *Yankov–Fine frame formula* of $\mathcal{F}$, the $3$-modal formula

$$
\Box^+ \bigvee_{p \in F} \Bigl(p \wedge \neg \bigvee_{p' \in F \setminus \{p\}} p'\Bigr) \wedge \Box^+ \bigwedge_{\substack{i < 3,\ p, p' \in F \\ p R_i p'}} (p \to \Diamond_i p') \wedge \Box^+ \bigwedge_{\substack{i < 3,\ p, p' \in F \\ \text{not } p R_i p'}} (p \to \neg\Diamond_i p'),
$$

where $\Box_i^+ \psi$ abbreviates $\psi \wedge \Box_i \psi$ and $\Box^+ \psi$ abbreviates $\Box_0^+ \Box_1^+ \Box_2^+ \psi$. Let $n \ge 3$. If $\varphi_{\mathcal{F}}$ is satisfiable in an $n$-ary product frame $\mathcal{H}$, then there are a universal product $\mathbf{S5}^3$-frame $\mathcal{H}^-$ and a p-morphism from $\mathcal{H}^-$ onto $\mathcal{F}$; if moreover $\mathcal{H}$ is finite, then $\mathcal{H}^-$ can be chosen finite.

Here $n$-modal formulas have the boxes $\Box_0, \dots, \Box_{n-1}$, indexed from $0$ as in the source, with $\Diamond_i = \neg\Box_i\neg$, and a $3$-modal formula, one whose boxes are among $\Box_0$, $\Box_1$ and $\Box_2$, is also an $n$-modal formula; $n$-frames, product frames and truth at a point of a model are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md). A formula is *satisfiable* in an $n$-frame when it is true at some point of some model on that frame, and a frame is *finite* when its set of points is. A *universal product $\mathbf{S5}^3$-frame* is a product $(U, U \times U) \times (V, V \times V) \times (W, W \times W)$ of three frames whose relations are universal, and it is *finite* when $U$, $V$ and $W$ are. A *p-morphism* from a $3$-frame $\mathcal{G} = (G, S_0, S_1, S_2)$ onto $\mathcal{F}$, the frame form of a [bounded morphism](../../../kripke-semantics/bounded-morphism.md), is a map $h$ from $G$ onto $F$ such that, for each $i < 3$ and all $x, y \in G$ and $q \in F$: if $x S_i y$ then $h(x) R_i h(y)$, and if $h(x) R_i q$ then $q = h(y)$ for some $y$ with $x S_i y$.

## Remarks

The source states: "Claim 7. Let $\mathcal{F} = (F, R_0, R_1, R_2)$ be a finite 3-frame such that the $R_i$ are equivalence relations and (1) holds in $\mathcal{F}$. If $\varphi_{\mathcal{F}}$ is satisfiable in an $n$-ary product frame $\mathcal{H}$, for some $n \ge 3$, then there is a universal product $\mathbf{S5}^3$-frame $\mathcal{H}^-$ which maps p-morphically onto $\mathcal{F}$. Further, if $\mathcal{H}$ is finite then $\mathcal{H}^-$ can be chosen finite as well." (p. 4). Property (1) of a finite $3$-frame is "$(\forall p, p' \in F)(\exists s_0, s_1 \in F)\ pR_0s_0$, $s_0R_1s_1$ and $s_1R_2p'$." (p. 3), and the formula is introduced by: "For each point $p \in \mathcal{F}$, introduce a propositional variable, denoted also by $p$. Define $\varphi_{\mathcal{F}}$ as the Yankov–Fine frame formula of $\mathcal{F}$" (p. 3), followed by its three conjuncts (2) to (4) and "Here, $\Box_i^+ \psi$ abbreviates $\psi \wedge \Box_i \psi$, and $\Box^+ \psi$ abbreviates $\Box_0^+ \Box_1^+ \Box_2^+ \psi$." (p. 3). The source also states: "Given an $n$-frame $\mathcal{F}$ and an $n$-modal formula $\varphi$, we say that $\varphi$ is satisfiable in $\mathcal{F}$ if $\mathfrak{M}, x \models \varphi$ for some model $\mathfrak{M}$ on $\mathcal{F}$ and point $x$ in $\mathcal{F}$." (p. 1), and "It is not hard to see that $\mathbf{S5}^n$ is the set of $n$-modal formulas which are valid in $n$-ary products of universal 1-frames, that is, 1-frames $(W_i, R_i)$ with $R_i = W_i \times W_i$ ($i < n$). Throughout, product frames of this kind are called universal product $\mathbf{S5}^n$-frames." (p. 2).

The source uses p-morphisms without defining them; the page states them by the conditions that the proof of the claim verifies: "We claim that $h$ is a p-morphism from the universal product $\mathbf{S5}^3$-frame $\mathcal{H}^- = (U_0^-, U_1^-, U_2^-)$ onto $\mathcal{F}$. First, $h$ is onto by (2), (3) and (1). Next we show that if $i < 3$, $(p_0, p_1, p_2)$, $(q_0, q_1, q_2) \in U_0^- \times U_1^- \times U_2^-$, $p_j = q_j$ for $j \ne i$, $j < 3$, $\mathfrak{M}, p_0p_1p_2\bar{u} \models p$ and $\mathfrak{M}, q_0q_1q_2\bar{u} \models p'$ then $pR_ip'$." and "Finally, we show that if $(p_0, p_1, p_2) \in U_0^- \times U_1^- \times U_2^-$, $\mathfrak{M}, p_0p_1p_2\bar{u} \models p$ and $pR_0p'$ then there is some $v \in U_0^-$ such that $\mathfrak{M}, vp_1p_2\bar{u} \models p'$. Similar statements hold for 1 and $U_1^-$, and 2 and $U_2^-$, respectively." (p. 4).

The source's claims beyond the statement above. "Note that in general, even if $\mathcal{H}$ is a ternary product frame, $\mathcal{H}^-$ is far from being a subframe of $\mathcal{H}$. However, the set of points of $\mathcal{H}^-$ is in a one-to-one correspondence with a subset of the set of points of $\mathcal{H}$." (p. 4).

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Frame](../../frame-2.md)
- [Bounded morphism](../../../kripke-semantics/bounded-morphism.md)

## Proof depends on

None.

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, pp. 1–2 (satisfiability and universal product frames), and Section 2, pp. 3–4 (property (1), the Yankov–Fine frame formula, and Claim 7 with its proof).
