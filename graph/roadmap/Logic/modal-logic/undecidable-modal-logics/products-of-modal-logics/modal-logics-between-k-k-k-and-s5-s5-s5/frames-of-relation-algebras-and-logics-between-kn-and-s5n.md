# The n-frame of a finite simple relation algebra is a frame for a set of formulas between Kⁿ and S5ⁿ exactly when its negated frame formula is not in the set

Let $n \ge 3$, let $L$ be a set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$, and let $\mathfrak{A}$ be a finite simple relation algebra, with $n$-frame $\mathcal{F}_{\mathfrak{A},n}$, $3$-frame $\mathcal{F}_{\mathfrak{A},3}$ and frame formula $\varphi_{\mathfrak{A}}$, as on [The n-frame and the frame formula of a finite simple relation algebra](frame-and-formula-of-a-relation-algebra.md). Then the following are equivalent:

1. $\mathcal{F}_{\mathfrak{A},n}$ is a frame for $L$;
2. $\neg\varphi_{\mathfrak{A}} \notin L$;
3. $\mathcal{F}_{\mathfrak{A},3}$ is a p-morphic image of some universal product $\mathbf{S5}^3$-frame.

Here $n$-modal formulas have the boxes $\Box_0, \dots, \Box_{n-1}$, indexed from $0$ as in the source, with $\Diamond_i = \neg\Box_i\neg$; validity in an $n$-frame, product frames and the product logics $\mathbf{K}^n$ and $\mathbf{S5}^n$ are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md), and a set $L$ of formulas has an $n$-frame as a *frame* when every formula of $L$ is valid in it. A *universal product $\mathbf{S5}^3$-frame* is a product $(U, U \times U) \times (V, V \times V) \times (W, W \times W)$ of three frames whose relations are universal, and it is *finite* when $U$, $V$ and $W$ are. A $3$-frame $\mathcal{F} = (F, R_0, R_1, R_2)$ is a *p-morphic image* of a $3$-frame $\mathcal{H} = (H, S_0, S_1, S_2)$ when some map $h$ from $H$ onto $F$, the frame form of a [bounded morphism](../../../kripke-semantics/bounded-morphism.md), satisfies, for each $i < 3$ and all $x, y \in H$ and $q \in F$: if $x S_i y$ then $h(x) R_i h(y)$, and if $h(x) R_i q$ then $q = h(y)$ for some $y$ with $x S_i y$.

## Remarks

The source states: "Lemma 5. Let $L$ be any set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$, for some $n \ge 3$. Then the following are equivalent: (i) $\mathcal{F}_{\mathfrak{A},n}$ is a frame for $L$. (ii) The formula $\neg\varphi_{\mathfrak{A}}$ does not belong to $L$. (iii) $\mathcal{F}_{\mathfrak{A},3}$ is a p-morphic image of some universal product $\mathbf{S5}^3$-frame." (p. 3).

The source states: "It is not hard to see that $\mathbf{S5}^n$ is the set of $n$-modal formulas which are valid in $n$-ary products of universal 1-frames, that is, 1-frames $(W_i, R_i)$ with $R_i = W_i \times W_i$ ($i < n$). Throughout, product frames of this kind are called universal product $\mathbf{S5}^n$-frames." (p. 2), and: "$\mathcal{F}$ is a frame for a set $L$ of $n$-modal formulas if all formulas of $L$ are valid in $\mathcal{F}$." (p. 1).

The source uses p-morphisms without defining them; the page states them by the conditions that the proof of its Claim 7 verifies: "We claim that $h$ is a p-morphism from the universal product $\mathbf{S5}^3$-frame $\mathcal{H}^- = (U_0^-, U_1^-, U_2^-)$ onto $\mathcal{F}$. First, $h$ is onto by (2), (3) and (1). Next we show that if $i < 3$, $(p_0, p_1, p_2)$, $(q_0, q_1, q_2) \in U_0^- \times U_1^- \times U_2^-$, $p_j = q_j$ for $j \ne i$, $j < 3$, $\mathfrak{M}, p_0p_1p_2\bar{u} \models p$ and $\mathfrak{M}, q_0q_1q_2\bar{u} \models p'$ then $pR_ip'$." and "Finally, we show that if $(p_0, p_1, p_2) \in U_0^- \times U_1^- \times U_2^-$, $\mathfrak{M}, p_0p_1p_2\bar{u} \models p$ and $pR_0p'$ then there is some $v \in U_0^-$ such that $\mathfrak{M}, vp_1p_2\bar{u} \models p'$. Similar statements hold for 1 and $U_1^-$, and 2 and $U_2^-$, respectively." (p. 4). Kurucz likewise uses p-morphisms without defining them, among the standard notions of basic modal logic that the chapter takes as known (Kurucz, Section 1, Handbook pp. 869–872, pp. 3–4 of the author's copy).

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [The n-frame and the frame formula of a finite simple relation algebra](frame-and-formula-of-a-relation-algebra.md)
- [Bounded morphism](../../../kripke-semantics/bounded-morphism.md)

## Proof depends on

- [Any two points of the 3-frame of a finite simple relation algebra are joined by an R₀, R₁, R₂ path](paths-in-the-3-frame-of-a-relation-algebra.md)
- [A frame formula satisfiable in a product frame makes its 3-frame a p-morphic image of a universal product S5³-frame](frame-formulas-satisfiable-in-product-frames.md)

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, pp. 1–3 (frames, universal product $\mathbf{S5}^n$-frames and Lemma 5), Section 2, Claim 7, p. 4, and Section 3, Claim 8 and the proof of Lemma 5, p. 5.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section with its page range in the Handbook, then the page of that copy: Section 1 (Handbook pp. 869–872), pp. 3–4 of the copy (p-morphisms used without definition).
