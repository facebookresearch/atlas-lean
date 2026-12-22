# A finite simple relation algebra is representable exactly when its 3-frame is a p-morphic image of a universal product S5³-frame

Let $\mathfrak{A}$ be a finite simple relation algebra, with $3$-frame $\mathcal{F}_{\mathfrak{A},3}$ as on [The n-frame and the frame formula of a finite simple relation algebra](frame-and-formula-of-a-relation-algebra.md). Then $\mathfrak{A}$ is representable if and only if $\mathcal{F}_{\mathfrak{A},3}$ is a p-morphic image of some universal product $\mathbf{S5}^3$-frame, and $\mathfrak{A}$ is representable with a finite base if and only if $\mathcal{F}_{\mathfrak{A},3}$ is a p-morphic image of some finite universal product $\mathbf{S5}^3$-frame.

Here the two notions of representability are those of [Representability on a single base](representability-on-a-single-base.md) and [Representability on a finite base](representability-on-a-finite-base.md). Product frames are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md). A *universal product $\mathbf{S5}^3$-frame* is a product $(U, U \times U) \times (V, V \times V) \times (W, W \times W)$ of three frames whose relations are universal, and it is *finite* when $U$, $V$ and $W$ are. A $3$-frame $\mathcal{F} = (F, R_0, R_1, R_2)$ is a *p-morphic image* of a $3$-frame $\mathcal{H} = (H, S_0, S_1, S_2)$ when some map $h$ from $H$ onto $F$, the frame form of a [bounded morphism](../../../kripke-semantics/bounded-morphism.md), satisfies, for each $i < 3$ and all $x, y \in H$ and $q \in F$: if $x S_i y$ then $h(x) R_i h(y)$, and if $h(x) R_i q$ then $q = h(y)$ for some $y$ with $x S_i y$.

## Remarks

The source's Lemma 6 (p. 3): $\mathfrak{A}$ has a representation exactly when some universal product $\mathbf{S5}^3$-frame maps onto $\mathcal{F}_{\mathfrak{A},3}$ by a p-morphism, and a representation on a finite base exactly when a finite such frame does. The source does not prove it directly (p. 6): it strings together known facts from algebraic logic and from the correspondence of frames with modal algebras, only naming them there and giving modal-logic proofs of them in its Appendix B.

On p. 2 the source notes, as easily checked, that $\mathbf{S5}^n$ consists of the $n$-modal formulas true in every product of $n$ one-dimensional frames $(W_i, R_i)$ whose relation is total, $R_i = W_i \times W_i$ ($i < n$); such products are what it calls universal product $\mathbf{S5}^n$-frames.

The source uses p-morphisms without defining them; the page states them by the conditions that the proof of its Claim 7 verifies (p. 4). In that proof $h$ is to be a p-morphism onto $\mathcal{F}$ from the universal product $\mathbf{S5}^3$-frame $\mathcal{H}^- = (U_0^-, U_1^-, U_2^-)$. Surjectivity comes from (2), (3) and (1). The forth condition is checked in the form: for $i < 3$ and triples $(p_0, p_1, p_2), (q_0, q_1, q_2) \in U_0^- \times U_1^- \times U_2^-$ differing at most in coordinate $i$, if $\mathfrak{M}, p_0p_1p_2\bar{u} \models p$ and $\mathfrak{M}, q_0q_1q_2\bar{u} \models p'$, then $pR_ip'$. The back condition is checked for coordinate 0: from $\mathfrak{M}, p_0p_1p_2\bar{u} \models p$ with $(p_0, p_1, p_2) \in U_0^- \times U_1^- \times U_2^-$ and $pR_0p'$ one finds $v \in U_0^-$ with $\mathfrak{M}, vp_1p_2\bar{u} \models p'$; coordinates 1 and 2, with $U_1^-$ and $U_2^-$, go the same way. Kurucz likewise uses p-morphisms without defining them, among the standard notions of basic modal logic that the chapter takes as known (Kurucz, Section 1, Handbook pp. 869–872, pp. 3–4 of the author's copy).

## Depends on

- [Simple relation algebras](simple-relation-algebras.md)
- [Representability on a single base](representability-on-a-single-base.md)
- [Representability on a finite base](representability-on-a-finite-base.md)
- [The n-frame and the frame formula of a finite simple relation algebra](frame-and-formula-of-a-relation-algebra.md)
- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Bounded morphism](../../../kripke-semantics/bounded-morphism.md)

## Proof depends on

None.

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, p. 2 (universal product frames) and Lemma 6, p. 3, Section 2, proof of Claim 7, p. 4, Section 3, proof of Lemma 6, p. 6, and Appendix B, Claims 11 to 14, pp. 10–12.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section with its page range in the Handbook, then the page of that copy: Section 1 (Handbook pp. 869–872), pp. 3–4 of the copy (p-morphisms used without definition).
