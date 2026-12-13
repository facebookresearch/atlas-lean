# Every set of n-modal formulas between Kⁿ and S5ⁿ, for n ≥ 3, omits a 3-modal formula that is valid in all finite product frames of dimension at least 3

Let $n \ge 3$ and let $L$ be a set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then there is a $3$-modal formula $\varphi$ such that $\varphi \notin L$ and, for every $k \ge 3$, $\varphi$ is valid in every finite $k$-ary product frame.

Here $n$-modal formulas have the boxes $\Box_0, \dots, \Box_{n-1}$, indexed from $0$ as in the source, and a $3$-modal formula, one whose boxes are among $\Box_0$, $\Box_1$ and $\Box_2$, is also a $k$-modal formula for every $k \ge 3$; product frames, validity in a frame and the product logics $\mathbf{K}^n$ and $\mathbf{S5}^n$ are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md). A $k$-ary product frame $(W_0, R_0) \times \dots \times (W_{k-1}, R_{k-1})$ is *finite* when its set of points $W_0 \times \dots \times W_{k-1}$ is finite.

## Remarks

The source states: "Let $n \ge 3$ and let $L$ be any set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then the following hold." and "Theorem 4. $L$ does not have the product finite model property in the following strong sense: there is some (3-modal) formula $\varphi$ which does not belong to $L$ but $\varphi$ is valid in all finite $k$-ary product frames, for all $k \ge 3$." (p. 2). Its proof opens: "Take some finite, simple, representable relation algebra $\mathfrak{A}$ which is representable only with an infinite base (e.g., the linear or point relation algebra, cf. Maddux [12, §2]), and consider the 3-frame $\mathcal{F}_{\mathfrak{A},3}$ and the 3-modal formula $\varphi_{\mathfrak{A}}$. Then, by Lemmas 5 and 6, $\neg\varphi_{\mathfrak{A}}$ is not in $L$. We show that $\neg\varphi_{\mathfrak{A}}$ is valid in all finite $k$-ary product frames, for any $k \ge 3$." (p. 6).

Kurucz defines a modal logic to have the product finite model property when it is characterized by the class of its finite product frames (Kurucz, Section 3.4, Handbook pp. 889–910, Definition 27, p. 21 of the author's copy), and states, as Theorem 42, that for $n \ge 3$ every $n$-modal logic $L$ (in the chapter, a normal modal logic) with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$ lacks the product finite model property (Kurucz, Section 3.4, Handbook pp. 889–910, Theorem 42, p. 42 of the author's copy).

The source's claims beyond the statement above. "Note that if $L$ is recursively enumerable and finite product frames for $L$ are also recursively enumerable (such as, e.g., for $\mathbf{K}^n$, $\mathbf{K4}^n$, $\mathbf{S5}^n$) then the lack of product finite model property for $L$ already follows from Theorem 1." (p. 3).

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Frame](../../frame-2.md)

## Proof depends on

- [The point algebra is a finite simple relation algebra that is representable, and only with an infinite base](point-algebra-is-representable-only-with-an-infinite-base.md)
- [The n-frame and the frame formula of a finite simple relation algebra](frame-and-formula-of-a-relation-algebra.md)
- [Any two points of the 3-frame of a finite simple relation algebra are joined by an R₀, R₁, R₂ path](paths-in-the-3-frame-of-a-relation-algebra.md)
- [A frame formula satisfiable in a product frame gives a p-morphism from a universal product S5³-frame onto the frame](frame-formulas-satisfiable-in-product-frames.md)
- [The n-frame of a finite simple relation algebra is a frame for a set of formulas between Kⁿ and S5ⁿ exactly when its negated frame formula is not in the set](frames-of-relation-algebras-and-logics-between-kn-and-s5n.md)
- [A finite simple relation algebra is representable exactly when its 3-frame is a p-morphic image of a universal product S5³-frame](representability-via-universal-product-frames.md)

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, Theorem 4, p. 2, and the remark on recursively enumerable logics, p. 3, and Section 3, proof of Theorem 4, p. 6.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section with its page range in the Handbook, then the page of that copy: Section 3.4 (Handbook pp. 889–910), Definition 27, p. 21, and Theorem 42, p. 42 of the copy.
