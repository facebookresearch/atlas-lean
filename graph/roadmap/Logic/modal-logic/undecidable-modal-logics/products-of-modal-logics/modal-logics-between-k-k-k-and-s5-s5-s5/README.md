# Modal logics between K × K × K and S5 × S5 × S5

Hirsch, Hodkinson and Kurucz show that, for every $n \ge 3$, every set of $n$-modal formulas between the product logics $\mathbf{K}^n$ and $\mathbf{S5}^n$ is undecidable, that no algorithm decides which finite frames are frames for such a set, that no such set has the product finite model property, and that no normal modal logic in this interval is finitely axiomatizable. Since $\mathbf{K}^n$ has the finite model property, $\mathbf{K} \times \mathbf{K} \times \mathbf{K}$ is undecidable although it has the finite model property.

- [Simple relation algebras](simple-relation-algebras.md)
- [The cycle law for relation algebras](relation-algebra-cycle-law.md)
- [Representation on a given base](representation-on-a-given-base.md)
- [Representability on a single base](representability-on-a-single-base.md)
- [Representability on a finite base](representability-on-a-finite-base.md)
- [The full relation algebra on a nonempty base is simple](full-relation-algebra-is-simple.md)
- [The point algebra](point-algebra.md)
- [The point algebra is a finite simple relation algebra that is representable, and only with an infinite base](point-algebra-is-representable-only-with-an-infinite-base.md)
- [Representability of finite simple relation algebras is undecidable](representability-of-finite-simple-relation-algebras-is-undecidable.md)
- [The n-frame and the frame formula of a finite simple relation algebra](frame-and-formula-of-a-relation-algebra.md)
- [Any two points of the 3-frame of a finite simple relation algebra are joined by an R₀, R₁, R₂ path](paths-in-the-3-frame-of-a-relation-algebra.md)
- [A frame formula satisfiable in a product frame makes its 3-frame a p-morphic image of a universal product S5³-frame](frame-formulas-satisfiable-in-product-frames.md)
- [The n-frame of a finite simple relation algebra is a frame for a set of formulas between Kⁿ and S5ⁿ exactly when its negated frame formula is not in the set](frames-of-relation-algebras-and-logics-between-kn-and-s5n.md)
- [A finite simple relation algebra is representable exactly when its 3-frame is a p-morphic image of a universal product S5³-frame](representability-via-universal-product-frames.md)
- [Every set of n-modal formulas between Kⁿ and S5ⁿ is undecidable for n ≥ 3](logics-between-kn-and-s5n-are-undecidable.md)
- [For n ≥ 3, no algorithm decides which finite n-frames are frames for a given set of n-modal formulas between Kⁿ and S5ⁿ](frame-problem-between-kn-and-s5n-is-undecidable.md)
- [No normal modal logic between Kⁿ and S5ⁿ is finitely axiomatizable for n ≥ 3](logics-between-kn-and-s5n-are-not-finitely-axiomatizable.md)
- [For n ≥ 3, each set of n-modal formulas between Kⁿ and S5ⁿ misses a 3-modal formula valid in every finite product frame of dimension at least 3](logics-between-kn-and-s5n-lack-the-product-finite-model-property.md)
- [Kⁿ has the finite model property for n ≥ 2](kn-has-the-finite-model-property.md)

The proof of undecidability reduces the representability problem for finite simple relation algebras, which Hirsch and Hodkinson proved undecidable. From such an algebra one computes a finite $n$-frame and a $3$-modal formula, the Yankov–Fine frame formula of its $3$-frame. For every logic in the interval, the $n$-frame is a frame for the logic exactly when the negated formula is not in the logic, exactly when the $3$-frame is the image of a p-morphism from a universal product $\mathbf{S5}^3$-frame (Lemma 5), and the last condition holds exactly when the algebra is representable (Lemma 6). The same lemmas show that no algorithm decides which finite frames are [frames for a logic in the interval](frame-problem-between-kn-and-s5n-is-undecidable.md), and non-finite axiomatizability follows, since a finite axiomatization would give a test for finite frames. For a representable finite simple relation algebra whose representations all have infinite bases, such as the point algebra, the two lemmas and the behavior of frame formulas in arbitrary product frames give, for each logic in the interval, a 3-modal formula outside it that is valid in every finite product frame of dimension at least 3, so that the logic lacks the product finite model property.

The source notes that these results answer questions 20, 22 and 24 of Gabbay and Shehtman, and that $\mathbf{K}^3$ is a natural example of an undecidable but recursively enumerable logic which has the finite model property. It recalls that results of Johnson and of Maddux in algebraic logic imply that $\mathbf{S5}^n$ is not finitely axiomatizable and is undecidable, and that Kurucz had shown $\mathbf{K}^n$ not to be finitely axiomatizable.

## Sources

R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., whose page numbers are used: Section 1, pp. 1–3 (Theorems 1 to 4, statement (∗), Lemmas 5 and 6 and the derivations of Theorems 1 to 3), Section 2, pp. 3–4, and Section 3, pp. 4–6.

A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp.: Section 3.3 (Handbook pp. 884–889), Theorem 25, p. 20 of the copy, and Section 3.4 (Handbook pp. 889–910), Definition 27, p. 21 of the copy, and Theorems 40 and 42, pp. 41–42 of the copy.

H. Andréka and R. D. Maddux, "Representations for small relation algebras", *Notre Dame Journal of Formal Logic* 35(4), 1994, pp. 550–562, [doi:10.1305/ndjfl/1040408612](https://doi.org/10.1305/ndjfl/1040408612); read in the publisher's open-access PDF on Project Euclid, whose page numbers are used: Sections 1, 3 and 4, pp. 550–556 (type #10 and its representations).

R. Hirsch, "Relation algebras of intervals", *Artificial Intelligence* 83(2), 1996, pp. 267–295, [doi:10.1016/0004-3702(95)00042-9](https://doi.org/10.1016/0004-3702(95)00042-9); read in the publisher's open-archive version on ScienceDirect, through the article page's full text of the printed pages, whose page numbers are used: Section 2, pp. 268–270.

R. Hirsch and I. Hodkinson, "Representability is not decidable for finite relation algebras", *Transactions of the American Mathematical Society* 353(4), 2001, pp. 1403–1425, [doi:10.1090/S0002-9947-99-02264-3](https://doi.org/10.1090/S0002-9947-99-02264-3); read in the published version, as the [Internet Archive copy of the AMS PDF](https://web.archive.org/web/20190502070342/https://www.ams.org/journals/tran/2001-353-04/S0002-9947-99-02264-3/S0002-9947-99-02264-3.pdf) captured on 2 May 2019: Section 3, pp. 1406–1407, and Theorem 8, p. 1423.
