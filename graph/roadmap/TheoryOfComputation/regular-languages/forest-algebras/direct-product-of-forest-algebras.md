# The direct product of forest algebras embeds in their wreath product

The componentwise product of two forest algebras sits inside their wreath product either way round, so a single wreath product recognizes the union and the intersection of two recognized languages.

Let $(H_1, V_1)$ and $(H_2, V_2)$ be [forest algebras](forest-algebra.md). Their *direct product* is the forest algebra $(H_1 \times H_2, V_1 \times V_2)$ with componentwise addition and composition and the componentwise action $(v_1, v_2)(h_1, h_2) = (v_1 h_1, v_2 h_2)$. An *embedding* of forest algebras is an injective morphism.

**Lemma.** The direct product of $(H_1, V_1)$ and $(H_2, V_2)$ embeds in the [wreath product](wreath-product-of-forest-algebras.md) $(H_1, V_1) \circ (H_2, V_2)$, and likewise in $(H_2, V_2) \circ (H_1, V_1)$. Consequently, if the forest languages $L_1, L_2 \subseteq H_A$ are [recognized](syntactic-forest-algebra.md) by $(H_1, V_1)$ and by $(H_2, V_2)$ respectively, then $L_1 \cup L_2$ and $L_1 \cap L_2$ are both recognized by $(H_1, V_1) \circ (H_2, V_2)$.

## Depends on

- [Forest algebra](forest-algebra.md)
- [Wreath product of forest algebras](wreath-product-of-forest-algebras.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Proof depends on

- [Forest algebra](forest-algebra.md)
- [Wreath product of forest algebras](wreath-product-of-forest-algebras.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.3, the paragraph after the construction of the wreath product (the properties of the wreath product of transformation semigroups and monoids carry over: the direct product of two forest algebras embeds in their wreath product in either direction, and in consequence the union and the intersection of languages recognized by $(H_1, V_1)$ and $(H_2, V_2)$ are recognized by $(H_1, V_1) \circ (H_2, V_2)$), and Section 4.3 again for the direct product as the horizontal operation of the wreath product.
