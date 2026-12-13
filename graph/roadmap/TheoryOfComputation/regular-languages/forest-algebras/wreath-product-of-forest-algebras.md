# Wreath product of forest algebras

The wreath product of two forest algebras is the classical wreath product of transformation monoids, with the direct product supplying the addition that the classical construction does not give.

Let $(H_1, V_1)$ and $(H_2, V_2)$ be [forest algebras](forest-algebra.md), each written with its horizontal monoid additively, with identity $0$, and its vertical monoid multiplicatively, with identity $\square$. Their *wreath product* $(H_1, V_1) \circ (H_2, V_2)$ is built as follows.

- Its horizontal monoid is the direct product $H_1 \times H_2$, with componentwise addition.
- Its vertical monoid is the set $V_1 \times V_2^{H_1}$ of pairs $(v, f)$ of an element $v \in V_1$ and a function $f \colon H_1 \to V_2$, with the product

    $$(v, f) \cdot (v', f') = (vv', f''), \qquad f''(h) = f(v'h) \cdot f'(h) \quad \text{for } h \in H_1,$$

    where $vv'$ is taken in $V_1$ and the values are multiplied in $V_2$.
- It acts by $(v, f)(h_1, h_2) = (v h_1, f(h_1) h_2)$, an action of $V_1 \times V_2^{H_1}$ on $H_1 \times H_2$ by faithful transformations.

The elements that a forest algebra requires of its vertical monoid exist here: for $(h_1, h_2) \in H_1 \times H_2$, the pair of $\square + h_1 \in V_1$ and the function constant with value $\square + h_2 \in V_2$ sends $(g_1, g_2)$ to $(g_1 + h_1, g_2 + h_2)$, so it is $\square + (h_1, h_2)$, and symmetrically for $(h_1, h_2) + \square$. The wreath product of two forest algebras is therefore a forest algebra.

The wreath product is associative, so the wreath product of a finite sequence of forest algebras is well defined, and so in particular is the *iterated wreath product* of finitely many copies of a single forest algebra.

The construction is the classical wreath product of transformation monoids, applied to forest algebras, together with the direct product as the addition of the horizontal monoid; the classical construction gives the two carriers, the action and the product of the vertical monoid, but no addition (compare [Semidirect and wreath products of transformation semigroups](../syntactic-monoids/varieties-and-algebraic-characterizations/wreath-products-of-transformation-semigroups.md), which is written for right actions). Because a forest algebra acts on the left, the order of the factors here is the reverse of the customary one: the algebra that comes first is the left-hand factor of the wreath product rather than the right-hand one.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.3 (the carriers $H_1 \times H_2$ and $V_1 \times V_2^{H_1}$, the action, the product of the vertical monoid, the faithfulness of the action, the direct product as the horizontal operation, the elements $\square + h$ and $h + \square$ and the conclusion that the wreath product is a forest algebra, its associativity and iterated wreath products, and the remark on the order of the factors).
