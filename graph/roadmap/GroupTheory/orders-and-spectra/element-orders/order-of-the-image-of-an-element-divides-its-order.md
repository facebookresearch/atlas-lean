# The order of the image of an element divides its order

Let $G$ and $H$ be [monoids](../../semigroups-and-monoids/monoid-structure-and-transport/monoids/README.md), and let $\alpha\colon G\to H$ preserve multiplication and the identity. Write $o(x)$ for the [order](order-of-an-element.md) of an element $x$, with $o(x)=0$ for elements of infinite order. Then $o(\alpha(g))\mid o(g)$ for every $g\in G$.

In particular, if $\alpha$ is a [homomorphism](../../semigroups-and-monoids/group-homomorphism.md) of [groups](../../group-basics/group.md) and $g$ has finite order $n$, then $\alpha(g)$ has finite order dividing $n$.

## Sources

- The mathlib Community, *mathlib4*, [`orderOf_map_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L321-L325) in `Mathlib.GroupTheory.OrderOfElement`. In the same module, `orderOf_eq_zero_iff` gives the zero convention and `MonoidHom.isOfFinOrder` states preservation of finite order.
- For the group case: J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 2, Example 2.10(a), p. 36 (not read; unverified).
