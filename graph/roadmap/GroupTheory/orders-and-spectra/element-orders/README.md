# Element orders

For the definition, see [Order of an element of a group](order-of-an-element.md). The divisibility criterion for powers equal to the identity is [The integer powers of a group element that equal the identity are the multiples of its order](../element-order-divides-exponent.md); counts of elements of each order in cyclic groups are in [Counts of elements of each order](../counts-of-elements-of-each-order/README.md); the other standard facts (the order of a cyclic subgroup, orders of powers and products, and the exponent) are Mathlib declarations, linked below.

- [Orders of the two generators and their product in a cyclic free product](orders-in-a-free-product-of-two-finite-cyclic-groups.md)
- [Exact orders of the standard elements in a triangle group](exact-element-orders-in-a-triangle-group.md)
- [The order of the image of an element divides its order](order-of-the-image-of-an-element-divides-its-order.md)
- [Order of an element of a group](order-of-an-element.md)
- [Bijectivity of a coprime power map](coprime-power-map.md)
- [Element orders in a coset modulo an abelian normal subgroup](orders-in-a-coset-modulo-an-abelian-subgroup.md)
- [Powers in a coset as products of conjugates](powers-in-a-coset-as-products-of-conjugates.md)
- [A coprime power preserves the order of a monoid element](order-of-a-coprime-power.md)
- [When the order of a monoid element is a power of a prime](exists-order-of-eq-prime-pow-iff.md)
- [Subgroup bounds for the minimum element order](subgroup-bounds-for-the-minimum-element-order/README.md)
- [A cyclic subgroup index bound from the cyclic-comparison ratio](cyclic-comparison-forces-small-index.md)
- [Multiplication by an integer coprime to the group order is a bijection](multiplication-by-a-coprime-integer-is-bijective.md)

## In Mathlib

- [The order of an element is the order of the subgroup it generates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/QuotientGroup.lean#L160 "Nat.card_zpowers")
- [The order of an element of a finite group divides the order of the group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L1185 "orderOf_dvd_natCard")
- [In a finite group, every element raised to the order of the group is the identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L1207 "pow_card_eq_one'")
- [Order of a power of an element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L400 "orderOf_pow'")
- [Order of a product of commuting elements of coprime orders](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L468 "Commute.orderOf_mul_eq_mul_orderOf_of_coprime")
- [Exponent of a group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Exponent.lean#L72 "Monoid.exponent")
- [For $n \ge 1$, the exponent divides $n$ if and only if every element order divides $n$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Exponent.lean#L226 "Monoid.exponent_dvd")
- [Element orders in cosets of a normal cyclic Sylow subgroup](orders-in-cyclic-sylow-cosets.md)
- [Sum of element orders in a semidirect product with a cyclic Sylow kernel](semidirect-product-cyclic-sylow-order-sum.md)
