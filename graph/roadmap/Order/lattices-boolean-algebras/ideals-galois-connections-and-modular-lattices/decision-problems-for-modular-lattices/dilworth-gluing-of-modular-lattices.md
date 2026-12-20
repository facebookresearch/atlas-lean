# Dilworth gluing of modular lattices

Let $A$ and $B$ be modular lattices. Let $F$ be a nonempty upward-closed subset of $A$ closed under binary meets, and let $I$ be a nonempty downward-closed subset of $B$ closed under binary joins. Thus $F$ is a filter and $I$ an ideal. Suppose $h:F\to I$ is a bijection with $u\le_A v$ if and only if $h(u)\le_B h(v)$ for all $u,v\in F$.

Take disjoint copies of $A$ and $B$ and identify each $u\in F$ with $h(u)\in I$, making no other identifications. On the resulting set put $x\le y$ when there is a finite chain from $x$ to $y$ in which every step is an inequality in one of the two copies. Equivalently, take the transitive closure of the union of the two orders.

This relation is a partial order and makes the resulting set a modular lattice.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Partially ordered set](../../../ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- `Order.PFilter`, `Order.Ideal`, `OrderIso` and `Relation.TransGen` for the filter, ideal, identification and chain relation.

## Proof depends on

- [Order duality on a type](../../../ordered-sets/order-constructions-on-types/order-duality-on-a-type/order-duality-on-a-type.md): reversing the orders exchanges the two sides.
- `Order.PFilter.inf_mem` and `Order.Ideal.sup_mem` for the operations on the common part, and `sup_inf_assoc_of_le` for the modular identity in each piece.

## Sources

- Alan Day and Ralph Freese, *The Role of Gluing Constructions in Modular Lattice Theory*, in *The Dilworth Theorems*, Birkhäuser Boston (1990), 251–260, [p. 252, first two paragraphs](https://math.hawaii.edu/~ralph/Preprints/DayFreese-Gluing.pdf#page=2).
- Mathlib, [order filters](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/PFilter.lean#L40-L46) and [their meets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/PFilter.lean#L139-L141), [order ideals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean#L61-L69) and [their joins](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean#L338-L341), [order isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Hom/Basic.lean#L102-L105), [transitive closure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Relation.lean#L32-L33) and [the modular law and its dual](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/ModularLattice.lean#L162-L176).
