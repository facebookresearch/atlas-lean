# A domino system tiles some square torus exactly when its radius-2 sentence is satisfiable

Let $\mathcal D$ be a [domino system](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md). There is an integer $m \ge 1$ such that $\mathcal D$ tiles $\mathbb Z_m \times \mathbb Z_m$ if and only if the [radius-$2$ sentence](radius-2-domino-sentence.md) $\varphi^{2\text{-}\mathrm{loc}}_{\mathcal D}$ is satisfied by some [$2$-data structure](../local-first-order-logic-with-data.md), whose universe is finite and nonempty by definition.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)
- [The radius-2 sentence of a domino system](radius-2-domino-sentence.md)

## Proof depends on

- [The 2-view of a node with one diagonal comparison](radius-2-view-with-one-diagonal-comparison.md): the 2-view of $x$ consists of the nodes $b$ with $f_1(b)=f_1(x)$, $f_2(b)=f_1(x)$ or $f_2(b)=f_2(x)$, with their own data values, so each clause of $\psi_{\mathcal D}(x)$ speaks about these nodes of the whole structure.
- [Labellings of commuting permutations give torus tilings](labellings-of-commuting-permutations-give-torus-tilings.md), for the tiling read off a model: two commuting permutations of a finite nonempty set with a compatible domino labelling give a tiling of some square torus.
- A finite set contained in its image under a map has that image as itself (Mathlib, `Finset.card_image_le`, `Finset.eq_of_subset_of_card_le`), and a surjective map of a finite set to itself is injective (Mathlib, `Finite.injective_iff_surjective`).
- The positions of $\mathbb Z_m\times\mathbb Z_m$ are coded injectively by natural numbers, for instance $(i,j)\mapsto im+j$ (plain text).
- [Tilings of a square torus are labellings of its two shifts](tilings-of-a-square-torus-label-its-two-shifts.md), for the model built from a tiling: the shifts $p\mapsto p+e_1$ and $p\mapsto p+e_2$ of $\mathbb Z_m\times\mathbb Z_m$ are commuting permutations, and a tiling is exactly a labelling with $(t(p),t(p+e_1))\in D_H$ and $(t(p),t(p+e_2))\in D_V$, read at $p-e_1$ and $p-e_2$ for the incoming constraints at $p$; the inverse shifts are $p\mapsto p-e_1$ and $p\mapsto p-e_2$ (plain text).
- [The range of a function on a finite type is finite](../../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-range.md): the set of first data values, the range of $f_1$ on the finite universe, is finite, and it is nonempty as the universe is (Mathlib, `Set.range_nonempty`).
- In the model, clause 2 gives the existence of an h-node and of a v-node with first value $p$, and clause 3 the uniqueness of their second data value, which together define $h(p)$ and $v(p)$; a bijective map of $X$ to itself is a permutation (Mathlib, `Equiv.ofBijective`).

## Expansion

- Formalize the statement, derived here.

## Sources

- ATLAS, [Local first-order logic with data](../local-first-order-logic-with-data.md) and [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), for the definitions only. The equivalence is derived here.
