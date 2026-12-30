/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Augmentation

/-!
# The free DG index of a poset

A chain contributes its labeled internal vertices followed by a cut labeled by its target.
For fixed endpoints, the full labeled string determines the word of composable chains.
The boundary replaces each free letter by the empty string minus a cut at the same vertex,
with alternating signs.
The multiplicative augmentation is a homotopy equivalence on each morphism complex:
its section picks the identity on the diagonal and the direct edge on a strict interval.

## References

Background on coherent diagrams: [C. Brav and T. Dyckerhoff, *Relative Calabi–Yau structures*
(§6)][bravDyckerhoff2016relativeV1] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

open MathlibExt.DGSource MathlibExt.CategoryTheory.DGCoherentIndexModels
open MathlibExt.CategoryTheory.DGCoherentPosetIndex
open MathlibExt.Algebra.Homology.DGCyclicMixedModels

universe u

/-- Construct the actual free DG bar/cobar index, with every word and
 every chain differential fixed. -/
@[nolint defsWithUnderscore]
def dg_coherent_poset_index (k : Type u) [Field k] (J : Type u) [PartialOrder J] :
  CoherentIndexModel k J where
  category := indexCategory k J
  objects := Equiv.refl J
  cell := generatorCell k
  termIso a b r := (wordBasis k a b r).repr.toModuleIso
  word_eq {a b} w := by
    let B := wordBasis k a b w.degree
    let v : {t : Word J a b // t.degree = w.degree} := ⟨w, rfl⟩
    change B.repr _ = Finsupp.single v 1
    rw [← B.repr_self v]
    apply congrArg B.repr
    apply Subtype.ext
    exact (wordElement_val k w).trans
      (congrArg Subtype.val (Module.Basis.span_apply (wordIndependent k a b w.degree) v)).symm
  closed_arrow {a b} g := by
    apply Subtype.ext
    exact (hom_d_val k a b 0 (generatorCell k g)).trans (boundary_edge g)
  cell_boundary {a b m} g := by
    let r : ℤ := -((m + 1 : ℕ) : ℤ) + 1
    let S := space k a b r
    apply Subtype.ext
    refine (hom_d_val k a b _ (generatorCell k g)).trans ((boundary_segment g).trans ?_)
    let F (i : Fin (m + 1)) : S := degreeCast (hom k a b) (by dsimp [r]; omega)
      (generatorCell k (g.face i))
    let G (i : Fin (m + 1)) : S := @dgComp k _ J (categoryData k J).toDGCategory
      a (g.cutVertex i) b _ _ r (generatorCell k (g.prefix i)) (generatorCell k (g.suffix i))
      (by dsimp [r]; omega)
    change _ = S.subtype (∑ i, (-1 : ℤ) ^ i.val • (F i - G i))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, map_sub]
    congr 2
    · exact (degreeCast_val k (show -(m : ℤ) = r by dsimp [r]; omega)
        (generatorCell k (g.face i))).symm
    · have hc := (categoryData k J).dgComp_toDGCategory
        (X := a) (Y := g.cutVertex i) (Z := b) (p := -(i.val : ℤ)) (q := -((m - i.val : ℕ) : ℤ))
        (generatorCell k (g.prefix i)) (generatorCell k (g.suffix i)) (n := r) (by dsimp [r]; omega)
      exact (congrArg Subtype.val hc).symm

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
