/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.PartialTotalCoordinates
public import MathlibExt.Algebra.Homology.FirstQuadrantTotal

public meta import Lean.Elab.Tactic.Omega

/-!
# Degreewise retractions of the canonical partial-total inclusion

For a first-quadrant bicomplex in a preadditive category with a zero object and finite
coproducts, the canonical inclusion of a partial total admits a retraction in every degree.
The retraction retains cells in horizontal degrees at most the cut and kills the others.
It is degreewise data, without a chain-map assertion. Once the cut contains the total degree,
the same inclusion is an isomorphism; no abelian hypothesis is needed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The degreewise retraction to the canonical partial total, retaining exactly the cells
with horizontal index at most the cut. -/
noncomputable def totalToPartialTotal (p n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ⟶ (K.partialTotal p).X n :=
  K.totalDesc (fun i j hij =>
    if hi : i ≤ p then K.partialTotalComponent p ⟨i, Nat.lt_succ_of_le hi⟩ j n hij
    else 0)

/-- Each full-total cell has its retained partial-total coordinate, or zero outside the cut. -/
@[reassoc]
theorem ιTotal_totalToPartialTotal (p n i j : ℕ) (hij : i + j = n) :
    K.ιTotal (ComplexShape.down ℕ) i j n hij ≫ totalToPartialTotal K p n =
      if hi : i ≤ p then K.partialTotalComponent p ⟨i, Nat.lt_succ_of_le hi⟩ j n hij
      else 0 :=
  K.ι_totalDesc _ i j hij

/-- The canonical partial-total inclusion followed by its degreewise retraction is identity. -/
theorem partialTotalι_f_comp_totalToPartialTotal (p n : ℕ) :
    (K.partialTotalι p).f n ≫ totalToPartialTotal K p n =
      𝟙 ((K.partialTotal p).X n) := by
  apply partialTotal_degree_hom_ext K p n
  intro i j hij
  rw [← Category.assoc, K.partialTotalComponent_comp_partialTotalι,
    ιTotal_totalToPartialTotal, dite_eq_left (Nat.le_of_lt_succ i.2)]
  exact (Category.comp_id _).symm

/-- Split-monomorphism data for each degree of the canonical partial-total inclusion. -/
noncomputable def partialTotalι_f_splitMono (p n : ℕ) :
    SplitMono ((K.partialTotalι p).f n) where
  retraction := totalToPartialTotal K p n
  id := partialTotalι_f_comp_totalToPartialTotal K p n

/-- When n≤p, every full-total degree-n cell is retained by the degreewise retraction. -/
theorem totalToPartialTotal_comp_partialTotalι_f_of_le (p n : ℕ) (h : n ≤ p) :
    totalToPartialTotal K p n ≫ (K.partialTotalι p).f n =
      𝟙 ((K.total (ComplexShape.down ℕ)).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  change i + j = n at hij
  have hi : i ≤ p := by omega
  rw [← Category.assoc, ιTotal_totalToPartialTotal, dite_eq_left hi,
    K.partialTotalComponent_comp_partialTotalι]
  exact (Category.comp_id _).symm

/-- The canonical partial-total inclusion is a degree-n isomorphism once n≤p, under
preadditivity and finite coproducts alone. Its inverse is the explicit retained-cell retraction. -/
noncomputable def partialTotalXIsoOfLE (p n : ℕ) (h : n ≤ p) :
    (K.partialTotal p).X n ≅ (K.total (ComplexShape.down ℕ)).X n where
  hom := (K.partialTotalι p).f n
  inv := totalToPartialTotal K p n
  hom_inv_id := partialTotalι_f_comp_totalToPartialTotal K p n
  inv_hom_id := totalToPartialTotal_comp_partialTotalι_f_of_le K p n h

end HomologicalComplex₂

end
