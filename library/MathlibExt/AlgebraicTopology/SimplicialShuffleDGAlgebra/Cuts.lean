/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Refinement
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort

/-!
# Intermediate subsets in an iterated shuffle

Between two nested subsets, choosing `p` steps of their difference is equivalent to choosing
an intermediate subset that adds `p` elements to the smaller one.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

variable {n m : ℕ} (S T : Finset (Fin n)) (h : (T \ S).card = m)

/-- Enumeration of the steps added in the interval from `S` to `T`. -/
abbrev stepEmb := (T \ S).orderEmbOfFin h

/-- The intermediate subset reached after taking the steps indexed by `s`. -/
def cut (s : Finset (Fin m)) := S ∪ s.map (stepEmb S T h).toEmbedding

private lemma step_subset (s : Finset (Fin m)) : s.map (stepEmb S T h).toEmbedding ⊆ T \ S := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.orderEmbOfFin_mem _ _ j

/-- The intermediate subset lies between the two endpoints. -/
lemma cut_subsets (hst : S ⊆ T) (s : Finset (Fin m)) : S ⊆ cut S T h s ∧ cut S T h s ⊆ T :=
  ⟨Finset.subset_union_left,
    Finset.union_subset hst ((step_subset S T h s).trans Finset.sdiff_subset)⟩

/-- The steps added before the intermediate subset are those indexed by `s`. -/
lemma cut_sdiff_left (s : Finset (Fin m)) :
    cut S T h s \ S = s.map (stepEmb S T h).toEmbedding := by
  ext i
  simp only [cut, Finset.mem_sdiff, Finset.mem_union]
  have hb := @step_subset _ _ S T h s i
  grind

/-- Steps after the intermediate subset are indexed by the complementary shuffle block. -/
lemma right_sdiff_cut (s : Finset (Fin m)) :
    T \ cut S T h s = sᶜ.map (stepEmb S T h).toEmbedding := by
  change _ = (Finset.univ \ s).map _
  rw [Finset.map_sdiff, Finset.map_orderEmbOfFin_univ]
  ext i
  simp [cut, and_assoc, not_or]

/-- Sum over all intermediate subsets, provided terms outside the specified ranks vanish. -/
lemma sum_cuts {M : Type*} [AddCommMonoid M] (p : ℕ) (g : Finset (Fin n) → M)
    (hg : ∀ U, ¬ (S ⊆ U ∧ U ⊆ T ∧ (U \ S).card = p) → g U = 0) :
    (∑ s : {s : Finset (Fin m) // s.card = p}, g (cut S T h s.val)) = ∑ U, g U := by
  apply Finset.sum_of_injOn (fun s : {s : Finset (Fin m) // s.card = p} ↦ cut S T h s.val)
  · intro a _ b _ he
    apply Subtype.ext
    apply Finset.map_injective (stepEmb S T h).toEmbedding
    simpa only [cut_sdiff_left] using congrArg (fun U ↦ U \ S) he
  · intro a _
    exact Finset.mem_univ _
  · intro U _ hnot
    apply hg
    rintro ⟨h₁, h₂, hcard⟩
    have hsub : U \ S ⊆ (Finset.univ : Finset (Fin m)).map (stepEmb S T h).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact Finset.sdiff_subset_sdiff h₂ (by rfl)
    obtain ⟨v, _, hv⟩ := Finset.subset_map_iff.mp hsub
    have hvp : v.card = p := by simpa [hv] using hcard
    apply hnot
    exact ⟨⟨v, hvp⟩, Finset.mem_univ _, (congrArg (S ∪ ·) hv.symm).trans
      (Finset.union_sdiff_of_subset h₁)⟩
  · intro _ _
    rfl

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
