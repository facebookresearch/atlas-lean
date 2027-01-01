/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.FreeGroup.Reduce
import MathlibExt.GroupTheory.GroupGrowthFreeQuotient
import MathlibExt.GroupTheory.GroupGrowthGenerators

/-!
# Word lengths in free groups of finite rank

The number of elements of bounded length in a free group of finite rank, and the length of the
image of an element under a homomorphism of free groups.
-/

namespace MetaMathlibExt.FreeGroupBall.Internal

open FreeGroup Group.Generators

variable {n m : ℕ}

-- The free generators as a generating family.
private def gens (m : ℕ) : Group.Generators (FreeGroup (Fin m)) (Fin m) :=
  ofFreeGroupHom (MonoidHom.id _) Function.surjective_id

private theorem wordProd_gens (l : List (Fin m × Bool)) : (gens m).wordProd l = mk l := by
  simp [gens, wordProd]

private theorem wordLength_gens (g : FreeGroup (Fin m)) : (gens m).wordLength g = g.norm := by
  apply le_antisymm
  · exact ((gens m).wordLength_le_iff g).2 ⟨g.toWord, le_rfl, (wordProd_gens _).trans mk_toWord⟩
  · obtain ⟨l, hl, rfl⟩ := (gens m).exists_isGeodesic g
    rw [hl.eq, wordProd_gens]
    exact norm_mk_le

-- Balls in free groups of finite rank are finite.
public theorem ball_finite (m C : ℕ) : {g : FreeGroup (Fin m) | g.norm ≤ C}.Finite := by
  have h := finite_wordLength_le (gens m) C
  simp only [wordLength_gens] at h
  exact Set.toFinite _

-- The free group of rank `m` has at most `(2 * m + 1) ^ C` elements of length at most `C`.
public theorem ncard_norm_le (m C : ℕ) :
    {g : FreeGroup (Fin m) | g.norm ≤ C}.ncard ≤ (2 * m + 1) ^ C := by
  have h := (growth_le_freeGroup_growth (gens m) C).2
  change (gens m).growth C ≤ _ at h
  simp only [growth, wordLength_gens, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

-- If a homomorphism maps the generators to elements of length at most `A`, then it multiplies
-- lengths at most by `A`.
public theorem norm_hom_le (θ : FreeGroup (Fin n) →* FreeGroup (Fin m)) {A : ℕ}
    (hA : ∀ i, (θ (of i)).norm ≤ A) (x : FreeGroup (Fin n)) : (θ x).norm ≤ A * x.norm := by
  have h := wordLength_map_wordProd_le_mul (gens m) (gens n) θ A
    (fun i => (wordLength_gens _).trans_le (hA i)) x.toWord
  rwa [wordProd_gens, mk_toWord, wordLength_gens] at h

end MetaMathlibExt.FreeGroupBall.Internal
