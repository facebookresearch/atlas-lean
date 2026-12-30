/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.ShafarevichRelationRank

/-!
# Tests for the unramified pro-p relation bound
-/

open NumberField MathlibExt.NumberTheory.ShafarevichRelationRank
open MathlibExt.NumberTheory.ShafarevichRelationRankWanted.NumberTheory

section

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

example : CompactSpace (MaxUnramifiedProPGaloisGroup F p) := inferInstance

example : TotallyDisconnectedSpace (MaxUnramifiedProPGaloisGroup F p) := inferInstance

example : IsTopologicalGroup (MaxUnramifiedProPGaloisGroup F p) := inferInstance

example : IsGalois F (maximalUnramifiedProPF F p) := isGalois_maximalUnramifiedProPF F p

example : weight F p ∅ = Module.finrank ℚ F := by simp [weight]

example : UnramifiedOutside F p F ∅ (fun _ => 1) := fun _ _ _ _ _ _ => rfl

example (hp : Odd p) : H2Finite p (MaxUnramifiedProPGaloisGroup F p) :=
  (shafarevich_relation_rank_bound F p hp).1

example : (0 : Additive (MaxUnramifiedProPGaloisGroup F p) →+ ZMod p) ∈
    contHom p (MaxUnramifiedProPGaloisGroup F p) := Submodule.zero_mem _

end

example : relationRank 3 (MaxUnramifiedProPGaloisGroup ℚ 3) ≤
    generatorRank (MaxUnramifiedProPGaloisGroup ℚ 3) := by
  have hζ : ¬ ∃ ζ : ℚ, IsPrimitiveRoot ζ 3 := by
    rintro ⟨ζ, hζ⟩
    apply hζ.ne_one (by decide)
    have ho : Odd (3 : ℕ) := ⟨1, rfl⟩
    exact ho.pow_injective (hζ.pow_eq_one.trans (one_pow _).symm)
  have h := InfinitePlace.card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at h
  have he : InfinitePlace.nrRealPlaces ℚ + InfinitePlace.nrComplexPlaces ℚ - 1 = 0 := by omega
  simpa only [he, ite_eq_right hζ, add_zero] using
    (shafarevich_relation_rank_bound ℚ 3 ⟨1, rfl⟩).2

example (G : Type) [Group G] : Translates (MonoidHom.id G) (fun _ => (1 : ZMod 3)) :=
  fun _ _ _ => ⟨rfl, rfl⟩

example : ¬Translates (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2))
    (fun x => ((x.toAdd.val : ℕ) : ZMod 3)) := by
  intro h
  have e := (h (.ofAdd 1) (.ofAdd 1) rfl).1
  exact (by decide : ¬ (((1 + 1 : ZMod 2).val : ZMod 3) - ((1 : ZMod 2).val : ZMod 3) =
    ((1 : ZMod 2).val : ZMod 3) - ((0 : ZMod 2).val : ZMod 3))) e

example : Units.mk0 (4 : ℚ) (by decide) ∈ Saturation.pPowers 2 (⊤ : Subgroup ℚˣ) := by
  refine ⟨Units.mk0 (2 : ℚ) (by decide), Subgroup.mem_top _, Units.ext ?_⟩
  change (2 : ℚ) ^ 2 = 4
  norm_num
