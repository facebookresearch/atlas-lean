/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.RecursivelyPresentedSolubleEmbeddingKourovka5Problem46

/-!
# The embedding theorem for recursively presented soluble groups

The conclusion of the embedding theorem forces solubility, so its solubility hypothesis cannot be
dropped, and the theorem applies to a group of order two.
-/

open MathlibExt.GroupTheory.RecursivelyPresentedSolubleEmbeddingKourovka5Problem46Wanted

example : recursivelyPresentedSolubleEmbeds := recursivelyPresentedSolubleEmbeds_holds

-- A group that embeds in one of the ambient groups of the theorem is soluble.
example (G : Type) [Group G] (n k : ℕ) (R : List (List (Fin k × Bool))) (H : Type) [Group H]
    (ψ : FreeGroup (Fin k) →* H) (hψ : Function.Surjective ψ)
    (hker : ψ.ker = Subgroup.normalClosure {w | ∃ l ∈ R, w = FreeGroup.mk l} ⊔
      Subgroup.derivedSeries (FreeGroup (Fin k)) n)
    (f : G →* H) (hf : Function.Injective f) : Group.IsSolvable G := by
  have hH : Group.IsSolvable H := by
    refine (Group.isSolvable_def H).2 ⟨n, ?_⟩
    rw [← Subgroup.map_derivedSeries_eq hψ, Subgroup.map_eq_bot_iff, hker]
    exact le_sup_right
  exact Group.isSolvable_of_isSolvable_injective hf

-- The hypotheses hold for the group of order two on one generator, whose relators are the words of
-- even length.
example : ∃ (n k : ℕ) (R : List (List (Fin k × Bool))) (H : Type) (_ : Group H)
    (ψ : FreeGroup (Fin k) →* H), Function.Surjective ψ ∧
      ψ.ker = Subgroup.normalClosure {w | ∃ l ∈ R, w = FreeGroup.mk l} ⊔
        Subgroup.derivedSeries (FreeGroup (Fin k)) n ∧
      ∃ f : Multiplicative (ZMod 2) →* H, Function.Injective f := by
  let φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  have hφ : ∀ w, φ (FreeGroup.mk w) = Multiplicative.ofAdd (w.length : ZMod 2) := fun w ↦ by
    rw [FreeGroup.lift_mk]
    induction w with
    | nil => rfl
    | cons a w ih =>
      have ha : cond a.2 (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 1)⁻¹ =
          Multiplicative.ofAdd 1 := by
        cases a.2 <;> decide
      rw [List.map_cons, List.prod_cons, ih, ha, ← ofAdd_add, List.length_cons, Nat.cast_succ,
        add_comm]
  refine recursivelyPresentedSolubleEmbeds_holds _ 1 φ (fun z ↦ ?_) ?_ inferInstance
  · exact ⟨FreeGroup.mk (List.replicate (Multiplicative.toAdd z).val (0, true)), by
      rw [hφ, List.length_replicate, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
  · have h : PrimrecPred fun w : List (Fin 1 × Bool) ↦ w.length % 2 = 0 :=
      Primrec.eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
        (Primrec.const 0)
    refine h.computablePred.to_re.of_eq fun w ↦ ?_
    rw [hφ, ofAdd_eq_one, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
