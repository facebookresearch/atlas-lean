/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.IdempotentFactorLength
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace BallantineLengthExamples

open Module LinearMap

/-- The factors must be idempotent and have the same rank as the product. -/
private abbrev HasLength {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : End K V) (k : ℕ) : Prop :=
  ∃ L : List (End K V), L.length = k ∧ L.prod = A ∧
    ∀ P ∈ L, P * P = P ∧ finrank K (range P) = finrank K (range A)

private lemma length_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : End K V) {k : ℕ} (hk : 0 < k) :
    HasLength A k ↔ finrank K (range (1 - A)) ≤ k * finrank K (ker A) :=
  A.exists_idempotent_product_iff_rank_sub_le hk

private abbrev F3 := ZMod 3
private abbrev F2 := ZMod 2
private abbrev V3 := (Fin 2 → F3) × (Fin 3 → F3)
private abbrev V2 := F2 × F2

/-- In block coordinates, `(x,y) ↦ (0,-y)`, i.e. `diag(0,0,2,2,2)` over `F₃`. -/
private def diagF3 : End F3 V3 :=
  (-(inr F3 (Fin 2 → F3) (Fin 3 → F3))).comp (snd F3 _ _)

private lemma neg_sub_neg_neg (t : F3) : -t - -(-t) = t := by
  exact (by decide : ∀ s : F3, -s - -(-s) = s) t

private lemma diagF3_sizes : finrank F3 (range diagF3) = 3 ∧ finrank F3 (ker diagF3) = 2 ∧
    finrank F3 (range (1 - diagF3)) = 5 := by
  have hdim : finrank F3 V3 = 5 := by simp [V3, finrank_prod]
  have hr : finrank F3 (range diagF3) = 3 := by
    rw [diagF3, range_comp_of_range_eq_top _ (range_eq_top.mpr snd_surjective),
      range_neg, finrank_range_of_inj inr_injective, finrank_pi, Fintype.card_fin]
  have hs : range (1 - diagF3) = ⊤ := by
    apply range_eq_top.mpr
    rintro ⟨u, v⟩
    refine ⟨(u, -v), Prod.ext ?_ ?_⟩
    · change u - -(0 : Fin 2 → F3) = u
      simp
    · funext i
      exact neg_sub_neg_neg (v i)
  refine ⟨hr, ?_, ?_⟩
  · have h := finrank_range_add_finrank_ker diagF3
    omega
  · rw [hs, finrank_top]
    exact hdim

-- The nonintegral threshold is `⌈5 / 2⌉ = 3`, not `2`.
example :
    HasLength diagF3 3 ∧ ¬ HasLength diagF3 2 := by
  obtain ⟨_, hker, hdiff⟩ := diagF3_sizes
  rw [length_iff diagF3 (by decide : 0 < 3), length_iff diagF3 (by decide : 0 < 2), hker, hdiff]
  decide

/-- A square-zero Jordan block, `(x,y) ↦ (y,0)`, in characteristic two. -/
private def nilF2 : End F2 V2 := (inl F2 F2 F2).comp (snd F2 F2 F2)

example : nilF2 ≠ 0 ∧ nilF2 * nilF2 = 0 := by
  constructor
  · intro h
    have he := congrArg (fun f : End F2 V2 => (f (0, 1)).1) h
    exact one_ne_zero (show (1 : F2) = 0 from he)
  · apply LinearMap.ext
    intro x
    rfl

private lemma nilF2_sizes : finrank F2 (range nilF2) = 1 ∧ finrank F2 (ker nilF2) = 1 ∧
    finrank F2 (range (1 - nilF2)) = 2 := by
  have hdim : finrank F2 V2 = 2 := by simp [V2, finrank_prod]
  have hr : finrank F2 (range nilF2) = 1 := by
    rw [nilF2, range_comp_of_range_eq_top _ (range_eq_top.mpr snd_surjective),
      finrank_range_of_inj inl_injective, Module.finrank_self]
  have hs : range (1 - nilF2) = ⊤ := by
    apply range_eq_top.mpr
    rintro ⟨u, v⟩
    refine ⟨(u + v, v), Prod.ext ?_ ?_⟩
    · exact add_sub_cancel_right u v
    · exact sub_zero v
  refine ⟨hr, ?_, ?_⟩
  · have h := finrank_range_add_finrank_ker nilF2
    omega
  · rw [hs, finrank_top]
    exact hdim

-- The nilpotent needs two factors, and two suffice.
example :
    HasLength nilF2 2 ∧ ¬ HasLength nilF2 1 := by
  obtain ⟨_, hker, hdiff⟩ := nilF2_sizes
  rw [length_iff nilF2 (by decide : 0 < 2), length_iff nilF2 (by decide : 0 < 1), hker, hdiff]
  decide

/-- Multiplication by `-1` on the one-dimensional space `F₃`. -/
private def negF3 : End F3 F3 := -LinearMap.id

private lemma negF3_sizes : finrank F3 (range negF3) = 1 ∧ finrank F3 (ker negF3) = 0 ∧
    finrank F3 (range (1 - negF3)) = 1 := by
  have hs : range (1 - negF3) = ⊤ := by
    exact range_eq_top.mpr fun t => ⟨-t, neg_sub_neg_neg t⟩
  rw [hs, negF3, range_neg, ker_neg, range_id, ker_id]
  simp

example : Function.Bijective negF3 ∧ negF3 ≠ 1 := by
  refine ⟨⟨neg_injective, fun t => ⟨-t, neg_neg t⟩⟩, ?_⟩
  intro h
  exact (by decide : -(1 : F3) ≠ 1) (congrArg (fun f : End F3 F3 => f 1) h)

-- A nonsingular nonidentity has no positive factor length.
example {k : ℕ} (hk : 0 < k) :
    ¬ HasLength negF3 k := by
  obtain ⟨_, hker, hdiff⟩ := negF3_sizes
  rw [length_iff negF3 hk, hker, hdiff]
  simp

-- The lower bound three still applies when the ranks of the factors are unrestricted.
example : IsLeast {k : ℕ | 0 < k ∧ ∃ L : List (End F3 V3), L.length = k ∧ L.prod = diagF3 ∧
    ∀ P ∈ L, P * P = P} 3 := by
  obtain ⟨_, hker, hdiff⟩ := diagF3_sizes
  have hsing : ¬ IsUnit diagF3 := by
    intro hu
    rw [diagF3.isUnit_iff_ker_eq_bot.mp hu, finrank_bot] at hker
    omega
  simpa only [hker, hdiff, show (5 : ℕ) ⌈/⌉ 2 = 3 by decide] using
    (diagF3.isLeast_idempotent_product_length hsing).1

-- The invertible exception has every positive length, not just length one.
example : HasLength (1 : End F2 V2) 4 := by
  apply (length_iff (1 : End F2 V2) (by decide : 0 < 4)).mpr
  rw [sub_self, range_zero, finrank_bot]
  exact Nat.zero_le _

end BallantineLengthExamples
