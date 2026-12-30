/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpectrumRecognitionPSL27Kourovka16Problem57
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.NormNum.Prime

/-! # Tests for the recognition of `PSL(2, 7)` by its spectrum -/

open MathlibExt.GroupTheory.SpectrumRecognitionPSL27Kourovka16Problem57Wanted

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)
private abbrev PSL := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)

private theorem mk_eq_one {A : SL} (h : A = 1 ∨ A = -1) : (QuotientGroup.mk A : PSL) = 1 := by
  refine (QuotientGroup.eq_one_iff A).2 ?_
  rcases h with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_center_iff.2 fun B => by simp

private theorem mk_ne_one {A : SL} (B : SL) (h : B * A ≠ A * B) :
    (QuotientGroup.mk A : PSL) ≠ 1 := fun h1 =>
  h (Subgroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff A).1 h1) B)

private theorem pow_eq (a b c d : ZMod 7) (h : a * d - b * c = 1) :
    (!![a, b; c, d] ^ 4 = 1 ∨ !![a, b; c, d] ^ 4 = -1) ∨
      (!![a, b; c, d] ^ 3 = 1 ∨ !![a, b; c, d] ^ 3 = -1) ∨
      (!![a, b; c, d] ^ 7 = 1 ∨ !![a, b; c, d] ^ 7 = -1) := by
  revert a b c d
  decide +kernel

-- The hypothesis is satisfiable: the spectrum of `PSL(2, 7)` is `{1, 2, 3, 4, 7}`.
example : Set.range (orderOf : PSL → ℕ) = {1, 2, 3, 4, 7} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    have key : ∀ n, A ^ n = 1 ∨ A ^ n = -1 → orderOf (QuotientGroup.mk A : PSL) ∣ n := fun n h =>
      orderOf_dvd_of_pow_eq_one ((QuotientGroup.mk_pow _ A n).symm.trans (mk_eq_one h))
    have hA : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) = !![A 0 0, A 0 1; A 1 0, A 1 1] :=
      Matrix.eta_fin_two _
    have hd := pow_eq (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by rw [← Matrix.det_fin_two]; exact A.2)
    rw [← hA] at hd
    have lift : ∀ n, (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) ^ n = 1 ∨
        (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) ^ n = -1 → A ^ n = 1 ∨ A ^ n = -1 := fun n h =>
      h.imp (fun h => Subtype.ext (by simpa using h)) (fun h => Subtype.ext (by simpa using h))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hd with h | h | h
    · have h4 := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).1 (key 4 (lift 4 h))
      obtain ⟨m, hm, h4⟩ := h4
      interval_cases m <;> simp [h4]
    · rcases (Nat.dvd_prime (by norm_num)).1 (key 3 (lift 3 h)) with h3 | h3 <;> simp [h3]
    · rcases (Nat.dvd_prime (by norm_num)).1 (key 7 (lift 7 h)) with h7 | h7 <;> simp [h7]
  · let S : SL := ⟨!![0, -1; 1, 0], by decide⟩
    let T : SL := ⟨!![1, 1; 0, 1], by decide⟩
    have pow : ∀ (A : SL) (n : ℕ), A ^ n = 1 ∨ A ^ n = -1 → (QuotientGroup.mk A : PSL) ^ n = 1 :=
      fun A n h => (QuotientGroup.mk_pow _ A n).symm.trans (mk_eq_one h)
    have two : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have three : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rintro n (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, orderOf_one⟩
    · exact ⟨QuotientGroup.mk S, orderOf_eq_prime (pow _ _ (by decide +kernel))
        (mk_ne_one T (by decide +kernel))⟩
    · exact ⟨QuotientGroup.mk (S * T), orderOf_eq_prime (pow _ _ (by decide +kernel))
        (mk_ne_one T (by decide +kernel))⟩
    · refine ⟨QuotientGroup.mk (S * T * S * T⁻¹), ?_⟩
      refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) (pow _ _ (by decide +kernel))
      exact mk_ne_one (A := (S * T * S * T⁻¹) ^ 2) T (by decide +kernel)
        ((QuotientGroup.mk_pow _ _ 2).trans h)
    · exact ⟨QuotientGroup.mk T, orderOf_eq_prime (pow _ _ (by decide +kernel))
        (mk_ne_one S (by decide +kernel))⟩

-- A group with this spectrum is finite, although finiteness is not assumed.
example (G : Type) [Group G] (h : Set.range (orderOf : G → ℕ) = {1, 2, 3, 4, 7}) : Finite G := by
  obtain ⟨e⟩ := spectrumRecognizesPSL27_holds G h
  exact Finite.of_equiv _ e.symm.toEquiv

-- It is also simple.
example (G : Type) [Group G] (h : Set.range (orderOf : G → ℕ) = {1, 2, 3, 4, 7}) :
    IsSimpleGroup G := by
  obtain ⟨e⟩ := spectrumRecognizesPSL27_holds G h
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod 7) (by simp)
  exact e.isSimpleGroup
