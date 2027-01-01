/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.Int.Units
import MathlibExt.RepresentationTheory.AugmentationSeparation

/-!
# Tests for separation by the augmentation filtration

The units of the integers act on the integers by multiplication. For the prime three the filtration
of the whole group is constant, so it does not separate points, whereas that of the trivial subgroup
does.
-/

namespace MathlibExtTest.RepresentationTheory.AugmentationSeparation

open MathlibExt.GroupTheory MathlibExt.RepresentationTheory

/-- The units of the integers acting on the integers by multiplication. -/
private def sign : Representation ℤ ℤˣ ℤ := DistribMulAction.toModuleEnd ℤ ℤ

private theorem sign_apply (u : ℤˣ) (v : ℤ) : sign u v = u * v := rfl

example : ¬ AugmentationSeparated (3 : ℤ) sign := by
  intro h
  obtain ⟨k, hk⟩ := h 1 one_ne_zero
  suffices htop : ∀ (k : ℕ) (v : ℤ),
      v ∈ (augmentationFiltration 3 (⊤ : Subrepresentation sign) k).toSubmodule from hk (htop k 1)
  intro k
  induction k with
  | zero => exact fun v ↦ trivial
  | succ k ih =>
    intro v
    rw [augmentationFiltration_succ]
    have h := add_mem (smul_mem_augmentationStep (a := 3) (ρ := sign) (ih v))
      (sub_mem_augmentationStep (a := 3) (ρ := sign) (ih v) (-1))
    have he : (3 : ℤ) • v + (sign (-1) v - v) = v := by
      rw [sign_apply, smul_eq_mul, Units.val_neg, Units.val_one]
      ring
    rwa [he] at h

private theorem pow_dvd_of_mem (k : ℕ) (v : ℤ)
    (hv : v ∈ (augmentationFiltration 3
      (⊤ : Subrepresentation (sign.comp (⊥ : Subgroup ℤˣ).subtype)) k).toSubmodule) :
    3 ^ k ∣ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [augmentationFiltration_succ] at hv
    refine Ideal.mem_span_singleton.mp ((augmentationStep_le_iff
      (D := Ideal.span {3 ^ (k + 1)})).mpr ⟨fun w hw ↦ ?_, fun u w _ ↦ ?_⟩ hv)
    · rw [Ideal.mem_span_singleton, pow_succ', smul_eq_mul]
      exact mul_dvd_mul_left 3 (ih w hw)
    · have hu : (u : ℤˣ) = 1 := Subgroup.mem_bot.mp u.2
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hu, map_one, one_apply_eq_self, sub_self]
      exact zero_mem _

example : AugmentationSeparated (3 : ℤ) (sign.comp (⊥ : Subgroup ℤˣ).subtype) := by
  intro v hv
  refine ⟨v.natAbs, fun hmem ↦ ?_⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hv)
    (Int.natCast_dvd.mp (by exact_mod_cast pow_dvd_of_mem _ v hmem))
  exact absurd hle (not_le.mpr (Nat.lt_pow_self (by norm_num)))

private theorem sign_generated : ⨆ u : ℤˣ, (⊤ : Submodule ℤ ℤ).map (sign u) = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ Submodule.mem_iSup_of_mem 1 ⟨v, trivial, by simp⟩

example : {p : ℕ | p.Prime ∧ ¬ ∃ R : Subgroup ℤˣ, R.FiniteIndex ∧
    AugmentationSeparated (p : ℤ) (sign.comp R.subtype)}.Finite := by
  obtain ⟨n, hn⟩ := exists_centralChain_bot ℤˣ
  exact finite_setOf_not_exists_augmentationSeparated hn sign Module.Finite.fg_top sign_generated

example (k : ℕ) : Finite (ℤ ⧸ (augmentationFiltration ((3 : ℕ) : ℤ)
    (⊤ : Subrepresentation (sign.comp (⊥ : Subgroup ℤˣ).subtype)) k).toSubmodule) := by
  obtain ⟨n, hn⟩ := exists_centralChain_bot ℤˣ
  exact finite_quotient_augmentationFiltration hn
    (fun u hu ↦ by rw [Subgroup.mem_bot.mp hu, map_one]) Module.Finite.fg_top sign_generated ⊥
    (by norm_num) k

end MathlibExtTest.RepresentationTheory.AugmentationSeparation
