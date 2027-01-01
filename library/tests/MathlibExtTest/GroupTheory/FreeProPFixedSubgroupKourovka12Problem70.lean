/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeProPFixedSubgroupKourovka12Problem70
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Tests for fixed subgroups of automorphisms of free pro-`p` groups

The trivial group is free pro-`p` of rank `0` and the additive group of the `p`-adic integers is
free pro-`p` of rank `1`, while a group of order two is not free pro-`2` of rank `1`. Inversion on
the `2`-adic integers is an automorphism of order two to which the theorem applies.
-/

open MathlibExt.GroupTheory.FreeProPFixedSubgroupKourovka12Problem70Wanted
open Multiplicative

example (p : ℕ) : IsFreeProPOn p 0 Unit Fin.elim0 :=
  ⟨⟨inferInstance, inferInstance, inferInstance, fun N _ _ => ⟨0, by
      rw [pow_zero, Subgroup.index_eq_one]
      exact Subsingleton.elim _ _⟩⟩,
    Subsingleton.elim _ _, fun _ _ _ _ _ => ⟨1, by simp, fun i => i.elim0⟩⟩

-- A character of order four cannot be defined on the generator of a group of order two.
example [TopologicalSpace (Multiplicative (ZMod 2))]
    [IsTopologicalGroup (Multiplicative (ZMod 2))] :
    ¬ IsFreeProPOn 2 1 (Multiplicative (ZMod 2)) fun _ => ofAdd 1 := by
  rintro ⟨-, -, h⟩
  obtain ⟨φ, -, hφ⟩ := h (Multiplicative (ZMod 4)) (IsPGroup.of_card (n := 2) (by simp))
    fun _ => ofAdd 1
  have h1 : φ (ofAdd 1 ^ 2) = ofAdd 1 ^ 2 := by rw [map_pow, hφ 0]
  have h2 : (ofAdd 1 ^ 2 : Multiplicative (ZMod 2)) = 1 := by decide
  rw [h2, map_one] at h1
  exact absurd h1 (by decide)

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- Reduction modulo `p ^ k` as a homomorphism of multiplicative groups. -/
private noncomputable def reduction (k : ℕ) :
    Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) :=
  (PadicInt.toZModPow k).toAddMonoidHom.toMultiplicative

private lemma mem_ker_reduction (k : ℕ) (z : Multiplicative ℤ_[p]) :
    z ∈ (reduction p k).ker ↔ ‖toAdd z‖ < (p : ℝ) ^ (-k + 1 : ℤ) := by
  rw [← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow]
  rfl

private lemma isOpen_ker_reduction (k : ℕ) :
    IsOpen ((reduction p k).ker : Set (Multiplicative ℤ_[p])) := by
  have h : ((reduction p k).ker : Set (Multiplicative ℤ_[p])) =
      toAdd ⁻¹' {z : ℤ_[p] | ‖z‖ < (p : ℝ) ^ (-k + 1 : ℤ)} := Set.ext (mem_ker_reduction p k)
  rw [h]
  exact (isOpen_lt continuous_norm continuous_const).preimage continuous_toAdd

private lemma isFreeProPOn_padicInt : IsFreeProPOn p 1 (Multiplicative ℤ_[p]) fun _ => ofAdd 1 := by
  refine ⟨⟨inferInstance, inferInstance, inferInstanceAs (TotallyDisconnectedSpace ℤ_[p]),
    fun N _ hN => ?_⟩, ?_, fun P _ _ hP y => ?_⟩
  · -- an open subgroup contains the multiples of some power of `p`
    obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 (hN.preimage continuous_ofAdd) 0 N.one_mem
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    have h1 : (reduction p k).ker ≤ N := fun z hz => by
      rw [mem_ker_reduction, ← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one] at hz
      have h2 : toAdd z ∈ Metric.ball (0 : ℤ_[p]) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hz.trans_lt hk
      exact hεN h2
    have h2 : (reduction p k).ker.index ∣ p ^ k := by
      rw [Subgroup.index_ker]
      simpa using Subgroup.card_subgroup_dvd_card (reduction p k).range
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 ((Subgroup.index_dvd_of_le h1).trans h2)
    exact ⟨j, hj⟩
  · rw [eq_top_iff]
    intro z _
    have h1 : toAdd z ∈ closure (Set.range ((↑) : ℤ → ℤ_[p])) := PadicInt.denseRange_intCast _
    have h2 := map_mem_closure continuous_ofAdd h1
      (t := (Subgroup.closure (Set.range fun _ : Fin 1 => ofAdd (1 : ℤ_[p])) : Set _)) (by
        rintro _ ⟨n, rfl⟩
        have h3 : ofAdd ((n : ℤ) : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by
          rw [← ofAdd_zsmul]
          simp
        rw [h3]
        exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self 0)) n)
    exact h2
  · -- the order of `y 0` is a power of `p`
    obtain ⟨k, hk⟩ := hP (y 0)
    let u : {f : ℤ →+ Additive P // f (p ^ k : ℕ) = 0} :=
      ⟨zmultiplesHom (Additive P) (.ofMul (y 0)), by
        rw [zmultiplesHom_apply, natCast_zsmul]
        exact congrArg Additive.ofMul hk⟩
    let φ : Multiplicative ℤ_[p] →* P :=
      (ZMod.lift (p ^ k) u).toMultiplicativeLeft.comp (reduction p k)
    refine ⟨φ, Subgroup.isOpen_mono (H₁ := (reduction p k).ker) (fun z hz => ?_)
      (isOpen_ker_reduction p k), fun i => ?_⟩
    · rw [MonoidHom.mem_ker] at hz ⊢
      rw [MonoidHom.comp_apply, hz, map_one]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      have h1 : reduction p k (ofAdd 1) = ofAdd ((1 : ℤ) : ZMod (p ^ k)) := by
        rw [Int.cast_one]
        exact congrArg ofAdd (map_one (PadicInt.toZModPow k))
      rw [MonoidHom.comp_apply, h1]
      change (ZMod.lift (p ^ k) u ((1 : ℤ) : ZMod (p ^ k))).toMul = y 0
      rw [ZMod.lift_coe]
      exact congrArg Additive.toMul (one_zsmul _)

end Padic

-- Inversion on the `2`-adic integers has order two, and only the identity is fixed.
example : ∃ S : Finset (Multiplicative ℤ_[2]), (∀ s ∈ S, s = 1) ∧
    (Subgroup.closure (S : Set (Multiplicative ℤ_[2]))).topologicalClosure = ⊥ := by
  have h0 : ∀ z : Multiplicative ℤ_[2], z⁻¹ = z ↔ z = 1 := fun z => by
    rw [inv_eq_iff_mul_eq_one, ← pow_two]
    refine ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
    have h1 : 2 • toAdd z = 0 := congrArg toAdd h
    exact toAdd.injective ((smul_eq_zero.1 h1).resolve_left two_ne_zero)
  obtain ⟨S, hS, hSc⟩ := fixedSubgroupFinitelyGenerated_holds 2 Nat.prime_two 1 _ _
    (isFreeProPOn_padicInt 2) (MulEquiv.inv _) continuous_inv
    (fun h => by
      have h1 : (ofAdd (1 : ℤ_[2]))⁻¹ = ofAdd 1 := DFunLike.congr_fun h (ofAdd 1)
      exact one_ne_zero (toAdd.injective.eq_iff.2 ((h0 _).1 h1)))
    ⟨1, MulEquiv.ext fun z => inv_inv z⟩
  refine ⟨S, fun s hs => (h0 s).1 (hS s hs), SetLike.coe_injective (hSc.trans ?_)⟩
  ext z
  exact h0 z
