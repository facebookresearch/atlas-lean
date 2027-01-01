/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.NewtonRecurrence
import Mathlib.Tactic

/-!
# Propagating the bound along the pole family

Within each residue class of pole orders, incrementing the index by
a period multiplies the input by the eta parameter and adds one to
the weight exponent. Thus the scaled averages form a weighted sum
of powers of the translated parameters times the prime level.
-/

open UpperHalfPlane ModularForm Finset

namespace MathlibExt.PartitionCongruences

/-- The exclusive bound for the first `p` inputs in each allowed residue class of pole orders. -/
@[expose] public def cutoff (p : ℕ) := start p + p * width p

/-- The finite list of gain conditions at prime level, on all
allowed positive inputs below the cutoff for both exponents and on the
initial constant input for exponent one. -/
@[expose] public def Base (p : ℕ) [Fact p.Prime] (F : ℕ → ℍ → ℂ) :=
  ∀ e m, e ≤ 1 → (m = 0 ∧ e = 1 ∨ start p ≤ m) → m < cutoff p → Good p F e m

variable {p m e : ℕ} [Fact p.Prime] {F : ℕ → ℍ → ℂ} {A : ℕ → PowerSeries ℂ}

omit [Fact p.Prime] in
private theorem advance {S : Subring ℂ} (h : Family S p F A) (hm : start p ≤ m) (n : ℕ) :
    F (m + n * width p) = F m * F (width p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, ← add_assoc, h.period _ (by omega), ih, pow_succ, mul_assoc]

private noncomputable def branch (p : ℕ) (F : ℕ → ℍ → ℂ) (i : Fin p) (z : ℍ) :=
  (p : ℂ) * F (width p) (heckeUpperMatrix p i.val • z)

private theorem moments (h : Family (integral p) p F A) (hb : Base p F)
    (j : ℕ) (hj : 0 < j) (hj' : j ≤ p) :
    ∃ g ∈ multipliers p F, ∑ i, branch p F i ^ j = (p : ℂ) • g := by
  have hw : start p ≤ width p := by unfold start width; split <;> decide
  have hw' : 0 < start p := by unfold start; split <;> decide
  have hm : start p ≤ j * width p :=
    hw.trans (Nat.le_mul_of_pos_left _ hj)
  have hn : j * width p < cutoff p :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hj') (by unfold cutoff; omega)
  have hg := hb 0 _ (by decide) (.inr hm) hn
  have hs : slope p (j * width p) ≤ j := by
    unfold slope width
    split <;> omega
  let t := F (width p)
  have hf : F (j * width p) = t ^ j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Nat.succ_mul, add_comm, advance h hw, pow_succ']
  have ha : Weighted p F (((p : ℂ) ^ slope p (j * width p) / p) • heckeU 0 p (t ^ j)) := by
    simpa [Good, gain, average, hf] using hg
  refine ⟨(p : ℂ) ^ j • heckeU 0 p (t ^ j), ?_, ?_⟩
  · have hm := scale_multiplier (pow_mem (natCast_mem (integral p) p)
      (j - slope p (j * width p))) (ha.multiplier h)
    rw [smul_smul, smul_smul, mul_assoc, mul_div_cancel₀ _ (NeZero.ne _),
      ← pow_add, Nat.sub_add_cancel hs] at hm
    exact hm
  · funext z
    rw [Finset.sum_apply, Pi.smul_apply, Pi.smul_apply, heckeU_apply _ (NeZero.ne p)]
    simp only [Pi.pow_apply, branch, t, mul_pow, ← mul_sum, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (width p) (heckeUpperMatrix p i • z) ^ j),
      mul_left_comm (p : ℂ), mul_inv_cancel_left₀ (NeZero.ne _)]

private noncomputable def weight (p e m : ℕ) (F : ℕ → ℍ → ℂ) (i : Fin p) (z : ℍ) :=
  ((p : ℂ) ^ slope p m / p ^ gain p e m) *
    ((p : ℂ)⁻¹ * (Eta.quotient (p ^ 2) ^ e * F m) (heckeUpperMatrix p i.val • z))

private theorem block (h : Family (integral p) p F A) (hm : start p ≤ m) (e n : ℕ) :
    Good p F e (m + n * width p) ↔
      Weighted p F (∑ i, weight p e m F i * branch p F i ^ n) := by
  have hs : slope p (m + n * width p) = slope p m + n := by
    unfold slope width
    unfold start at hm
    split_ifs at * <;> omega
  have hg : gain p e (m + n * width p) = gain p e m := by
    unfold gain
    have hp : 0 < m := by unfold start at hm; split at hm <;> omega
    simp [hp, show 0 < m + n * width p by omega]
  unfold Good
  rw [hs, hg, advance h hm]
  apply iff_of_eq
  apply congrArg (Weighted p F)
  funext z
  rw [Pi.smul_apply, average, heckeU_apply _ (NeZero.ne p), Finset.sum_apply,
    ← Fin.sum_univ_eq_sum_range]
  simp only [smul_eq_mul, mul_sum, weight, branch, Pi.mul_apply, Pi.pow_apply]
  exact sum_congr rfl fun i _ ↦ by ring

/-- At prime level, the finite base conditions on a family imply
both gain conditions at every positive allowed pole order. -/
public theorem Base.propagate (hb : Base p F) (h : Family (integral p) p F A)
    (he : e ≤ 1) (hm : start p ≤ m) : Good p F e m := by
  have hw : 0 < width p := by unfold width; split <;> decide
  let r := start p + (m - start p) % width p
  have hr : start p ≤ r := Nat.le_add_right _ _
  have hu : r < start p + width p := Nat.add_lt_add_left (Nat.mod_lt _ hw) _
  have heq : m = r + (m - start p) / width p * width p := by
    unfold r
    rw [add_assoc, mul_comm _ (width p), Nat.mod_add_div, Nat.add_sub_of_le hm]
  rw [heq, block h hr]
  refine power_recurrence (moments h hb) (fun n hn ↦ (block h hr e n).mp ?_) _
  refine hb e _ he (.inr (by omega)) ?_
  have ht := Nat.mul_le_mul_right (width p) (show n + 1 ≤ p from hn)
  rw [Nat.succ_mul] at ht
  unfold cutoff
  omega

end MathlibExt.PartitionCongruences
