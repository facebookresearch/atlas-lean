/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.EtaCosets
import Mathlib.Tactic

/-!
# Eta quotients and the level eleven product

Compare the two eta factors at `z` and `Nz`. Their square roots agree
after normalizing the signs of both matrices in the same way. The two
phase checks therefore give a weight-zero quotient and, at level eleven,
a weight-two product.
-/

open Complex hiding eta
open ModularForm Matrix UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace MathlibExt.PartitionCongruences.Eta

private noncomputable def root (c d : ℤ) (z : ℂ) : ℂ :=
  if c < 0 ∨ c = 0 ∧ d < 0 then sqrt (-(c * z + d)) else sqrt (c * z + d)

private theorem signed (a b c d : ℤ) (hd : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    eta ((a * z + b) / (c * z + d)) = phase (weight a b c d) * (root c d z * eta z) := by
  have hs (e : c = 0) : d = 1 ∨ d = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (v := a) (by simpa [e, mul_comm] using hd)
  unfold weight root
  split
  · have hd' : -a * -d - -b * -c = 1 := by simpa using hd
    have e := transform (c.natAbs + 1) (-a) (-b) (-c) (-d) hd' (by omega)
      (by intro hc; have := hs (by omega); omega) (by omega) hz
    simpa only [Int.cast_neg, neg_mul, ← neg_add, neg_div_neg_eq] using e
  · exact transform _ _ _ _ _ hd (by omega)
      (by intro hc; have := hs hc; omega) (by omega) hz

private theorem root_pow (c d : ℤ) (z : ℂ) : root c d z ^ 4 = (c * z + d) ^ 2 := by
  rw [show 4 = (2 : ℕ) * 2 by decide, pow_mul]
  unfold root
  split <;> simp [Complex.sqrt]
  ring

private theorem scale_root {N c : ℤ} (hn : 0 < N) (hc : N ∣ c) (d : ℤ) (z : ℂ) :
    root (c / N) d (N * z) = root c d z := by
  have he : ((c / N : ℤ) : ℂ) * (N * z) = c * z := by
    rw [← mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel hc]
  have hl : c / N < 0 ↔ c < 0 := by
    rw [← mul_lt_mul_iff_left₀ hn, zero_mul, Int.ediv_mul_cancel hc]
  have hz : c / N = 0 ↔ c = 0 := by
    rw [← mul_eq_zero_iff_left hn.ne', Int.mul_ediv_cancel' hc]
  simp only [root, he, hl, hz]

private theorem scaled (a b c d N : ℤ) (hd : a * d - b * c = 1)
    (hn : 0 < N) (hc : N ∣ c) {z : ℂ} (hz : 0 < z.im) :
    eta (N * ((a * z + b) / (c * z + d))) =
      phase (weight a (N * b) (c / N) d) * (root c d z * eta (N * z)) := by
  have h' : a * d - N * b * (c / N) = 1 := by
    rw [mul_comm N, mul_assoc, Int.mul_ediv_cancel' hc, hd]
  have hi : 0 < ((N : ℂ) * z).im := by
    simpa using mul_pos (Int.cast_pos.mpr hn : (0 : ℝ) < N) hz
  have h := signed a (N * b) (c / N) d h' hi
  rw [scale_root hn hc, ← mul_assoc ((c / N : ℤ) : ℂ), ← Int.cast_mul,
    Int.ediv_mul_cancel hc, Int.cast_mul] at h
  rw [← h, ← mul_div_assoc]
  congr 2
  ring

/-- Specialize `UpperHalfPlane.coe_specialLinearGroup_apply` to integer entries. -/
private theorem act (g : SL(2, ℤ)) (z : ℍ) :
    ↑(g • z) = ((g 0 0 : ℂ) * z + g 0 1) / (g 1 0 * (z : ℂ) + g 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp

/-- The eta ratio `η(Nz)/η(z)`, before raising it to any power. -/
@[expose] public noncomputable def quotient (N : ℕ) (z : ℍ) : ℂ :=
  eta (N * (z : ℂ)) / eta z

private theorem ratio_slash {N r : ℕ} {g : SL(2, ℤ)}
    (hn : 0 < N) (h : valid N r (g 0 0) (g 0 1) (g 1 0) (g 1 1) = true) :
    (fun z ↦ quotient N z ^ r) ∣[(0 : ℤ)] g = fun z ↦ quotient N z ^ r := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp (valid_mem (γ := g) h))
  have hi := Int.emod_eq_zero_of_dvd hc
  simp only [valid, hi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq] at h
  have hp := phase_eq (by rw [← mul_sub]; exact h.1 :
    ((r : ℤ) * weight (g 0 0) (N * (g 0 1)) (g 1 0 / N) (g 1 1) -
      r * weight (g 0 0) (g 0 1) (g 1 0) (g 1 1)) % 24 = 0)
  rw [← phase_pow, ← phase_pow] at hp
  funext z
  have hd := g.property
  rw [det_fin_two] at hd
  have h1 := signed _ _ _ _ hd z.2
  have h2 := scaled _ _ _ _ N hd (by omega) hc z.2
  have hnz : root (g 1 0) (g 1 1) z ≠ 0 := by
    intro hh
    rw [hh, zero_mul, mul_zero, ← act] at h1
    exact eta_ne_zero (g • z).2 h1
  rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, quotient, quotient, act]
  push_cast at h2
  rw [h1, h2, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hp, div_pow]
  have hn' : phase (weight (g 0 0) (g 0 1) (g 1 0) (g 1 1)) ≠ 0 := exp_ne_zero _
  field_simp

private theorem slash_by_table {p N r : ℕ} (hp : 0 < p) (hpN : p ≤ N) (hN : 1 < N)
    (ht : table p N r = true) (k : ℤ) (f : ℍ → ℂ)
    (test : ∀ g : SL(2, ℤ), valid N r (g 0 0) (g 0 1) (g 1 0) (g 1 1) = true →
      f ∣[k] g = f) (g : SL(2, ℤ)) (h : g ∈ Gamma0 N) : f ∣[k] g = f := by
  apply of_table hp hpN hN ht (fun γ ↦ f ∣[k] γ = f) (SlashAction.slash_one _ _) _ test g h
  intro u v hu hv
  rw [SlashAction.slash_mul, hu, hv]

/-- For any passing table with `0 < p ≤ N` and `N > 1`, the `r`th power
of the eta quotient is invariant under `Γ₀(N)`. -/
public theorem quotient_invariant {p N r : ℕ} (hp : 0 < p) (hpN : p ≤ N) (hN : 1 < N)
    (ht : table p N r = true) (g : SL(2, ℤ)) (h : g ∈ Gamma0 N) (z : ℍ) :
    quotient N (g • z) ^ r = quotient N z ^ r := by
  have e := slash_by_table hp hpN hN ht 0 (fun w ↦ quotient N w ^ r)
    (fun _ ↦ ratio_slash (by omega)) g h
  simpa only [SL_slash_apply, neg_zero, zpow_zero, mul_one] using congrFun e z

/-- The product of the squares of eta at `z` and `11z`. -/
@[expose] public noncomputable def product (z : ℍ) : ℂ :=
  eta z ^ 2 * eta (11 * (z : ℂ)) ^ 2

/-- The eta product transforms with weight two under `Γ₀(11)`. -/
public theorem product_slash (g : SL(2, ℤ)) (h : g ∈ Gamma0 11) :
    product ∣[(2 : ℤ)] g = product := by
  refine slash_by_table (by decide) (by decide) (by decide) prime_tables.2.2 _ _ ?_ g h
  intro γ ok
  have hc : (11 : ℤ) ∣ γ 1 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (Gamma0_mem.mp (valid_mem (γ := γ) ok))
  have hi := Int.emod_eq_zero_of_dvd hc
  norm_num [valid, hi] at ok
  have hp : (phase (weight (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) *
      phase (weight (γ 0 0) (11 * γ 0 1) (γ 1 0 / 11) (γ 1 1))) ^ 2 = 1 := by
    rw [← phase_add, phase_pow, phase_eq (j := 0) (by norm_num; exact ok.2)]
    simp [phase]
  funext z
  have hd := γ.property
  rw [det_fin_two] at hd
  have h1 := signed _ _ _ _ hd z.2
  have h2 := scaled _ _ _ _ 11 hd (by decide) hc z.2
  push_cast at h2
  have en : denom γ z = γ 1 0 * (z : ℂ) + γ 1 1 := by simp [denom]
  have e : product (γ • z) = product z * denom γ z ^ 2 := by
    rw [product, product, act, h1, h2, en, ← root_pow]
    linear_combination (root (γ 1 0) (γ 1 1) z ^ 4 * eta z ^ 2 * eta (11 * (z : ℂ)) ^ 2) * hp
  rw [SL_slash_apply, e, _root_.zpow_neg, _root_.zpow_ofNat, mul_inv_cancel_right₀
    (pow_ne_zero _ (denom_ne_zero _ z))]

end MathlibExt.PartitionCongruences.Eta
