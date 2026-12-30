/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmallestDenominator.InverseCharSum
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Completing interval sums of inverse phases

Let `q` be a positive integer and `F : ZMod q → ℂ`. If `‖ZMod.dft F m‖ ≤ B` for every `m`,
the sum of `F` over any block of `n ≤ q` consecutive residues has norm at most `B (3 + 2 log q)`.
For `inversePhase h` with positive natural frequency `h`, one can take `B = 2 h τ(q) q^(3/4)`,
where `τ(q)` counts positive divisors. For two blocks of lengths `k : ℕ` and `n ≤ q`, the count
of pairs with product `-1` differs from `k/q` times the count with unrestricted first coordinate
by at most `4 q^(3/4) τ(q)² (3 + 2 log q) (1 + log q)`, uniformly in both starting residues.
-/

open Finset
open scoped ComplexConjugate

namespace Farey

private noncomputable def intervalKernel {q : ℕ} [NeZero q] (n : ℕ) (m : ZMod q) : ℂ :=
  ∑ k ∈ range n, ZMod.stdAddChar ((k : ZMod q) * m)

private lemma chord_lower {q : ℕ} [NeZero q] (m : ZMod q) :
    4 * (m.valMinAbs.natAbs : ℝ) / q ≤ ‖ZMod.stdAddChar m - 1‖ := by
  let θ := Real.pi * (m.valMinAbs : ℝ) / q
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hθ : |θ| = Real.pi * (m.valMinAbs.natAbs : ℝ) / q := by
    have hn : (m.valMinAbs.natAbs : ℝ) = |(m.valMinAbs : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simp only [θ, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hq, hn]
  have hθ' : |θ| ≤ Real.pi / 2 := by
    rw [hθ, div_le_div_iff₀ hq zero_lt_two]
    have h : (m.valMinAbs.natAbs : ℝ) * 2 ≤ q := by
      exact_mod_cast (Nat.le_div_iff_mul_le zero_lt_two).mp (ZMod.natAbs_valMinAbs_le m)
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
  have he : ZMod.stdAddChar m = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    calc
      _ = ZMod.stdAddChar (m.valMinAbs : ZMod q) := by rw [m.coe_valMinAbs]
      _ = _ := ?_
    rw [ZMod.stdAddChar_coe]
    dsimp only [θ]
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), show 2 * θ / 2 = θ by ring]
  have H := Real.mul_abs_le_abs_sin hθ'
  rw [hθ, show 2 / Real.pi * (Real.pi * (m.valMinAbs.natAbs : ℝ) / q) =
    2 * m.valMinAbs.natAbs / q by field_simp [Real.pi_ne_zero]] at H
  calc
    _ = 2 * (2 * (m.valMinAbs.natAbs : ℝ) / q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H zero_le_two

private lemma kernel_bound {q : ℕ} [NeZero q] {m : ZMod q} (hm : m ≠ 0) (n : ℕ) :
    ‖intervalKernel n m‖ ≤ (q : ℝ) / m.valMinAbs.natAbs := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hm' : 0 < (m.valMinAbs.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (fun he => hm ((ZMod.valMinAbs_eq_zero m).mp he))
  let z := ZMod.stdAddChar m
  have hz : ‖z‖ = 1 := AddChar.norm_apply ..
  have hpow (k : ℕ) : ZMod.stdAddChar ((k : ZMod q) * m) = z ^ k := by
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have H := congrArg (fun w : ℂ => ‖w‖) (geom_sum_mul z n)
  have hle := norm_sub_le (z ^ n) (1 : ℂ)
  rw [norm_pow, hz, one_pow, norm_one] at hle
  rw [norm_mul, ← show intervalKernel n m = ∑ k ∈ range n, z ^ k by
    simp only [intervalKernel, hpow]] at H
  have hsum := mul_le_mul_of_nonneg_left (chord_lower m) (norm_nonneg (intervalKernel n m))
  rw [le_div_iff₀ hm']
  have hh : ‖intervalKernel n m‖ * (4 * (m.valMinAbs.natAbs : ℝ) / q) ≤ 2 := by
    exact hsum.trans (H.trans_le (by linarith))
  rw [← mul_div_assoc, div_le_iff₀ hq] at hh
  nlinarith

private lemma reciprocal_sum (q : ℕ) [NeZero q] :
    (∑ m : ZMod q, (1 : ℝ) / m.val) ≤ 1 + Real.log q := by
  let S := univ.image (ZMod.val : ZMod q → ℕ)
  have hS : S ⊆ Icc 0 q := fun k hk => by
    obtain ⟨m, _, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨Nat.zero_le _, m.val_lt.le⟩
  calc
    _ = ∑ i ∈ S, (1 : ℝ) / i := (sum_image (ZMod.val_injective q).injOn).symm
    _ ≤ ∑ i ∈ Icc 0 q, (1 : ℝ) / i := sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
    _ = (harmonic q : ℝ) := by
      rw [show Icc 0 q = insert 0 (Icc 1 q) by ext i; simp; omega, sum_insert (by simp)]
      simp [harmonic_eq_sum_Icc, one_div]
    _ ≤ _ := harmonic_le_one_add_log q

private lemma sum_kernel_bound {q n : ℕ} [NeZero q] (hn : n ≤ q) :
    ∑ m : ZMod q, ‖intervalKernel n m‖ ≤ q * (3 + 2 * Real.log q) := by
  classical
  have H (m : ZMod q) : ‖intervalKernel n m‖ ≤
      (if m = 0 then (q : ℝ) else 0) + q * (1 / (m.val : ℝ)) + q * (1 / ((-m).val : ℝ)) := by
    by_cases hm : m = 0
    · subst m
      simpa [intervalKernel] using (show (n : ℝ) ≤ q by exact_mod_cast hn)
    · let nz : NeZero m := ⟨hm⟩
      have B := kernel_bound hm n
      rw [ZMod.valMinAbs_natAbs_eq_min] at B
      rw [ite_eq_right hm, zero_add, ZMod.val_neg_of_ne_zero]
      rcases le_total m.val (q - m.val) with h | h
      · rw [min_eq_left h] at B
        simp only [mul_one_div]
        exact B.trans (le_add_of_nonneg_right (by positivity))
      · rw [min_eq_right h] at B
        simp only [mul_one_div]
        exact B.trans (le_add_of_nonneg_left (by positivity))
  apply (sum_le_sum fun m _ => H m).trans
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  rw [show (∑ m : ZMod q, 1 / ((-m).val : ℝ)) = ∑ m : ZMod q, 1 / (m.val : ℝ) from
    Equiv.sum_comp (Equiv.neg _) (fun m : ZMod q => 1 / (m.val : ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_left (reciprocal_sum q) (Nat.cast_nonneg (α := ℝ) q)]

private lemma interval_identity {q : ℕ} [NeZero q] (F : ZMod q → ℂ) (r : ZMod q) (n : ℕ) :
    ∑ k ∈ range n, F (r + k) = (q : ℂ)⁻¹ *
      ∑ m, (ZMod.stdAddChar (m * r) * ZMod.dft F m) * intervalKernel n m := by
  have hi (x : ZMod q) : F x = (q : ℂ)⁻¹ * ∑ m, ZMod.stdAddChar (m * x) * ZMod.dft F m := by
    simpa only [smul_eq_mul, LinearEquiv.symm_apply_apply] using
      (ZMod.invDFT_apply (ZMod.dft F) x)
  simp_rw [hi (r + _), ← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [intervalKernel, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_add, AddChar.map_add_eq_mul, mul_comm m (k : ZMod q)]
  ring

/-- A Fourier-completion estimate for any block of consecutive residues in `ZMod q`. -/
public theorem norm_interval_sum_le {q : ℕ} [NeZero q] (F : ZMod q → ℂ) {B : ℝ}
    (hB : ∀ m, ‖ZMod.dft F m‖ ≤ B) (r : ZMod q) {n : ℕ} (hn : n ≤ q) :
    ‖∑ k ∈ range n, F (r + k)‖ ≤ B * (3 + 2 * Real.log q) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [interval_identity, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr hp.le)).trans
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ m : ZMod q, B * ‖intervalKernel n m‖ := by
      gcongr with m hm
      simp only [norm_mul, AddChar.norm_apply, one_mul]
      exact mul_le_mul_of_nonneg_right (hB m) (norm_nonneg _)
    _ ≤ (q : ℝ)⁻¹ * (B * (q * (3 + 2 * Real.log q))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_kernel_bound hn) hb)
        (inv_nonneg.mpr hp.le)
    _ = _ := by field_simp

/-- The inverse phase on the units, extended by zero to the other residues. -/
@[expose] public noncomputable def inversePhase {q : ℕ} [NeZero q] (a x : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, if x = (↑u⁻¹ : ZMod q) then ZMod.stdAddChar (a * (u : ZMod q)) else 0

/-- Completing an inverse phase gives the two-frequency sum over the modular hyperbola. -/
public theorem dft_inversePhase {q : ℕ} [NeZero q] (a m : ZMod q) :
    ZMod.dft (inversePhase a) m = inverseCharSum a (-m) := by
  classical
  rw [ZMod.dft_apply, inverseCharSum]
  simp only [inversePhase, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The incomplete inverse sum is small uniformly in the starting point and block length. -/
public theorem norm_incomplete_inverse_sum_le (q h : ℕ) [NeZero q] (hh : 0 < h)
    (r : ZMod q) {n : ℕ} (hn : n ≤ q) :
    ‖∑ k ∈ range n, inversePhase (h : ZMod q) (r + k)‖ ≤
      ((2 * h) * q.divisors.card * (q : ℝ) ^ (3 / 4 : ℝ)) * (3 + 2 * Real.log q) :=
  norm_interval_sum_le _ (fun m => by rw [dft_inversePhase]; exact norm_inverseCharSum_le q h hh _)
    r hn

private lemma gcd_reciprocal_sum (q : ℕ) [NeZero q] :
    ∑ m : ZMod q, (q.gcd m.val : ℝ) / m.val ≤ q.divisors.card * (1 + Real.log q) := by
  classical
  have hR (d : ℕ) (hd : d ∈ q.divisors) : ∑ m : ZMod q,
      (if d ∣ m.val then (d : ℝ) / m.val else 0) ≤ 1 + Real.log q := by
    have hd₀ := Nat.pos_of_mem_divisors hd
    let S := univ.filter (fun m : ZMod q => d ∣ m.val)
    let v (m : ZMod q) := m.val / d
    have hv {m : ZMod q} (hm : m ∈ S) : v m * d = m.val := Nat.div_mul_cancel (mem_filter.mp hm).2
    have hi : Set.InjOn v (↑S : Set (ZMod q)) := fun x hx y hy he => ZMod.val_injective q
      ((hv hx).symm.trans ((congrArg (· * d) he).trans (hv hy)))
    have hs : S.image v ⊆ Icc 0 q := by
      intro i h
      obtain ⟨m, _, rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.div_le_self _ _).trans m.val_lt.le⟩
    rw [← sum_filter]
    calc
      _ = ∑ m ∈ S, 1 / (v m : ℝ) := by
        apply sum_congr rfl
        intro m hm
        rw [← hv hm, Nat.cast_mul]
        field_simp [Nat.ne_of_gt hd₀]
      _ = ∑ i ∈ S.image v, 1 / (i : ℝ) := (sum_image (f := fun i : ℕ => 1 / (i : ℝ)) hi).symm
      _ ≤ ∑ i ∈ Icc 0 q, 1 / (i : ℝ) := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ ≤ _ := by
        rw [show Icc 0 q = insert 0 (Icc 1 q) by ext i; simp; omega, sum_insert (by simp)]
        simpa [harmonic_eq_sum_Icc, one_div] using harmonic_le_one_add_log q
  calc
    _ ≤ ∑ m : ZMod q, ∑ d ∈ q.divisors, if d ∣ m.val then (d : ℝ) / m.val else 0 := by
      apply sum_le_sum
      intro m _
      have hg := Nat.gcd_dvd_right q m.val
      have hmem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q m.val, NeZero.ne q⟩
      exact (show _ ≤ _ from single_le_sum (f := fun d => if d ∣ m.val then (d : ℝ) / m.val else 0)
        (fun d _ => by split <;> positivity) hmem) |>.trans_eq' (by rw [ite_eq_left hg])
    _ = _ := sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (1 + Real.log q) := sum_le_sum hR
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

private lemma gcd_neg_val {q : ℕ} [NeZero q] {m : ZMod q} (hm : m ≠ 0) :
    q.gcd (-m).val = q.gcd m.val := by
  let nz : NeZero m := ⟨hm⟩
  rw [ZMod.val_neg_of_ne_zero, Nat.gcd_comm q (q - m.val),
    ← Nat.gcd_sub_self_right (Nat.sub_le q m.val), Nat.sub_sub_self m.val_lt.le,
    Nat.gcd_sub_self_left m.val_lt.le]

private lemma sum_gcd_kernel_bound {q : ℕ} [NeZero q] (n : ℕ) :
    ∑ m : ZMod q, (if m = 0 then 0 else (q.gcd m.val : ℝ) * ‖intervalKernel n m‖) ≤
      2 * q * q.divisors.card * (1 + Real.log q) := by
  have H (m : ZMod q) : (if m = 0 then 0 else (q.gcd m.val : ℝ) * ‖intervalKernel n m‖) ≤
      q * ((q.gcd m.val : ℝ) / m.val) + q * ((q.gcd (-m).val : ℝ) / (-m).val) := by
    by_cases hm : m = 0
    · simp [hm]
    · let nz : NeZero m := ⟨hm⟩
      have B := mul_le_mul_of_nonneg_left (kernel_bound hm n)
        (Nat.cast_nonneg (α := ℝ) (q.gcd m.val))
      rw [ZMod.valMinAbs_natAbs_eq_min] at B
      rw [ite_eq_right hm, gcd_neg_val hm, ZMod.val_neg_of_ne_zero]
      rcases le_total m.val (q - m.val) with h | h
      · rw [min_eq_left h] at B
        apply B.trans
        rw [mul_div_left_comm (q.gcd m.val : ℝ)]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h] at B
        apply B.trans
        rw [mul_div_left_comm (q.gcd m.val : ℝ)]
        exact le_add_of_nonneg_left (by positivity)
  apply (sum_le_sum fun m _ => H m).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, show (∑ m : ZMod q, (q.gcd (-m).val : ℝ) / (-m).val) =
    ∑ m : ZMod q, (q.gcd m.val : ℝ) / m.val from
    Equiv.sum_comp (Equiv.neg _) (fun m : ZMod q => (q.gcd m.val : ℝ) / m.val)]
  nlinarith only [mul_le_mul_of_nonneg_left (gcd_reciprocal_sum q) (Nat.cast_nonneg (α := ℝ) q)]

private lemma centered_completion {q : ℕ} [NeZero q] (F : ZMod q → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ m : ZMod q, m ≠ 0 → ‖ZMod.dft F m‖ ≤ B * q.gcd m.val) (r : ZMod q) (n : ℕ) :
    ‖(∑ j ∈ range n, F (r + j)) - (n / (q : ℂ)) * ∑ x, F x‖ ≤
      2 * B * q.divisors.card * (1 + Real.log q) := by
  classical
  let S (m : ZMod q) := ZMod.stdAddChar (m * r) * ZMod.dft F m * intervalKernel n m
  have h0 : S 0 = (∑ x, F x) * n := by simp [S, intervalKernel, ZMod.dft_apply_zero]
  have hd : (∑ j ∈ range n, F (r + j)) - n / (q : ℂ) * ∑ x, F x =
      (q : ℂ)⁻¹ * ∑ m : ZMod q, if m = 0 then 0 else S m := by
    rw [interval_identity]
    change (q : ℂ)⁻¹ * (∑ m, S m) - _ = _
    have H : (∑ m, S m) = S 0 + ∑ m : ZMod q, if m = 0 then 0 else S m := by
      calc
        _ = ∑ m, ((if m = 0 then S m else 0) + (if m = 0 then 0 else S m)) := by
          apply sum_congr rfl
          intro m _
          by_cases hm : m = 0 <;> simp [hm]
        _ = _ := by rw [sum_add_distrib]; simp only [sum_ite_eq', mem_univ, ite_true]
    rw [H, h0]
    ring
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [hd, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr hq.le)).trans
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ m : ZMod q, B * (if m = 0 then 0 else (q.gcd m.val : ℝ) *
          ‖intervalKernel n m‖) := by
      gcongr with m
      by_cases hm : m = 0
      · simp [hm]
      · simp only [ite_eq_right hm, S, norm_mul, AddChar.norm_apply, one_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hB m hm) (norm_nonneg _)
    _ = (q : ℝ)⁻¹ * (B * ∑ m : ZMod q, (if m = 0 then 0 else
        (q.gcd m.val : ℝ) * ‖intervalKernel n m‖)) := by simp only [mul_sum]
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_gcd_kernel_bound (q := q) n) hb) (inv_nonneg.mpr hq.le)
      convert H using 1
      field_simp

/-- Multiplicity of a first coordinate in the modular hyperbola `x * y = -1` when the second
coordinate traverses a prescribed block. -/
@[expose] public noncomputable def inverseRow {q : ℕ} [NeZero q] (r : ZMod q) (n : ℕ)
    (x : ZMod q) : ℝ :=
  ∑ k ∈ range n, ∑ u : (ZMod q)ˣ,
    if r + k = (↑u⁻¹ : ZMod q) ∧ x = -(u : ZMod q) then 1 else 0

private lemma dft_row {q : ℕ} [NeZero q] (r m : ZMod q) (n : ℕ) :
    ZMod.dft (fun x => (inverseRow r n x : ℂ)) m = ∑ k ∈ range n, inversePhase m (r + k) := by
  classical
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, inverseRow, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm, inversePhase]
  apply sum_congr rfl
  intro u _
  by_cases hu : r + k = (↑u⁻¹ : ZMod q)
  · simp [hu, mul_comm]
  · simp [hu]

/-- For any two blocks of residues, the number of inverse pairs in their rectangle is the
length fraction of the first block times the unrestricted count in the second, up to a
uniform error. Both blocks may cross residue zero. -/
public theorem inverseRow_discrepancy {q : ℕ} [NeZero q] (r s : ZMod q) {n : ℕ} (hn : n ≤ q)
    (k : ℕ) :
    |(∑ j ∈ range k, inverseRow r n (s + j)) - k / (q : ℝ) * ∑ x, inverseRow r n x| ≤
      4 * (q : ℝ) ^ (3 / 4 : ℝ) * (q.divisors.card : ℝ) ^ 2 *
        (3 + 2 * Real.log q) * (1 + Real.log q) := by
  let B : ℝ := 2 * q.divisors.card * (q : ℝ) ^ (3 / 4 : ℝ) * (3 + 2 * Real.log q)
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.pos q : (1 : ℝ) ≤ q)
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have H (m : ZMod q) (_hm : m ≠ 0) : ‖ZMod.dft (fun x => (inverseRow r n x : ℂ)) m‖ ≤
      B * (q.gcd m.val : ℝ) := by
    rw [dft_row]
    have hd (j : ZMod q) : ‖ZMod.dft (inversePhase m) j‖ ≤
        (2 * (q.gcd m.val : ℝ)) * q.divisors.card * (q : ℝ) ^ (3 / 4 : ℝ) := by
      rw [dft_inversePhase]
      simpa only [ZMod.natCast_zmod_val] using norm_inverseCharSum_le_gcd q m.val (-j)
    exact (norm_interval_sum_le _ hd r hn).trans_eq (by dsimp [B]; ring)
  have h := centered_completion _ hb H s k
  have hc : (((∑ j ∈ range k, inverseRow r n (s + j)) -
      k / (q : ℝ) * ∑ x, inverseRow r n x : ℝ) : ℂ) =
      (∑ j ∈ range k, (inverseRow r n (s + j) : ℂ)) - k / (q : ℂ) * ∑ x, (inverseRow r n x : ℂ) :=
    by push_cast; rfl
  rw [← hc, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans_eq (by dsimp [B]; ring)

end Farey
