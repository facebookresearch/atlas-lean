/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwistedCompleteExponentialSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import MathlibExt.NumberTheory.IncompleteExponentialSum
public import MathlibExt.NumberTheory.LogarithmicCompletion
public import MathlibExt.NumberTheory.ReciprocalSineSum
public import MathlibExt.NumberTheory.WeightedSineSum
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Explicit bounds for incomplete cubic exponential sums

Two finite differences reduce the short and long interval bounds to sums over products of shifts.
-/

namespace MetaMathlibExt

open Complex Finset
open scoped ComplexConjugate

-- Finite differences of the cubic phase.

private noncomputable def phase (p : ℕ) (t : ℤ) : ℂ :=
  exp (2 * Real.pi * I * (t : ℂ) / p)

private lemma phase_arg (p : ℕ) (t : ℤ) :
    phase p t = exp (I * ((2 * Real.pi * (t : ℝ) / p : ℝ) : ℂ)) := by
  unfold phase
  push_cast
  ring_nf

private lemma phase_norm (p : ℕ) (t : ℤ) : ‖phase p t‖ = 1 := by
  rw [phase_arg, Complex.norm_exp_I_mul_ofReal]

private lemma phase_add (p : ℕ) (s t : ℤ) : phase p (s + t) = phase p s * phase p t := by
  rw [phase, phase, phase, ← exp_add]
  congr 1
  push_cast
  ring

private lemma phase_conj (p : ℕ) (t : ℤ) : conj (phase p t) = phase p (-t) := by
  rw [phase_arg, phase_arg, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, conj_I, conj_ofReal, Int.cast_neg]
  push_cast
  ring

private lemma phase_mul_nat (p : ℕ) (t : ℤ) (j : ℕ) :
    phase p (t * j) = phase p t ^ j := by
  induction j with
  | zero => simp [phase]
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, phase_add, ih, pow_succ]

private lemma sum_norm_le_length (f : ℕ → ℂ) (m : ℕ) (hf : ∀ x, ‖f x‖ = 1) :
    ‖∑ x ∈ Icc 1 m, f x‖ ≤ (m : ℝ) :=
  (norm_sum_le _ _).trans_eq (by simp [hf, Nat.card_Icc])

private noncomputable def shift (f : ℕ → ℂ) (h x : ℕ) : ℂ :=
  f (x + h) * conj (f x)

private lemma norm_shift (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ = 1) (h x : ℕ) :
    ‖shift f h x‖ = 1 := by
  simp [shift, hf]

private lemma sum_pair_eq_diagonal_add_twice (m : ℕ) (K : ℕ → ℕ → ℝ)
    (hsym : ∀ x y, K x y = K y x) (hd : ∀ x, K x x = 1) :
    (∑ x ∈ Icc 1 m, ∑ y ∈ Icc 1 m, K x y) =
      m + 2 * ∑ h ∈ Icc 1 (m - 1), ∑ x ∈ Icc 1 (m - h), K x (x + h) := by
  let s := Icc 1 m
  let U := (s ×ˢ s).filter fun q ↦ q.1 < q.2
  let V := (s ×ˢ s).filter fun q ↦ q.2 < q.1
  let D := (s ×ˢ s).filter fun q ↦ q.1 = q.2
  let F (q : ℕ × ℕ) := K q.1 q.2
  have hD : ∑ q ∈ D, F q = m := by
    calc
      _ = ∑ x ∈ s, K x x := by
        refine sum_nbij Prod.fst ?_ ?_ ?_ ?_
        · intro q hq
          exact (mem_product.mp (mem_filter.mp hq).1).1
        · rintro ⟨x,y⟩ hx ⟨v,w⟩ hy huv
          have hxy := (mem_filter.mp hx).2
          have hvw := (mem_filter.mp hy).2
          simp_all
        · intro x hx
          exact ⟨(x,x), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩, rfl⟩, rfl⟩
        · intro q hq
          dsimp [F]
          rw [(mem_filter.mp hq).2]
      _ = m := by simp [s, hd, Nat.card_Icc]
  have hV : ∑ q ∈ V, F q = ∑ q ∈ U, F q := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simpa [U, V, and_left_comm, and_comm, and_assoc] using hq
    · intro q hq
      simpa [U, V, and_left_comm, and_comm, and_assoc] using hq
    · simp
    · simp
    · intro q _
      exact hsym _ _
  have hU : ∑ q ∈ U, F q =
      ∑ h ∈ Icc 1 (m - 1), ∑ x ∈ Icc 1 (m - h), K x (x + h) := by
    rw [sum_sigma']
    refine sum_nbij' (fun q ↦ ⟨q.2 - q.1, q.1⟩) (fun q ↦ (q.2, q.2 + q.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [U, s, mem_filter, mem_product, mem_sigma, mem_Icc] at h ⊢
      omega
    · rintro ⟨h,x⟩ hx
      simp only [U, s, mem_filter, mem_product, mem_sigma, mem_Icc] at hx ⊢
      omega
    · rintro ⟨x,y⟩ hx
      simp only [U, mem_filter] at hx
      simp [Nat.add_sub_cancel' hx.2.le]
    · rintro ⟨h,x⟩ _
      simp
    · rintro ⟨x,y⟩ hx
      simp only [U, mem_filter] at hx
      simp [F, Nat.add_sub_cancel' hx.2.le]
  change (∑ x ∈ s, ∑ y ∈ s, F (x,y)) = _
  rw [← sum_product, ← sum_filter_add_sum_filter_not (s ×ˢ s) (fun q ↦ q.1 = q.2)]
  let off := (s ×ˢ s).filter fun q ↦ q.1 ≠ q.2
  have hUV : ∑ q ∈ off, F q = (∑ q ∈ U, F q) + ∑ q ∈ V, F q := by
    rw [← sum_filter_add_sum_filter_not off (fun q ↦ q.1 < q.2)]
    congr 1 <;> congr 1 <;> rw [filter_filter] <;> apply filter_congr <;> intro q _ <;> omega
  change (∑ q ∈ D, F q) + (∑ q ∈ off, F q) = _
  rw [hD, hUV, hV, hU, two_mul]

private lemma norm_sq_le_shifts (f : ℕ → ℂ) (m : ℕ) (hf : ∀ x, ‖f x‖ = 1) :
    ‖∑ x ∈ Icc 1 m, f x‖ ^ 2 ≤ (m : ℝ) +
      2 * ∑ h ∈ Icc 1 (m - 1), ‖∑ x ∈ Icc 1 (m - h), shift f h x‖ := by
  let K (x y : ℕ) := (f y * conj (f x)).re
  have hK (x y : ℕ) : K x y = K y x := by
    simp only [K, mul_re, conj_re, conj_im]
    ring
  have hd (x : ℕ) : K x x = 1 := by
    dsimp [K]
    rw [Complex.mul_conj', ← ofReal_pow, ofReal_re, hf, one_pow]
  have hsq : ‖∑ x ∈ Icc 1 m, f x‖ ^ 2 = ∑ x ∈ Icc 1 m, ∑ y ∈ Icc 1 m, K x y := by
    let z := ∑ x ∈ Icc 1 m, f x
    have h := congrArg Complex.re (Complex.mul_conj' z)
    rw [← ofReal_pow, ofReal_re] at h
    rw [← h]
    change Complex.reCLM _ = _
    simp only [z, map_sum, sum_mul, mul_sum, Complex.reCLM_apply, K]
  rw [hsq, sum_pair_eq_diagonal_add_twice m K hK hd]
  gcongr with h hh
  change (∑ x ∈ Icc 1 (m - h), Complex.reCLM (shift f h x)) ≤ _
  rw [← map_sum, Complex.reCLM_apply]
  exact Complex.re_le_norm _

private lemma norm_fourth_le_second_shifts (f : ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ x, ‖f x‖ = 1) :
    ‖∑ x ∈ Icc 1 m, f x‖ ^ 4 ≤ 3 * (m : ℝ) ^ 3 + 8 * m *
      ∑ h ∈ Icc 1 (m - 1), ∑ k ∈ Icc 1 (m - h - 1),
        ‖∑ x ∈ Icc 1 (m - h - k), shift (shift f h) k x‖ := by
  let G (h : ℕ) := ‖∑ x ∈ Icc 1 (m - h), shift f h x‖
  let s := Icc 1 (m - 1)
  let v (h : ℕ) := if h = 0 then (m : ℝ) else 2 * G h
  have hnot : 0 ∉ s := by simp [s]
  have hcard : (insert 0 s).card = m := by simp [s, hnot, Nat.card_Icc]; omega
  have hv (h : ℕ) (hh : h ∈ s) : v h = 2 * G h := by
    have hh' : h ≠ 0 := by have := (mem_Icc.mp hh).1; omega
    simp [v, hh']
  have hcs := sum_mul_sq_le_sq_mul_sq (insert 0 s) v (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, hcard] at hcs
  rw [sum_insert hnot, sum_insert hnot, sum_congr rfl hv] at hcs
  rw [sum_congr rfl (fun h hh ↦ congrArg (fun x : ℝ => x ^ 2) (hv h hh))] at hcs
  simp only [v, ite_eq_left rfl, mul_pow, ← mul_sum] at hcs
  have hb := norm_sq_le_shifts f m hf
  have h4 : ‖∑ x ∈ Icc 1 m, f x‖ ^ 4 ≤ (m : ℝ) * (m ^ 2 + 4 * ∑ h ∈ s, G h ^ 2) := by
    calc
      _ = (‖∑ x ∈ Icc 1 m, f x‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) hb 2).trans (by convert hcs using 1; ring)
  have hd : ∑ h ∈ s, ((m - h : ℕ) : ℝ) = (m : ℝ) * (m - 1) / 2 := by
    have hperm : (∑ h ∈ s, (m - h : ℕ)) = ∑ j ∈ Icc 1 (m - 1), j := by
      refine sum_nbij' (m - ·) (m - ·) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      all_goals
        intro h hh
        have := mem_Icc.mp hh
        first | exact mem_Icc.mpr (by omega) | omega
    have hzero : (∑ j ∈ Icc 1 (m - 1), j) = ∑ j ∈ range m, j := by
      apply sum_subset
      · intro j hj
        have := mem_Icc.mp hj
        exact mem_range.mpr (by omega)
      · intro j hj hnotj
        have := mem_range.mp hj
        simp only [mem_Icc, not_and] at hnotj
        omega
    have hsum := Finset.sum_range_id_mul_two m
    rw [← Nat.cast_sum, hperm, hzero]
    have hreal := congrArg (fun n : ℕ ↦ (n : ℝ)) hsum
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at hreal
    rw [Nat.cast_sum]
    linarith
  have hsecond := sum_le_sum (s := s) fun h _ ↦ norm_sq_le_shifts (shift f h) (m - h)
    (norm_shift f hf h)
  simp only [G, sum_add_distrib, ← mul_sum] at h4 hsecond
  rw [hd] at hsecond
  calc
    _ ≤ _ := h4
    _ ≤ _ := by gcongr
    _ ≤ _ := by nlinarith

private noncomputable def halfSine (p j : ℕ) : ℝ :=
  1 / Real.sin (Real.pi * j / p)

private noncomputable def sineWeight {p : ℕ} (r : ZMod p) : ℝ :=
  halfSine p r.valMinAbs.natAbs

private lemma halfSine_pos {p j : ℕ} (hj : 0 < j) (hjp : j ≤ p / 2) :
    0 < halfSine p j := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hj' : (j : ℝ) < p := by exact_mod_cast (show j < p by omega)
  apply one_div_pos.mpr
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  exact (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left hj' Real.pi_pos)

private lemma weight_nonneg {p : ℕ} [NeZero p] (r : ZMod p) : 0 ≤ sineWeight r := by
  by_cases h : r = 0
  · simp [h, sineWeight, halfSine]
  · exact (halfSine_pos
      (Nat.pos_of_ne_zero (fun hz ↦ h ((ZMod.valMinAbs_eq_zero r).mp (Int.natAbs_eq_zero.mp hz))))
      r.natAbs_valMinAbs_le).le

private lemma phase_eq_of_residue {p : ℕ} [NeZero p] {s t : ℤ} (h : (s : ZMod p) = t) :
    phase p s = phase p t := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub s t p).mp h
  have ht : t = s + (p : ℤ) * k := by omega
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [ht, phase_add]
  suffices phase p ((p : ℤ) * k) = 1 by rw [this, mul_one]
  rw [phase, Int.cast_mul, Int.cast_natCast, show
    2 * (Real.pi : ℂ) * I * ((p : ℂ) * (k : ℂ)) / (p : ℂ) =
      (k : ℂ) * (2 * Real.pi * I) by field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma phase_chord {p : ℕ} [NeZero p] (t : ℤ) :
    ‖phase p t - 1‖ =
      2 * Real.sin (Real.pi * ((t : ZMod p).valMinAbs.natAbs : ℝ) / p) := by
  let r := (t : ZMod p)
  have hr : (r.valMinAbs : ZMod p) = t := ZMod.coe_valMinAbs r
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [phase_eq_of_residue hr.symm, phase_arg, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [show 2 * Real.pi * (r.valMinAbs : ℝ) / p / 2 =
    Real.pi * (r.valMinAbs : ℝ) / p by ring]
  have harg : |Real.pi * (r.valMinAbs : ℝ) / p| =
      Real.pi * (r.valMinAbs.natAbs : ℝ) / p := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hp, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have hle : (r.valMinAbs.natAbs : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast r.natAbs_valMinAbs_le.trans (Nat.div_le_self p 2)
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi, harg]
  exact (harg.trans_le (div_le_iff₀ hp |>.2 (by gcongr : _ ≤ Real.pi * (p : ℝ))))

private lemma linear_phase_le {p : ℕ} [NeZero p] (t u : ℤ) (m : ℕ)
    (ht : (t : ZMod p) ≠ 0) :
    ‖∑ x ∈ Icc 1 m, phase p (t * x + u)‖ ≤ min (m : ℝ) (sineWeight (t : ZMod p)) := by
  refine le_min (sum_norm_le_length _ _ fun _ ↦ phase_norm _ _) ?_
  let z := phase p t
  have hz : ‖z‖ = 1 := phase_norm _ _
  have hrewrite : (∑ x ∈ Icc 1 m, phase p (t * x + u)) =
      (∑ x ∈ Icc 1 m, z ^ x) * phase p u := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [phase_add, phase_mul_nat]
  rw [hrewrite, norm_mul, phase_norm, mul_one]
  have hprod := congrArg (fun w : ℂ ↦ ‖w‖) (geom_sum_Ico_mul z (by omega : 1 ≤ m + 1))
  rw [norm_mul, Finset.Ico_add_one_right_eq_Icc, phase_chord] at hprod
  have hsub := norm_sub_le (z ^ (m + 1)) (z ^ 1)
  simp only [norm_pow, hz, one_pow] at hsub
  have ht' : 0 < (t : ZMod p).valMinAbs.natAbs :=
    Nat.pos_of_ne_zero fun h ↦
      ht ((ZMod.valMinAbs_eq_zero (t : ZMod p)).mp (Int.natAbs_eq_zero.mp h))
  have hpos := halfSine_pos ht' (t : ZMod p).natAbs_valMinAbs_le
  have hs : 0 < Real.sin (Real.pi * ((t : ZMod p).valMinAbs.natAbs : ℝ) / p) :=
    one_div_pos.mp hpos
  apply (le_div_iff₀ hs).2
  linarith

private def cubic (a b c : ℤ) (x : ℕ) : ℤ :=
  a * x ^ 3 + b * x ^ 2 + c * x

private def shiftPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (m - 1)).sigma (fun h ↦ Icc 1 (m - h - 1)) |>.image
    (fun q ↦ (q.1, q.2))

private lemma mem_shiftPairs {m : ℕ} {q : ℕ × ℕ} :
    q ∈ shiftPairs m ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < m := by
  constructor
  · intro h
    rcases mem_image.mp h with ⟨⟨i,j⟩, hij, rfl⟩
    simp only [mem_sigma, mem_Icc] at hij
    change 0 < i ∧ 0 < j ∧ i + j < m
    omega
  · intro h
    exact mem_image.mpr ⟨⟨q.1,q.2⟩, by simp only [mem_sigma, mem_Icc]; omega, rfl⟩

private lemma cubic_fourth {p : ℕ} [Fact p.Prime] (a b c : ℤ) (ha : (6 * a : ZMod p) ≠ 0)
    (B : ℕ) (hB : 0 < B) (hBp : B ≤ p) :
    ‖∑ x ∈ Icc 1 B, phase p (cubic a b c x)‖ ^ 4 ≤ 3 * (B : ℝ) ^ 3 +
      8 * B * ∑ q ∈ shiftPairs B,
        min (B : ℝ) (sineWeight ((6 * a : ZMod p) * ((q.1 * q.2 : ℕ) : ZMod p))) := by
  let f (x : ℕ) := phase p (cubic a b c x)
  have hlin (h : ℕ) (hh : h ∈ Icc 1 (B - 1))
      (k : ℕ) (hk : k ∈ Icc 1 (B - h - 1)) :
      ‖∑ x ∈ Icc 1 (B - h - k), shift (shift f h) k x‖ ≤
        min (B : ℝ) (sineWeight ((6 * a : ZMod p) * ((h * k : ℕ) : ZMod p))) := by
    let t : ℤ := 6 * a * h * k
    let u : ℤ := a * (3 * (h : ℤ) ^ 2 * k + 3 * h * (k : ℤ) ^ 2) + 2 * b * h * k
    have hr (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hnp, ZMod.val_zero] at this
      omega
    have ht : (t : ZMod p) ≠ 0 := by
      have hh' := mem_Icc.mp hh
      have hk' := mem_Icc.mp hk
      push_cast [t]
      exact mul_ne_zero (mul_ne_zero ha (hr h (by omega) (by omega)))
        (hr k (by omega) (by omega))
    have heq (x : ℕ) : shift (shift f h) k x = phase p (t * x + u) := by
      simp only [shift, f, phase_conj, ← phase_add, cubic, Nat.cast_add]
      congr 1
      dsimp [t, u]
      ring
    simp_rw [heq]
    have hlen : ((B - h - k : ℕ) : ℝ) ≤ B := by exact_mod_cast (by omega : B - h - k ≤ B)
    refine (linear_phase_le t u (B - h - k) ht).trans (min_le_min hlen ?_)
    simp only [t, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, mul_assoc]
    rfl
  have H := norm_fourth_le_second_shifts f B hB (fun x ↦ phase_norm p (cubic a b c x))
  refine H.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 8 * B)) _)
  rw [shiftPairs, sum_image, sum_sigma]
  · exact sum_le_sum fun h hh ↦ sum_le_sum fun k hk ↦ hlin h hh k hk
  · rintro ⟨h,k⟩ _ ⟨i,j⟩ _ he
    simpa using he

-- Grouping shifts by their product and by its residue.

private lemma sum_le_fiber_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (g : β → ℝ) (C : ℝ)
    (hm : ∀ x ∈ s, f x ∈ t) (hg : ∀ y ∈ t, 0 ≤ g y)
    (hc : ∀ y ∈ t, ((s.filter fun x ↦ f x = y).card : ℝ) ≤ C) :
    ∑ x ∈ s, g (f x) ≤ C * ∑ y ∈ t, g y := by
  rw [← sum_fiberwise_of_maps_to hm (fun x ↦ g (f x)), mul_sum]
  refine sum_le_sum fun y hy ↦ ?_
  have hterm (x : α) (hx : x ∈ s.filter (fun x ↦ f x = y)) : g (f x) = g y :=
    congrArg g (mem_filter.mp hx).2
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc y hy) (hg y hy)

private lemma natCast_ne_zero_of_pos_lt {p n : ℕ} [NeZero p] (hn : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hnp, ZMod.val_zero] at hv
  omega

private lemma dist_mem_half {p : ℕ} [NeZero p] {r : ZMod p} (hr : r ≠ 0) :
    r.valMinAbs.natAbs ∈ Icc 1 (p / 2) :=
  mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h ↦
    hr ((ZMod.valMinAbs_eq_zero r).mp (Int.natAbs_eq_zero.mp h))), r.natAbs_valMinAbs_le⟩

private lemma sum_weights_le_half {p : ℕ} [NeZero p] [Fintype (ZMod p)] :
    ∑ r : ZMod p, sineWeight r ≤ 2 * ∑ j ∈ Icc 1 (p / 2), halfSine p j := by
  classical
  let s := (univ : Finset (ZMod p)).erase 0
  have hzero : sineWeight (0 : ZMod p) = 0 := by simp [sineWeight, halfSine]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), hzero, add_zero]
  change (∑ r ∈ s, halfSine p r.valMinAbs.natAbs) ≤ _
  apply sum_le_fiber_bound s _ (fun r ↦ r.valMinAbs.natAbs) _ _
  · exact fun r hr ↦ dist_mem_half (ne_of_mem_erase hr)
  · exact fun j hj ↦ (halfSine_pos (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).le
  · intro j _
    let S := s.filter (fun r ↦ r.valMinAbs.natAbs = j)
    change (S.card : ℝ) ≤ 2
    by_cases hS : S.Nonempty
    · obtain ⟨r, hr⟩ := hS
      have hsub : S ⊆ {r, -r} := by
        intro u hu
        have h := (mem_filter.mp hu).2.trans (mem_filter.mp hr).2.symm
        simpa using ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp h
      have hc := card_le_card hsub
      exact_mod_cast hc.trans (card_insert_le .. |>.trans (by simp))
    · simp [not_nonempty_iff_eq_empty.mp hS]

private lemma shift_product_le (B : ℕ) {q : ℕ × ℕ} (h : q ∈ shiftPairs B) :
    4 * (q.1 * q.2) ≤ B ^ 2 := by
  have hsum := (mem_shiftPairs.mp h).2.2
  have hk : (q.1 + q.2) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hsum.le 2
  nlinarith [sq_nonneg ((q.1 : ℤ) - q.2)]

private lemma card_mul_fiber_le (s : Finset (ℕ × ℕ))
    (hs : ∀ q ∈ s, 0 < q.1) (n : ℕ) (hn : n ≠ 0) :
    ((s.filter fun q ↦ q.1 * q.2 = n).card : ℝ) ≤ n.divisors.card := by
  exact_mod_cast (card_le_card_of_injOn (f := Prod.fst)
    (s := s.filter (fun q ↦ q.1 * q.2 = n)) (t := n.divisors)
    (fun q hq ↦ Nat.mem_divisors.mpr
      ⟨⟨q.2, (mem_filter.mp (mem_coe.mp hq)).2.symm⟩, hn⟩)
    (by
      intro q hq r hr he
      have hq' := mem_filter.mp (mem_coe.mp hq)
      have hr' := mem_filter.mp (mem_coe.mp hr)
      apply Prod.ext he
      have heq := hq'.2.trans hr'.2.symm
      rw [← he] at heq
      exact Nat.eq_of_mul_eq_mul_left (hs _ hq'.1) heq))

private lemma divisor_count_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ((m * n).divisors.card : ℝ) ≤ (m.divisors.card : ℝ) * n.divisors.card := by
  have hs := card_le_card_of_surjOn (s := m.divisors ×ˢ n.divisors) (t := (m * n).divisors)
    (fun q ↦ q.1 * q.2) (by
      intro d hd
      obtain ⟨j,k,hj,hk,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
      exact ⟨(j,k), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hj,hm⟩,
        Nat.mem_divisors.mpr ⟨hk,hn⟩⟩, rfl⟩)
  rw [card_product] at hs
  exact_mod_cast hs

private lemma short_weight_sum {p : ℕ} [Fact p.Prime] (A : ZMod p) (hA : A ≠ 0)
    (B : ℕ) (hB : 2 * B ^ 2 < p) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ n : ℕ, 0 < n → 8 * n ≤ p → (n.divisors.card : ℝ) ≤ D) :
    ∑ q ∈ shiftPairs B, min (B : ℝ) (sineWeight (A * ((q.1 * q.2 : ℕ) : ZMod p))) ≤
      D * ∑ j ∈ Icc 1 (p / 2), min (B : ℝ) (halfSine p j) := by
  let f (q : ℕ × ℕ) := (A * ((q.1 * q.2 : ℕ) : ZMod p)).valMinAbs.natAbs
  have hsmall (q : ℕ × ℕ) (hq : q ∈ shiftPairs B) : 8 * (q.1 * q.2) < p := by
    have := shift_product_le B hq
    omega
  have hpos (q : ℕ × ℕ) (hq : q ∈ shiftPairs B) : 0 < q.1 * q.2 := by
    obtain ⟨h,k,_⟩ := mem_shiftPairs.mp hq
    positivity
  change (∑ q ∈ shiftPairs B, min (B : ℝ) (halfSine p (f q))) ≤ _
  apply sum_le_fiber_bound (shiftPairs B) _ f (fun j ↦ min (B : ℝ) (halfSine p j)) D
  · intro q hq
    exact dist_mem_half (mul_ne_zero hA
      (natCast_ne_zero_of_pos_lt (hpos q hq) (by have := hsmall q hq; omega)))
  · exact fun j hj ↦ le_min (by positivity) (halfSine_pos (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).le
  · intro j _
    let S := (shiftPairs B).filter (fun q ↦ f q = j)
    change (S.card : ℝ) ≤ D
    by_cases hS : S.Nonempty
    swap
    · simpa [not_nonempty_iff_eq_empty.mp hS] using hD
    obtain ⟨r, hr⟩ := hS
    have hr' := (mem_filter.mp hr).1
    have hsub : S ⊆ (shiftPairs B).filter (fun q ↦ q.1 * q.2 = r.1 * r.2) := by
      intro q hq
      have hq' := (mem_filter.mp hq).1
      have hqval := hsmall q hq'
      have hrval := hsmall r hr'
      have h := (mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm
      refine mem_filter.mpr ⟨hq', ?_⟩
      rcases ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp h with hp | hp
      · have he := congrArg ZMod.val (mul_left_cancel₀ hA hp)
        simpa only [ZMod.val_natCast_of_lt (show q.1 * q.2 < p by omega),
          ZMod.val_natCast_of_lt (show r.1 * r.2 < p by omega)] using he
      · have he := mul_left_cancel₀ hA (by simpa only [mul_neg] using hp :
            A * ((q.1 * q.2 : ℕ) : ZMod p) = A * -((r.1 * r.2 : ℕ) : ZMod p))
        have hz : ((q.1 * q.2 + r.1 * r.2 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_add, he, neg_add_cancel]
        exact False.elim (natCast_ne_zero_of_pos_lt
          (by have := hpos q hq'; omega) (by omega) hz)
    exact (by exact_mod_cast card_le_card hsub : (S.card : ℝ) ≤ _).trans
      ((card_mul_fiber_le _ (fun q hq ↦ (mem_shiftPairs.mp hq).1) _
        (Nat.ne_of_gt (hpos r hr'))).trans (hdiv _ (hpos r hr') (hsmall r hr').le))

private lemma long_weight_sum {p : ℕ} [Fact p.Prime] (A : ZMod p)
    (B N : ℕ) (hN : ∀ q ∈ shiftPairs B, q.1 * q.2 ≤ N)
    (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ q ∈ shiftPairs B, ((q.1 * q.2).divisors.card : ℝ) ≤ D) :
    ∑ q ∈ shiftPairs B, min (B : ℝ) (sineWeight (A * ((q.1 * q.2 : ℕ) : ZMod p))) ≤
      D * ((N / p : ℕ) + 1 : ℝ) *
        ∑ r : ZMod p, sineWeight (A * r) := by
  classical
  let s := shiftPairs B
  let f (q : ℕ × ℕ) := q.1 * q.2
  let t := s.image f
  have hfirst := sum_le_fiber_bound s t f
    (fun n ↦ sineWeight (A * (n : ZMod p))) D
    (fun q hq ↦ mem_image_of_mem _ hq) (fun _ _ ↦ weight_nonneg _)
    (by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      obtain ⟨h₁,h₂,_⟩ := mem_shiftPairs.mp hq
      exact (card_mul_fiber_le s (fun r hr ↦ (mem_shiftPairs.mp hr).1) _
        (Nat.ne_of_gt (Nat.mul_pos h₁ h₂))).trans (hdiv q hq))
  have hsecond := sum_le_fiber_bound t (univ : Finset (ZMod p))
    (fun n : ℕ ↦ (n : ZMod p)) (fun r ↦ sineWeight (A * r))
    ((N / p : ℕ) + 1) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ weight_nonneg _)
    (by
      intro r _
      have hcard : (t.filter (fun n : ℕ ↦ (n : ZMod p) = r)).card ≤ (range (N / p + 1)).card := by
        refine card_le_card_of_injOn (f := fun n ↦ n / p) ?_ ?_
        · intro n hn
          obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp (mem_coe.mp hn)).1
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hN q hq)))
        · intro n hn m hm he
          have hr := (mem_filter.mp (mem_coe.mp hn)).2.trans
            (mem_filter.mp (mem_coe.mp hm)).2.symm
          have hmod := congrArg ZMod.val hr
          rw [ZMod.val_natCast, ZMod.val_natCast] at hmod
          have hn' := Nat.mod_add_div n p
          have hm' := Nat.mod_add_div m p
          change n / p = m / p at he
          rw [he, hmod] at hn'
          exact hn'.symm.trans hm'
      simp only [card_range] at hcard
      exact_mod_cast hcard)
  calc
    _ ≤ ∑ q ∈ s, sineWeight (A * ((f q : ℕ) : ZMod p)) :=
      sum_le_sum fun _ _ ↦ min_le_right _ _
    _ ≤ _ := hfirst
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsecond hD

private lemma row_weight_sum {p : ℕ} [Fact p.Prime] (A : ZMod p) (hA : A ≠ 0)
    (B : ℕ) (hBp : B ≤ p) :
    ∑ q ∈ shiftPairs B, min (B : ℝ) (sineWeight (A * ((q.1 * q.2 : ℕ) : ZMod p))) ≤
      B * ∑ r : ZMod p, sineWeight r := by
  classical
  rw [shiftPairs, sum_image, sum_sigma]
  swap
  · rintro ⟨h,k⟩ _ ⟨i,j⟩ _ he
    simpa using he
  calc
    _ ≤ ∑ h ∈ Icc 1 (B - 1), ∑ r : ZMod p, sineWeight r := by
      refine sum_le_sum fun h hh ↦ ?_
      have hh' := mem_Icc.mp hh
      refine (sum_le_sum fun _ _ ↦ min_le_right _ _).trans ?_
      simp only [Nat.cast_mul, ← mul_assoc]
      apply (sum_le_fiber_bound _ univ (fun k : ℕ ↦ (A * (h : ZMod p)) * (k : ZMod p))
        sineWeight 1 (fun _ _ ↦ mem_univ _) (fun _ _ ↦ weight_nonneg _) ?_).trans_eq (one_mul _)
      intro r _
      rw [Nat.cast_le_one]
      apply card_le_one.mpr
      intro i hi j hj
      have hi' := mem_Icc.mp (mem_filter.mp hi).1
      have hj' := mem_Icc.mp (mem_filter.mp hj).1
      have hz := mul_ne_zero hA (natCast_ne_zero_of_pos_lt (n := h) (by omega) (by omega))
      have he := congrArg ZMod.val
        (mul_left_cancel₀ hz ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B 1)
        (sum_nonneg fun _ _ ↦ weight_nonneg _)

-- Bounds for full and capped reciprocal-sine sums.

private lemma interval_sum_succ (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Icc 1 (m + 1), f j) = (∑ j ∈ Icc 1 m, f j) + f (m + 1) := by
  rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc,
    sum_Ico_succ_top (by omega : 1 ≤ m + 1)]

private lemma sum_Icc_cast (m : ℕ) : ∑ j ∈ Icc 1 m, (j : ℝ) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [interval_sum_succ, ih, Nat.cast_succ]; ring

private lemma sum_capped_reciprocals (B C : ℝ) (hB : 0 < B) (hC : 0 < C) (m : ℕ) :
    (∑ j ∈ Icc 1 m, min B (C / (j : ℝ))) ≤
      C * (1 + max 0 (Real.log ((m : ℝ) * B / C))) := by
  let z := C / B
  have hz : 0 < z := by positivity
  let F (x : ℝ) := if x ≤ z then B * x else C * (1 + Real.log (x / z))
  have ht : B * z = C := by dsimp [z]; field_simp
  have hstep (x : ℝ) (hx : 0 ≤ x) : min B (C / (x + 1)) ≤ F (x + 1) - F x := by
    have hx₁ : 0 < x + 1 := by linarith
    by_cases h₁ : x + 1 ≤ z
    · simpa only [F, ite_eq_left h₁, ite_eq_left (show x ≤ z by linarith),
        show B * (x + 1) - B * x = B by ring] using (min_le_left B (C / (x + 1)))
    · have h₁' : z < x + 1 := lt_of_not_ge h₁
      simp only [F, ite_eq_right h₁]
      by_cases h₀ : x ≤ z
      · rw [ite_eq_left h₀]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hz hx₁)
        rw [Real.log_div hz.ne' hx₁.ne'] at hlog
        rw [Real.log_div hx₁.ne' hz.ne']
        have hl : ((x + 1) - z) / (x + 1) ≤ Real.log (x + 1) - Real.log z := by
          rw [sub_div, div_self hx₁.ne']
          linarith
        have hb : C / (x + 1) ≤ B := (div_le_iff₀ hx₁).2 (by nlinarith)
        have he : C * ((x + 1 - z) / (x + 1)) +
            (C / (x + 1)) * (z - x) = C / (x + 1) := by field_simp; ring
        exact (min_le_right _ _).trans (by
          nlinarith [mul_le_mul_of_nonneg_left hl hC.le,
            mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h₀)])
      · have hx' : 0 < x := hz.trans (lt_of_not_ge h₀)
        rw [ite_eq_right h₀, Real.log_div hx₁.ne' hz.ne', Real.log_div hx'.ne' hz.ne']
        have hl := Real.log_le_sub_one_of_pos (div_pos hx' hx₁)
        rw [Real.log_div hx'.ne' hx₁.ne'] at hl
        have hid : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
        rw [hid] at hl
        refine (min_le_right _ _).trans ?_
        rw [div_eq_mul_inv]
        have haux : (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x := by
          rw [← one_div]
          linarith
        nlinarith only [mul_le_mul_of_nonneg_left haux hC.le]
  have hs (n : ℕ) : (∑ j ∈ Icc 1 n, min B (C / (j : ℝ))) ≤ F n := by
    induction n with
    | zero => simp [F, hz.le]
    | succ n ih =>
      rw [interval_sum_succ, Nat.cast_succ]
      linarith [hstep (n : ℝ) (Nat.cast_nonneg n)]
  refine (hs m).trans ?_
  by_cases hm : (m : ℝ) ≤ z
  · simp only [F, ite_eq_left hm]
    nlinarith [mul_le_mul_of_nonneg_left hm hB.le,
      mul_nonneg hC.le (le_max_left 0 (Real.log ((m : ℝ) * B / C)))]
  · simp only [F, ite_eq_right hm]
    rw [show (m : ℝ) / z = (m : ℝ) * B / C by dsimp [z]; rw [div_div_eq_mul_div]]
    gcongr
    exact le_max_right _ _

private lemma half_sine_pointwise {p j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p / 2) :
    halfSine p j ≤ (p / Real.pi) / j +
      (1 / Real.pi) * ((8 / 3) * (j : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hhalf : (j : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_iff₀ hp]
    have hj2 := Nat.le_div_two_iff_mul_two_le.mp hjp
    have : (j : ℝ) * 2 ≤ p := by exact_mod_cast hj2
    linarith
  have hx : 0 < (j : ℝ) / p := by positivity
  have hn : 3 / 4 ≤ 1 - ((j : ℝ) / p) ^ 2 := by nlinarith
  have ht := one_div_sin_pi_lt ((j : ℝ) / p) hx (by linarith)
  unfold halfSine
  rw [show Real.pi * (j : ℝ) / p = Real.pi * ((j : ℝ) / p) by ring]
  refine ht.le.trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [one_div_div]
    ring_nf
    rfl
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ 2 * ((j : ℝ) / p) / (3 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
      _ = _ := by ring

private lemma half_sine_error {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ j ∈ Icc 1 (p / 2), (1 / Real.pi) * ((8 / 3) * (j : ℝ) / p) ≤
      (p / Real.pi) / 3 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have hform : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show p = 2 * (p / 2) + 1 by omega)
  have hh : ((p / 2 : ℕ) : ℝ) * (((p / 2 : ℕ) : ℝ) + 1) ≤ (p : ℝ) ^ 2 / 4 := by
    rw [hform]
    ring_nf
    linarith
  calc
    _ = (1 / Real.pi * ((8 / 3) / p)) *
        (((p / 2 : ℕ) : ℝ) * (((p / 2 : ℕ) : ℝ) + 1) / 2) := by
      rw [← sum_Icc_cast, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
      calc
        _ ≤ (1 / Real.pi * ((8 / 3) / p)) * ((p : ℝ) ^ 2 / 4 / 2) := by gcongr
        _ = _ := by field_simp; ring

private lemma capped_half_sines {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (B : ℕ) (hB : 0 < B) (hsmall : (B : ℝ) ^ 2 < (p : ℝ) / 2) :
    ∑ j ∈ Icc 1 (p / 2), min (B : ℝ) (halfSine p j) ≤
      (p / Real.pi) * (Real.log p / 2 + 35 / 24) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  let C := (p : ℝ) / Real.pi
  have hC : 0 < C := by positivity
  have hterm (j : ℕ) (hj : j ∈ Icc 1 (p / 2)) :
      min (B : ℝ) (halfSine p j) ≤ min (B : ℝ) (C / j) +
        (1 / Real.pi) * ((8 / 3) * (j : ℝ) / p) := by
    have H := half_sine_pointwise (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
    change halfSine p j ≤ C / j + _ at H
    rcases min_cases (B : ℝ) (C / j) with ⟨e,_⟩ | ⟨e,_⟩
    · rw [e]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [e]
      exact (min_le_right _ _).trans H
  have hcap := sum_capped_reciprocals B C hBr hC (p / 2)
  let v := ((p / 2 : ℕ) : ℝ) * B / C
  have hvpos : 0 < v := by
    have : (0 : ℝ) < ((p / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p / 2 by omega)
    positivity
  have hv : v ≤ Real.pi * B / 2 := by
    have hh : (((p / 2 : ℕ) : ℝ) * 2) ≤ (p : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self p 2
    dsimp [v, C]
    rw [div_div_eq_mul_div, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Real.pi * (B : ℝ))]
  have hv2 : v ^ 2 ≤ (5 / 4) * (p : ℝ) := by
    have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hsq := pow_le_pow_left₀ hvpos.le hv 2
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg (B : ℝ))]
  have hlog : Real.log v ≤ Real.log p / 2 + 1 / 8 := by
    have H := Real.log_le_log (sq_pos_of_pos hvpos) hv2
    rw [Real.log_pow, Real.log_mul (by norm_num : (5 / 4 : ℝ) ≠ 0) hp.ne'] at H
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have H := sum_le_sum hterm
  rw [sum_add_distrib] at H
  have hmax : max 0 (Real.log v) ≤ Real.log p / 2 + 1 / 8 :=
    max_le (by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp3.trans' (by decide : 1 ≤ 3)
      linarith [Real.log_nonneg hp1]) hlog
  nlinarith [hcap, half_sine_error hp3, mul_le_mul_of_nonneg_left hmax hC.le]

private lemma sum_half_sines {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ j ∈ Icc 1 (p / 2), halfSine p j ≤ (p / Real.pi) * (Real.log p + 4 / 3 - Real.log 2) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let m := p / 2
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < p / 2 by omega)
  have hlog : Real.log (m : ℝ) ≤ Real.log p - Real.log 2 := by
    rw [← Real.log_div hp.ne' (by norm_num)]
    apply Real.log_le_log hm
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self p 2
  have hH : (∑ j ∈ Icc 1 m, 1 / (j : ℝ)) ≤ 1 + Real.log p - Real.log 2 := by
    calc
      _ = (harmonic m : ℝ) := by
        simp [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, one_div]
      _ ≤ _ := (harmonic_le_one_add_log _).trans (by linarith)
  have H := sum_le_sum (s := Icc 1 m)
    (fun _ hj ↦ half_sine_pointwise (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
  rw [sum_add_distrib] at H
  have heq : (∑ j ∈ Icc 1 m, (p / Real.pi) / (j : ℝ)) =
      (p / Real.pi) * ∑ j ∈ Icc 1 m, 1 / (j : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [heq] at H
  nlinarith [half_sine_error hp3, mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ p / Real.pi)]

-- Divisor counts for products and shifts of size at most p / 8.

private def smallPrimes (k : ℕ) : Finset ℕ :=
  (range (2 ^ k)).filter Nat.Prime

-- Round each candidate multiplier up to the next multiple of 1/1000.
private def primePowerNumerator (k q : ℕ) : ℕ :=
  (range (2 * k + 1)).sup (fun e ↦ (1000 * (e + 1) ^ k + q ^ e - 1) / q ^ e)

private lemma primePowerNumerator_ge (k q : ℕ) : 1000 ≤ primePowerNumerator k q := by
  have H := le_sup (f := fun e : ℕ ↦ (1000 * (e + 1) ^ k + q ^ e - 1) / q ^ e)
    (mem_range.mpr (show 0 < 2 * k + 1 by omega))
  change _ ≤ primePowerNumerator k q at H
  norm_num only [zero_add, one_pow, pow_zero, Nat.add_sub_cancel, Nat.div_one] at H
  exact H

private lemma primePower_bound (k q e : ℕ) (hq : 2 ≤ q) :
    (e + 1 : ℝ) ^ k ≤ (primePowerNumerator k q : ℝ) / 1000 * (q : ℝ) ^ e := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  induction e with
  | zero =>
    have hc : (1000 : ℝ) ≤ primePowerNumerator k q :=
      by exact_mod_cast primePowerNumerator_ge k q
    simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
    linarith
  | succ e ih =>
    by_cases he : e + 1 ≤ 2 * k
    · let d := q ^ (e + 1)
      let n := 1000 * (e + 1 + 1) ^ k
      have hd : 0 < d := pow_pos (by omega) _
      have hs : (n + d - 1) / d ≤ primePowerNumerator k q :=
        le_sup (f := fun e : ℕ ↦ (1000 * (e + 1) ^ k + q ^ e - 1) / q ^ e)
          (mem_range.mpr (Nat.lt_succ_of_le he))
      have hmul : n ≤ primePowerNumerator k q * d := by
        have hmod := Nat.mod_lt (n + d - 1) hd
        have hdiv := Nat.mod_add_div (n + d - 1) d
        have hprod := Nat.mul_le_mul_left d hs
        rw [Nat.mul_comm d (primePowerNumerator k q)]
          at hprod
        omega
      have hr : (1000 : ℝ) * ((e + 1 : ℝ) + 1) ^ k ≤
          (primePowerNumerator k q : ℝ) * (q : ℝ) ^ (e + 1) := by
        exact_mod_cast hmul
      rw [Nat.cast_succ, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
      linarith
    · have hk : (k : ℝ) * 2 ≤ (e : ℝ) + 1 :=
        by exact_mod_cast (show k * 2 ≤ e + 1 by omega)
      have he' : 0 < (e : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (show 0 < ((e : ℝ) + 1 + 1) / (e + 1)
        by positivity)
      have heq : ((e : ℝ) + 1 + 1) / (e + 1) - 1 = 1 / (e + 1) :=
        by field_simp; ring
      rw [heq] at hlog
      have hlog' : (k : ℝ) * Real.log (((e : ℝ) + 1 + 1) / (e + 1)) ≤ 1 / 2 := by
        refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)).trans ?_
        rw [mul_one_div, div_le_iff₀ he']
        linarith
      have hratio : (((e : ℝ) + 1 + 1) / (e + 1)) ^ k ≤ q := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
        exact (Real.exp_le_exp.mpr hlog').trans
          ((Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2)).trans
            (by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hq'))
      have hpow := mul_le_mul_of_nonneg_right hratio (pow_nonneg he'.le k)
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ he'.ne')] at hpow
      rw [Nat.cast_succ, pow_succ _ e]
      exact hpow.trans (by
        rw [mul_comm (q : ℝ), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (by positivity))

private lemma divisor_power_bound (n k v : ℕ) (hn : n ≠ 0)
    (hv : (∏ q ∈ smallPrimes k, primePowerNumerator k q) ≤
      1000 ^ (smallPrimes k).card * 2 ^ v) :
    (n.divisors.card : ℝ) ^ k ≤ (2 : ℝ) ^ v * n := by
  let s := n.primeFactors
  let T := smallPrimes k
  let F (q : ℕ) := (primePowerNumerator k q : ℝ) / 1000
  have hF (q : ℕ) : 1 ≤ F q := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000), one_mul]
    exact_mod_cast primePowerNumerator_ge k q
  let G (q : ℕ) := if q < 2 ^ k then F q else 1
  have hterm (q : ℕ) (hq : q ∈ s) : ((n.factorization q + 1 : ℕ) : ℝ) ^ k ≤
      G q * (q : ℝ) ^ n.factorization q := by
    by_cases hqk : q < 2 ^ k
    · simpa [G, F, hqk] using primePower_bound k q (n.factorization q)
        (Nat.prime_of_mem_primeFactors hq).two_le
    · have hq' : (2 : ℝ) ^ k ≤ q := by exact_mod_cast (le_of_not_gt hqk : 2 ^ k ≤ q)
      have hpow (e : ℕ) : e + 1 ≤ 2 ^ e := by
        induction e with
        | zero => decide
        | succ e ih => rw [pow_succ]; omega
      have hcast : ((n.factorization q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n.factorization q :=
        by exact_mod_cast hpow (n.factorization q)
      simp only [G, ite_eq_right hqk, one_mul]
      exact (pow_le_pow_left₀ (by positivity) hcast _).trans (by
        rw [← pow_mul, mul_comm (n.factorization q) k, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hq' _)
  have hT : (∏ q ∈ T, F q) ≤ (2 : ℝ) ^ v := by
    have hv' : (∏ q ∈ T, (primePowerNumerator k q : ℝ)) ≤ (1000 : ℝ) ^ T.card * 2 ^ v :=
      by exact_mod_cast hv
    simp only [F, prod_div_distrib, prod_const]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hv')
  have hfilter : s.filter (fun q ↦ q < 2 ^ k) ⊆ T := by
    intro q hq
    obtain ⟨hs,hlt⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hs⟩
  have hprod : (∏ q ∈ s, G q) ≤ (2 : ℝ) ^ v := by
    simp only [G, ← prod_filter]
    exact (prod_le_prod_of_subset_of_one_le₀ hfilter
      (fun q _ ↦ (hF q).trans' zero_le_one) (fun q _ _ ↦ hF q)).trans hT
  calc
    _ = ∏ q ∈ s, ((n.factorization q + 1 : ℕ) : ℝ) ^ k := by
      rw [Nat.card_divisors hn, Nat.cast_prod, Finset.prod_pow]
    _ ≤ ∏ q ∈ s, G q * (q : ℝ) ^ n.factorization q :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    _ = (∏ q ∈ s, G q) * n := by
      rw [prod_mul_distrib]
      exact congrArg ((∏ q ∈ s, G q) * ·) (by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- Evaluate the four finite products using kernel computation.
private lemma divisor_power_constants :
    (∏ q ∈ smallPrimes 5, primePowerNumerator 5 q) ≤ 1000 ^ (smallPrimes 5).card * 2 ^ 25 ∧
    (∏ q ∈ smallPrimes 6, primePowerNumerator 6 q) ≤ 1000 ^ (smallPrimes 6).card * 2 ^ 44 ∧
    (∏ q ∈ smallPrimes 7, primePowerNumerator 7 q) ≤ 1000 ^ (smallPrimes 7).card * 2 ^ 75 ∧
    (∏ q ∈ smallPrimes 8, primePowerNumerator 8 q) ≤ 1000 ^ (smallPrimes 8).card * 2 ^ 125 := by
  decide +kernel

private lemma exp_nat (n : ℕ) : Real.exp (n : ℝ) = Real.exp 1 ^ n :=
  (Real.exp_one_pow n).symm

private lemma log_twentyfour_lt : Real.log 24 < 3.18 := by
  rw [show (24 : ℝ) = 3 * 2 ^ (3 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  linarith [Real.log_three_lt_d9, Real.log_two_lt_d9]

private lemma log_ge_two_of_ge_twentyfour {x : ℝ} (hx : 24 ≤ x) : 2 ≤ Real.log x := by
  have h : Real.exp 2 < 24 := by
    rw [show Real.exp 2 = Real.exp 1 ^ (2 : ℕ) by
          exact_mod_cast exp_nat 2]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (h.le.trans hx)

private lemma concave_log_ratio : ConcaveOn ℝ (Set.Ici 24) (fun x ↦ x / Real.log x) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _) (f' := fun x ↦
    1 / Real.log x - 1 / (Real.log x) ^ 2) (f'' := fun x ↦
    (2 - Real.log x) / (x * (Real.log x) ^ 3)) ?_ ?_ ?_ ?_
  · intro x hx
    have hlog : Real.log x ≠ 0 := by linarith [log_ge_two_of_ge_twentyfour hx]
    exact (continuousAt_id.div (Real.continuousAt_log (by linarith [Set.mem_Ici.mp hx]))
      hlog).continuousWithinAt
  · intro x hx
    have hx' := Set.mem_Ici.mp (interior_subset hx)
    have hx0 : 0 < x := by linarith
    have hxlog : 0 < Real.log x := by linarith [log_ge_two_of_ge_twentyfour hx']
    have hd := (hasDerivAt_id x).div (Real.hasDerivAt_log hx0.ne') hxlog.ne'
    have he : 1 / Real.log x - 1 / Real.log x ^ 2 =
        (1 * Real.log x - id x * x⁻¹) / Real.log x ^ 2 := by
      simp only [id_eq]
      field_simp
    rw [he]
    exact hd.hasDerivWithinAt
  · intro x hx
    have hx' := Set.mem_Ici.mp (interior_subset hx)
    have hx0 : 0 < x := by linarith
    have hxlog : 0 < Real.log x := by linarith [log_ge_two_of_ge_twentyfour hx']
    have h := Real.hasDerivAt_log hx0.ne'
    have hd := ((hasDerivAt_const x (1 : ℝ)).div h hxlog.ne').sub
      ((hasDerivAt_const x (1 : ℝ)).div (h.pow 2) (pow_ne_zero 2 hxlog.ne'))
    convert hd.hasDerivWithinAt using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · intro x hx
    have hx' := Set.mem_Ici.mp (interior_subset hx)
    have hh := log_ge_two_of_ge_twentyfour hx'
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma log_ratio_chord {x l u k c : ℝ} (hl : 24 ≤ l) (hlu : l < u)
    (hxl : l ≤ x) (hxu : x ≤ u) (hk : 0 ≤ k)
    (hleft : l + c ≤ k * (l / Real.log l)) (hright : u + c ≤ k * (u / Real.log u)) :
    x + c ≤ k * (x / Real.log x) := by
  let a := (u - x) / (u - l)
  let b := (x - l) / (u - l)
  have hd : 0 < u - l := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a + b = 1 := by dsimp [a,b]; field_simp; ring
  have hx : a * l + b * u = x := by dsimp [a,b]; field_simp; ring
  have H := concave_log_ratio.2 (Set.mem_Ici.mpr hl) (Set.mem_Ici.mpr (hl.trans hlu.le)) ha hb hab
  simp only [smul_eq_mul, hx] at H
  calc
    x + c = a * (l + c) + b * (u + c) := by linear_combination -hx - c * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hleft ha)
      (mul_le_mul_of_nonneg_left hright hb)
    _ = k * (a * (l / Real.log l) + b * (u / Real.log u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H hk

private lemma divisor_bound_of_power {p n k v : ℕ} (hp : (0 : ℝ) < p) (hn : 0 < n)
    (hnp : 8 * n ≤ p) (hk : 0 < k) (hv : 3 ≤ v)
    (hpower : (n.divisors.card : ℝ) ^ k ≤ (2 : ℝ) ^ v * n)
    (hlog : Real.log p + ((v : ℝ) - 3) * 0.694 ≤
      ((k : ℝ) * 1.0661) * (Real.log p / Real.log (Real.log p))) :
    (n.divisors.card : ℝ) ≤ Real.exp (1.0661 / Real.log (Real.log p) * Real.log p) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcount : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr
      (show n.divisors.Nonempty from ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩)
  have hnp' : (n : ℝ) ≤ p / 8 := by
    have : (8 : ℝ) * n ≤ p := by exact_mod_cast hnp
    linarith
  have h1 := Real.log_le_log (pow_pos hcount k)
    (hpower.trans (mul_le_mul_of_nonneg_left hnp' (by positivity)))
  rw [Real.log_pow, Real.log_mul (by positivity : (2 : ℝ) ^ v ≠ 0)
    (by positivity : (p : ℝ) / 8 ≠ 0), Real.log_pow,
    Real.log_div hp.ne' (by norm_num),
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at h1
  have hv' : (3 : ℝ) ≤ v := by exact_mod_cast hv
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (v : ℝ) - 3 by linarith)
  have h3 : (k : ℝ) * Real.log (n.divisors.card : ℝ) ≤
      ((k : ℝ) * 1.0661) * (Real.log p / Real.log (Real.log p)) := by
    norm_num only [Nat.cast_ofNat] at h1
    nlinarith only [h1, h2, hlog,
      mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.694 by linarith [Real.log_two_lt_d9])
        (sub_nonneg.mpr hv')]
  apply (Real.log_le_iff_le_exp hcount).mp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply (mul_le_mul_iff_right₀ hk').mp
  convert h3 using 1; ring

private lemma log_ratio_endpoint {u a k v : ℝ} (hu : 1 < u) (hlog : Real.log u ≤ v)
    (ha : 0 ≤ a) (hnum : a * v ≤ k * u) : a ≤ k * (u / Real.log u) := by
  rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos hu)]
  exact (mul_le_mul_of_nonneg_left hlog ha).trans hnum

private lemma divisor_bound_medium {p n : ℕ} (hp : (0 : ℝ) < p) (hn : 0 < n)
    (hnp : 8 * n ≤ p) (hlo : 24 ≤ Real.log p) (hhi : Real.log p ≤ 2048) :
    (n.divisors.card : ℝ) ≤ Real.exp (1.0661 / Real.log (Real.log p) * Real.log p) := by
  have h24 := log_twentyfour_lt
  have hlog2 := Real.log_two_lt_d9
  have h64 : Real.log 64 < 4.16 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    linarith
  have h256 : Real.log 256 < 5.55 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    linarith
  have h1024 : Real.log 1024 < 6.94 := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]
    linarith
  have h2048 : Real.log 2048 < 7.63 := by
    rw [show (2048 : ℝ) = 2 ^ (11 : ℕ) by norm_num, Real.log_pow]
    linarith
  obtain ⟨h5,h6,h7,h8⟩ := divisor_power_constants
  by_cases h : Real.log p ≤ 64
  · apply divisor_bound_of_power hp hn hnp (k := 5) (v := 25) (by decide) (by decide)
      (divisor_power_bound n 5 25 hn.ne' h5)
    norm_num only [Nat.cast_ofNat]
    apply log_ratio_chord (by rfl : (24 : ℝ) ≤ 24) (by norm_num : (24 : ℝ) < 64) hlo h
      (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h24.le (by norm_num) (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h64.le (by norm_num) (by norm_num)
  by_cases h' : Real.log p ≤ 256
  · apply divisor_bound_of_power hp hn hnp (k := 6) (v := 44) (by decide) (by decide)
      (divisor_power_bound n 6 44 hn.ne' h6)
    norm_num only [Nat.cast_ofNat]
    apply log_ratio_chord (by norm_num : (24 : ℝ) ≤ 64) (by norm_num : (64 : ℝ) < 256)
      (le_of_not_ge h) h' (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h64.le (by norm_num) (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h256.le (by norm_num) (by norm_num)
  by_cases h'' : Real.log p ≤ 1024
  · apply divisor_bound_of_power hp hn hnp (k := 7) (v := 75) (by decide) (by decide)
      (divisor_power_bound n 7 75 hn.ne' h7)
    norm_num only [Nat.cast_ofNat]
    apply log_ratio_chord (by norm_num : (24 : ℝ) ≤ 256) (by norm_num : (256 : ℝ) < 1024)
      (le_of_not_ge h') h'' (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h256.le (by norm_num) (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h1024.le (by norm_num) (by norm_num)
  · apply divisor_bound_of_power hp hn hnp (k := 8) (v := 125) (by decide) (by decide)
      (divisor_power_bound n 8 125 hn.ne' h8)
    norm_num only [Nat.cast_ofNat]
    apply log_ratio_chord (by norm_num : (24 : ℝ) ≤ 1024) (by norm_num : (1024 : ℝ) < 2048)
      (le_of_not_ge h'') hhi (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h1024.le (by norm_num) (by norm_num)
    · exact log_ratio_endpoint (by norm_num) h2048.le (by norm_num) (by norm_num)

-- The sum over odd integers is compared with a telescoping sum of step size two.
private lemma sum_prime_log_surplus (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) {Q : ℝ} (hQ : 0 < Q) :
    ∑ q ∈ s, max 0 (Real.log (Q / (q : ℝ))) ≤ 0.54 * Q := by
  let g (q : ℕ) := max 0 (Real.log (Q / (q : ℝ)))
  have hg (q : ℕ) : 0 ≤ g q := le_max_left _ _
  have hqzero (q : ℕ) (hh : Q < q) : g q = 0 := by
    apply max_eq_left
    exact Real.log_nonpos (by positivity) ((div_le_iff₀ (by linarith : 0 < (q : ℝ))).2
      (by simpa using hh.le))
  have hqlog (q : ℕ) (hq : 0 < q) (hh : (q : ℝ) ≤ Q) : g q = Real.log (Q / q) := by
    apply max_eq_right
    exact Real.log_nonneg ((le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).2
      (by simpa using hh))
  by_cases htwo : (2 : ℝ) ≤ Q
  swap
  · have H : (∑ q ∈ s, g q) = 0 := sum_eq_zero fun q hq ↦ hqzero q
      ((lt_of_not_ge htwo).trans_le (by exact_mod_cast (hs q hq).two_le))
    rw [show (∑ q ∈ s, max 0 (Real.log (Q / (q : ℝ)))) = ∑ q ∈ s, g q by rfl, H]
    positivity
  let M := ⌊(Q - 1) / 2⌋₊
  let t := (Icc 1 M).image (fun j ↦ 2 * j + 1)
  have hnot : 2 ∉ t := by
    intro ht
    obtain ⟨j, _, hj⟩ := mem_image.mp ht
    omega
  have hM : 2 * (M : ℝ) + 1 ≤ Q := by
    have := Nat.floor_le (show 0 ≤ (Q - 1) / 2 by linarith)
    dsimp [M]
    linarith
  have hsub : (s.filter fun q : ℕ ↦ (q : ℝ) ≤ Q) ⊆ insert 2 t := by
    intro q hq
    obtain ⟨hq', hqQ⟩ := mem_filter.mp hq
    rcases (hs q hq').eq_two_or_odd with h | h
    · simp [h]
    · by_cases he : q = 2
      · simp [he]
      have hform : 2 * (q / 2) + 1 = q := by omega
      have hn : 1 ≤ q / 2 := by have := (hs q hq').two_le; omega
      have hb : q / 2 ≤ M := by
        apply Nat.le_floor
        have hc : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) + 1 = q := by exact_mod_cast hform
        linarith
      exact mem_insert_of_mem (mem_image.mpr ⟨q / 2, mem_Icc.mpr ⟨hn,hb⟩, hform⟩)
  have hbase : ∑ q ∈ s, g q ≤ g 2 + ∑ j ∈ Icc 1 M, g (2 * j + 1) := by
    calc
      _ = ∑ q ∈ s.filter (fun q : ℕ ↦ (q : ℝ) ≤ Q), g q := by
        rw [sum_filter]
        apply sum_congr rfl
        intro q _
        split_ifs with h
        · rfl
        · exact hqzero q (lt_of_not_ge h)
      _ ≤ ∑ q ∈ insert 2 t, g q :=
        sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ hg q)
      _ = _ := by
        rw [sum_insert hnot, sum_image]
        intro a _ b _ h
        change 2 * a + 1 = 2 * b + 1 at h
        omega
  let F (x : ℝ) := x * (1 + Real.log (Q / x))
  have hstep (x : ℝ) (hx : 0 < x) :
      2 * Real.log (Q / (x + 2)) ≤ F (x + 2) - F x := by
    have hx2 : 0 < x + 2 := by linarith
    have H := Real.log_le_sub_one_of_pos (div_pos hx2 hx)
    rw [Real.log_div hx2.ne' hx.ne'] at H
    have hfrac : (x + 2) / x - 1 = 2 / x := by field_simp; ring
    rw [hfrac] at H
    have H' := mul_le_mul_of_nonneg_left H hx.le
    rw [mul_comm x (2 / x), div_mul_cancel₀ _ hx.ne'] at H'
    simp only [F, Real.log_div hQ.ne' hx.ne', Real.log_div hQ.ne' hx2.ne']
    nlinarith only [H']
  have ht (m : ℕ) (hm : m ≤ M) :
      2 * (∑ j ∈ Icc 1 m, g (2 * j + 1)) ≤ F (2 * (m : ℝ) + 1) - F 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hmf : ((m + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hm
      have hg' := hqlog (2 * (m + 1) + 1) (by omega) (by
        push_cast at hmf ⊢
        linarith)
      rw [interval_sum_succ, hg']
      push_cast
      have H := hstep (2 * (m : ℝ) + 1) (by positivity)
      have he : (2 * ((m : ℝ) + 1) + 1) = 2 * (m : ℝ) + 1 + 2 := by ring
      rw [he]
      linarith [ih (by omega)]
  have hF : F (2 * (M : ℝ) + 1) ≤ Q := by
    have hpos : 0 < 2 * (M : ℝ) + 1 := by positivity
    have H := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hQ hpos)) hpos.le
    dsimp [F]
    have he : (2 * (M : ℝ) + 1) * (Q / (2 * (M : ℝ) + 1) - 1) =
        Q - (2 * (M : ℝ) + 1) := by field_simp
    rw [he] at H
    nlinarith only [H]
  have H := ht M le_rfl
  simp only [F, div_one, one_mul] at H
  change (∑ q ∈ s, g q) ≤ _
  rw [hqlog 2 (by decide) (by exact_mod_cast htwo), Real.log_div hQ.ne' (by norm_num)] at hbase
  have hlog := Real.log_le_sub_one_of_pos (div_pos hQ (by norm_num : (0 : ℝ) < 16))
  rw [Real.log_div hQ.ne' (by norm_num), show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
    Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog hbase
  dsimp [F] at hF
  linarith [Real.log_two_lt_d9]

private lemma log_increment'_sum (e : ℕ) :
    ∑ j ∈ Icc 1 e, Real.log (((j : ℝ) + 1) / (j : ℝ)) = Real.log ((e : ℝ) + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [interval_sum_succ, ih, Nat.cast_succ, Real.log_div (by positivity) (by positivity)]
    ring

private lemma log_ratio_three_halves : Real.log ((3 : ℝ) / 2) ≤ 0.42 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]

private lemma log_ratio_four_thirds : Real.log ((4 : ℝ) / 3) ≤ 0.3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.log_pow]
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

private lemma exp_bounds_for_surplus {T : ℝ} (hT : 7.5 ≤ T) :
    Real.exp (0.875 * T) + Real.exp (0.525 * T) + 2 * T * Real.exp (0.375 * T)
      ≤ 0.58 * Real.exp T := by
  have h1 : (2.5 : ℝ) ≤ Real.exp (15 / 16) := by
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at H
    linarith
  have h2 : (100 / 3 : ℝ) ≤ Real.exp (57 / 16) := by
    rw [show (57 / 16 : ℝ) = 3 + 9 / 16 by norm_num, Real.exp_add,
      show Real.exp 3 = Real.exp 1 ^ (3 : ℕ) by
          exact_mod_cast exp_nat 3]
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at H
    have h3 : (2.71 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos (9 / 16)).le]
  have h3 : (100 : ℝ) ≤ Real.exp (75 / 16) := by
    rw [show (75 / 16 : ℝ) = 4 + 11 / 16 by norm_num, Real.exp_add,
      show Real.exp 4 = Real.exp 1 ^ (4 : ℕ) by
          exact_mod_cast exp_nat 4]
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 16) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at H
    have h4 : (2.71 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    nlinarith [mul_le_mul_of_nonneg_right h4 (Real.exp_pos (11 / 16)).le]
  have hside (a r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c)
      (ha : 1 / c ≤ Real.exp (r * 7.5)) (har : a + r = 1) :
      Real.exp (a * T) ≤ c * Real.exp T := by
    have h := ha.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hr))
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 h) (Real.exp_pos (a * T)).le
    rw [show Real.exp (r * T) * c * Real.exp (a * T) = c * Real.exp T by
      rw [mul_right_comm, ← Real.exp_add, ← add_mul, add_comm r a, har, one_mul, mul_comm]] at hh
    simpa using hh
  have hA := hside 0.875 0.125 0.4 (by norm_num) (by norm_num)
    (by convert h1 using 1 <;> norm_num) (by norm_num)
  have hB := hside 0.525 0.475 0.03 (by norm_num) (by norm_num)
    (by convert h2 using 1 <;> norm_num) (by norm_num)
  have hT' : T ≤ 7.5 * Real.exp (0.625 * (T - 7.5)) := by
    have H := Real.add_one_le_exp (0.625 * (T - 7.5))
    linarith
  have hC : 2 * T * Real.exp (0.375 * T) ≤ 0.15 * Real.exp T := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by norm_num : (0:ℝ) ≤ 2))
      (Real.exp_pos (0.375 * T)).le
    have hrel : Real.exp (0.625 * (T - 7.5)) * Real.exp (0.375 * T) =
        Real.exp T / Real.exp (75 / 16) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    calc
      _ ≤ 15 * (Real.exp T / Real.exp (75 / 16)) := by
        convert H using 1
        rw [← hrel]
        ring
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
        nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos T).le]
  linarith

private lemma divisor_bound_large {p n : ℕ} (hn : 0 < n)
    (hnp : 8 * n ≤ p) (hL : 2048 < Real.log p) :
    (n.divisors.card : ℝ) ≤ Real.exp (1.0661 / Real.log (Real.log p) * Real.log p) := by
  let L := Real.log (p : ℝ)
  let T := Real.log L
  have hLp : 0 < L := by dsimp [L]; linarith
  have hT : 7.5 ≤ T := by
    have H := Real.log_le_log (by norm_num : (0 : ℝ) < 2048) hL.le
    rw [show (2048 : ℝ) = 2 ^ (11 : ℕ) by norm_num, Real.log_pow] at H
    dsimp [T, L]
    norm_num only [Nat.cast_ofNat] at H
    linarith [Real.log_two_gt_d9]
  have hTp : 0 < T := by linarith
  let ε := 0.8 / T
  have hε : 0 < ε := by positivity
  let K := ⌊2 * T⌋₊
  let d (j : ℕ) := Real.log (((j : ℝ) + 1) / (j : ℝ))
  let Q (j : ℕ) := Real.exp (d j / ε)
  have htail (q j : ℕ) (hq : q.Prime) (hj : K < j) : d j ≤ ε * Real.log q := by
    have hj' : 2 * T < (j : ℝ) :=
      (Nat.floor_lt (by positivity : 0 ≤ 2 * T)).1 hj
    have hpos : (0 : ℝ) < j := by linarith
    have H := Real.log_le_sub_one_of_pos (show 0 < ((j : ℝ) + 1) / j by positivity)
    have he : ((j : ℝ) + 1) / j - 1 = 1 / j := by field_simp; ring
    rw [he] at H
    refine H.trans ((one_div_le_one_div_of_le (by positivity) hj'.le).trans ?_)
    have hqlog : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num)
      (by exact_mod_cast hq.two_le)
    dsimp [ε]
    rw [show 1 / (2 * T) = (1 / 2) / T by ring, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_two_gt_d9]) hTp.le
  have hsurplus (q e : ℕ) (hq : q.Prime) :
      Real.log ((e : ℝ) + 1) ≤ (e : ℝ) * (ε * Real.log q) +
        ε * ∑ j ∈ Icc 1 K, max 0 (Real.log (Q j / (q : ℝ))) := by
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq.pos
    rw [← log_increment'_sum e]
    change (∑ j ∈ Icc 1 e, d j) ≤ _
    have H : (∑ j ∈ Icc 1 e, (d j - ε * Real.log q)) ≤
        ∑ j ∈ Icc 1 K, ε * max 0 (Real.log (Q j / (q : ℝ))) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 e) (fun j ↦ j ≤ K)]
      have hl : (∑ j ∈ (Icc 1 e).filter (fun j ↦ j ≤ K), (d j - ε * Real.log q)) ≤
          ∑ j ∈ Icc 1 K, ε * max 0 (Real.log (Q j / (q : ℝ))) := by
        refine (sum_le_sum fun j _ ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · have H' := mul_le_mul_of_nonneg_left
            (le_max_right 0 (Real.log (Q j / (q : ℝ)))) hε.le
          rw [Real.log_div (Real.exp_pos _).ne' hqr.ne', Real.log_exp] at H'
          have he : ε * (d j / ε - Real.log (q : ℝ)) = d j - ε * Real.log q := by
            field_simp
          have hrewrite : Real.log (Q j / (q : ℝ)) = d j / ε - Real.log q := by
            rw [Real.log_div (Real.exp_pos _).ne' hqr.ne', Real.log_exp]
          simpa only [hrewrite, he] using H'
        · intro j hj
          obtain ⟨h,jK⟩ := mem_filter.mp hj
          exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,jK⟩
        · intro j _ _
          exact mul_nonneg hε.le (le_max_left _ _)
      have hr : (∑ j ∈ (Icc 1 e).filter (fun j ↦ ¬j ≤ K), (d j - ε * Real.log q)) ≤ 0 :=
        sum_nonpos fun j hj ↦ sub_nonpos.mpr (htail q j hq (lt_of_not_ge (mem_filter.mp hj).2))
      linarith
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_sum] at H
    linarith
  have hQbound (j : ℕ) (hj : j ∈ Icc 1 K) :
      Q j ≤ (if j = 1 then Real.exp (0.875 * T) else 0) +
        (if j = 2 then Real.exp (0.525 * T) else 0) + Real.exp (0.375 * T) := by
    have hx := Real.exp_pos (0.375 * T)
    by_cases h1 : j = 1
    · subst j
      simp only [ite_true, show (1 : ℕ) ≠ 2 by decide, ite_false, add_zero]
      refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) hx.le
      dsimp [d, ε]
      norm_num
      have H := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 0.7 by
        linarith [Real.log_two_lt_d9]) hTp.le
      rw [div_div_eq_mul_div]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4 / 5)]
      linarith
    by_cases h2 : j = 2
    · subst j
      simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, zero_add]
      refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) hx.le
      dsimp [d, ε]
      norm_num
      rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4 / 5)]
      nlinarith [mul_le_mul_of_nonneg_right log_ratio_three_halves hTp.le]
    · simp only [h1,h2,ite_false,zero_add]
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hε]
      have hj3 : (3 : ℝ) ≤ j :=
        by exact_mod_cast (show 3 ≤ j by have := (mem_Icc.mp hj).1; omega)
      have hj0 : (0 : ℝ) < j := by linarith
      have hj' : ((j : ℝ) + 1) / j ≤ 4 / 3 := by
        rw [div_le_iff₀ hj0]
        linarith
      have H := (Real.log_le_log (by positivity) hj').trans log_ratio_four_thirds
      dsimp [d, ε]
      rw [show 0.375 * T * (0.8 / T) = 0.3 by field_simp; ring]
      exact H
  have hK : (K : ℝ) ≤ 2 * T := Nat.floor_le (by positivity)
  have hsumQ : ∑ j ∈ Icc 1 K, Q j ≤ 0.58 * L := by
    have H := sum_le_sum hQbound
    simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel] at H
    have h1 : (if 1 ∈ Icc 1 K then Real.exp (0.875 * T) else 0) ≤ Real.exp (0.875 * T) := by
      split_ifs
      · exact le_rfl
      · positivity
    have h2 : (if 2 ∈ Icc 1 K then Real.exp (0.525 * T) else 0) ≤ Real.exp (0.525 * T) := by
      split_ifs
      · exact le_rfl
      · positivity
    have HH := exp_bounds_for_surplus hT
    rw [Real.exp_log hLp] at HH
    linarith [mul_le_mul_of_nonneg_right hK (Real.exp_pos (0.375 * T)).le]
  let s := n.primeFactors
  have hs (q : ℕ) (hq : q ∈ s) : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hcard_pos : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr
      (show n.divisors.Nonempty from ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩)
  have hlogn : ∑ q ∈ s, (n.factorization q : ℝ) * Real.log q = Real.log (n : ℝ) := by
    have he : (∏ q ∈ s, (q : ℝ) ^ n.factorization q) = (n : ℝ) :=
      by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    rw [← he, Real.log_prod (fun q hq ↦ pow_ne_zero _ (by
      exact_mod_cast (hs q hq).ne_zero)), ← sum_congr rfl (fun q (_ : q ∈ s) ↦ Real.log_pow q _)]
  have hlogcard : Real.log (n.divisors.card : ℝ) =
      ∑ q ∈ s, Real.log ((n.factorization q : ℝ) + 1) := by
    rw [Nat.card_divisors hn.ne', Nat.cast_prod, Real.log_prod]
    · simp [s]
    · intro q _
      positivity
  have hnle : (n : ℝ) ≤ p := by exact_mod_cast (show n ≤ p by omega)
  apply (Real.log_le_iff_le_exp hcard_pos).mp
  rw [hlogcard]
  calc
    _ ≤ ∑ q ∈ s, ((n.factorization q : ℝ) * (ε * Real.log q) +
        ε * ∑ j ∈ Icc 1 K, max 0 (Real.log (Q j / (q : ℝ)))) :=
      sum_le_sum fun q hq ↦ hsurplus q (n.factorization q) (hs q hq)
    _ = ε * Real.log (n : ℝ) +
        ε * ∑ j ∈ Icc 1 K, ∑ q ∈ s, max 0 (Real.log (Q j / (q : ℝ))) := by
      simp_rw [sum_add_distrib, ← mul_sum, ← hlogn]
      rw [sum_comm]
      congr 2
      simp_rw [← mul_assoc, mul_comm _ ε, mul_assoc]
      rw [← mul_sum]
    _ ≤ ε * L + ε * (0.54 * (0.58 * L)) := by
      have hQsum : (∑ j ∈ Icc 1 K, ∑ q ∈ s, max 0 (Real.log (Q j / (q : ℝ)))) ≤
          0.54 * (0.58 * L) := calc
        _ ≤ ∑ j ∈ Icc 1 K, 0.54 * Q j :=
          sum_le_sum fun j _ ↦ sum_prime_log_surplus s hs (Real.exp_pos (d j / ε))
        _ = 0.54 * ∑ j ∈ Icc 1 K, Q j := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsumQ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hn) hnle) hε.le)
        (mul_le_mul_of_nonneg_left hQsum hε.le)
    _ ≤ _ := by
      dsimp [ε]
      change _ ≤ 1.0661 / T * L
      have h : (0 : ℝ) ≤ L / T := by positivity
      calc
        _ = (0.8 * (1 + 0.54 * 0.58)) * (L / T) := by ring
        _ ≤ _ := by rw [div_mul_eq_mul_div, mul_div_assoc]; gcongr; norm_num

private lemma divisor_bound {p n : ℕ} (hp : (0 : ℝ) < p) (hn : 0 < n)
    (hnp : 8 * n ≤ p) (hlo : 24 ≤ Real.log p) :
    (n.divisors.card : ℝ) ≤ Real.exp (1.0661 / Real.log (Real.log p) * Real.log p) := by
  by_cases hhi : Real.log p ≤ 2048
  · exact divisor_bound_medium hp hn hnp hlo hhi
  · exact divisor_bound_large hn hnp (lt_of_not_ge hhi)

private lemma log_lt_half {L : ℝ} (hL : 0 < L) : Real.log L < L / 2 := by
  have H := Real.log_le_sub_one_of_pos (show 0 < L / 2 by positivity)
  rw [Real.log_div hL.ne' (by norm_num)] at H
  linarith [Real.log_two_lt_d9]

private lemma exp_small_log {L : ℝ} (hlo : 1 ≤ L) (hhi : L ≤ 24) : Real.exp (L / 6) ≤ 4 * L := by
  have h : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  by_cases h6 : L ≤ 6
  · exact (Real.exp_le_exp.mpr (by linarith : L / 6 ≤ 1)).trans (h.trans (by linarith))
  by_cases h18 : L ≤ 18
  · calc
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2.72 ^ (3 : ℕ) := by
        rw [show Real.exp 3 = Real.exp 1 ^ (3 : ℕ) by
          exact_mod_cast exp_nat 3]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h _
      _ ≤ _ := by norm_num; linarith
  · calc
      _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2.72 ^ (4 : ℕ) := by
        rw [show Real.exp 4 = Real.exp 1 ^ (4 : ℕ) by
          exact_mod_cast exp_nat 4]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h _
      _ ≤ _ := by norm_num; linarith

private lemma nonzero_cubic_coefficient {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) : (6 * a : ZMod p) ≠ 0 := by
  have h2 := natCast_ne_zero_of_pos_lt (p := p) (n := 2) (by decide) (by omega)
  have h3 := natCast_ne_zero_of_pos_lt (p := p) (n := 3) (by decide) hp
  have ha' : (a : ZMod p) ≠ 0 := fun hz ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 hz)
  exact mul_ne_zero (by
    have he : (6 : ZMod p) = (2 : ZMod p) * 3 := by
      exact (Nat.cast_mul 2 3)
    rw [he]
    exact mul_ne_zero h2 h3) ha'

private lemma total_sine_weights {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (∑ r : ZMod p, sineWeight r) ≤ (6 / 5) * p * Real.log p ∧
    (24 ≤ Real.log p → (∑ r : ZMod p, sineWeight r) ≤ (2 / 3) * p * Real.log p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hL : 1 ≤ Real.log p :=
    (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp3))
  have hs := sum_weights_le_half (p := p)
  have H := hs.trans (mul_le_mul_of_nonneg_left (sum_half_sines hp3) (by norm_num))
  have hπ : (3.14 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hlog : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbound (c : ℝ) (hc : 0 ≤ c)
      (h : 2 * (Real.log p + 4 / 3 - Real.log 2) ≤ c * Real.pi * Real.log p) :
      (∑ r : ZMod p, sineWeight r) ≤ c * p * Real.log p := by
    refine H.trans ?_
    rw [show 2 * (p / Real.pi * (Real.log p + 4 / 3 - Real.log 2)) =
      (p / Real.pi) * (2 * (Real.log p + 4 / 3 - Real.log 2)) by ring]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  constructor
  · apply hbound _ (by norm_num)
    nlinarith only [hL, hlog, mul_le_mul_of_nonneg_right hπ (show 0 ≤ Real.log p by linarith)]
  · intro hL'
    apply hbound _ (by norm_num)
    nlinarith only [hL', hlog, mul_le_mul_of_nonneg_right hπ (show 0 ≤ Real.log p by linarith)]

private lemma block_count_le {p B : ℕ} (hp : 0 < p) (hsmall : (p : ℝ) / 2 < (B : ℝ) ^ 2) :
    ((B ^ 2 / 4 / p : ℕ) : ℝ) + 1 ≤ 2 / 3 * (1 + (B : ℝ) ^ 2 / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hMul : (1 / 2 : ℝ) < (B : ℝ) ^ 2 / p := (lt_div_iff₀ hp').2 (by linarith)
  by_cases hs : B ^ 2 < p
  · rw [Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt hs), Nat.cast_zero, zero_add]
    linarith
  · have hs' : (1 : ℝ) ≤ (B : ℝ) ^ 2 / p := (le_div_iff₀ hp').2
      (by rw [one_mul]; exact_mod_cast (le_of_not_gt hs : p ≤ B ^ 2))
    have hq : ((B ^ 2 / 4 / p : ℕ) : ℝ) ≤ (B : ℝ) ^ 2 / (4 * p) := by
      rw [le_div_iff₀ (by positivity)]
      have hn : 4 * (B ^ 2 / 4 / p * p) ≤ B ^ 2 :=
        (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self (B ^ 2 / 4) p)).trans
          (by simpa only [mul_comm 4] using Nat.div_mul_le_self (B ^ 2) 4)
      have hr : (4 : ℝ) * (((B ^ 2 / 4 / p : ℕ) : ℝ) * p) ≤ (B : ℝ) ^ 2 := by
        exact_mod_cast hn
      nlinarith only [hr]
    rw [show (B : ℝ) ^ 2 / (4 * p) = ((B : ℝ) ^ 2 / p) / 4 by ring] at hq
    linarith

private lemma fourth_rpow (x y : ℝ) (hx : 0 ≤ x) :
    (x ^ y) ^ (4 : ℕ) = x ^ (y * 4) := by
  rw [Real.rpow_mul hx, ← Real.rpow_natCast]
  rfl

private lemma take_fourth_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ (4 : ℕ) ≤ y ^ (4 : ℕ)) : x ≤ y := by
  exact (pow_le_pow_iff_left₀ hx hy (by decide : 4 ≠ 0)).1 h

@[expose] public section

/-- **Explicit bounds for incomplete cubic exponential sums.** Let $p \ge 3$ be a prime, write
$e_p(t) = e^{2\pi i t/p}$ and $\delta_p = \frac{1.0661}{\log \log p}$, let $a, b, c$ be integers
with $p \nmid a$, let $B$ be a positive integer, and put
$S = \sum_{x=1}^{B} e_p(a x^3 + b x^2 + c x)$. If $B < \sqrt{p/2}$, then
$|S| \le 1.1 \, B^{1/4} p^{1/4 + \delta_p/4} (\log p)^{1/4}$. If $\sqrt{p/2} < B \le p$, then
$|S| \le 1.38 \, (1 + p/B^2)^{1/4} B^{3/4} p^{\delta_p/2} (\log p)^{1/4}$.

The hypothesis $p \ge 3$ makes $\log \log p > 0$. For $p = 2$, $f(x) = x^3 + x$ and $B = 2$,
the sum equals $2$ while the second bound is below $0.86$.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.3 (`integers-2025-A48-thm-1-3`). -/
public theorem norm_incomplete_cubic_sum_le (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) (B : ℕ) (hB : 1 ≤ B) :
    ((B : ℝ) < Real.sqrt (p / 2) →
      ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 3 + b * x ^ 2 + c * x : ℤ) : ℂ) / p)‖ ≤
        1.1 * (B : ℝ) ^ ((1 : ℝ) / 4) *
            (p : ℝ) ^ ((1 : ℝ) / 4 + 1.0661 / Real.log (Real.log p) / 4) *
          Real.log p ^ ((1 : ℝ) / 4)) ∧
    (Real.sqrt (p / 2) < B → B ≤ p →
      ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 3 + b * x ^ 2 + c * x : ℤ) : ℂ) / p)‖ ≤
        1.38 * (1 + p / (B : ℝ) ^ 2) ^ ((1 : ℝ) / 4) * (B : ℝ) ^ ((3 : ℝ) / 4) *
            (p : ℝ) ^ (1.0661 / Real.log (Real.log p) / 2) *
          Real.log p ^ ((1 : ℝ) / 4))
    := by
  let : Fact p.Prime := ⟨hp⟩
  let L := Real.log (p : ℝ)
  let δ := 1.0661 / Real.log L
  let E := Real.exp (δ * L)
  let x := ‖∑ j ∈ Icc 1 B, phase p (cubic a b c j)‖
  let bR : ℝ := B
  have hB0 : 0 < B := hB
  have hb : 0 < bR := by dsimp [bR]; exact_mod_cast hB0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hL : 1 < L := by
    have H := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (show (3 : ℝ) ≤ p by exact_mod_cast hp3)
    dsimp [L]
    linarith [Real.log_three_gt_d9]
  have hLp : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hδ : 0 < δ := by positivity
  have hE : 8 ≤ E := by
    have h : (2.1322 : ℝ) ≤ δ * L := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
      linarith [log_lt_half (by linarith : 0 < L)]
    have hz : Real.log 8 ≤ 2.1322 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).1 (hz.trans h)
  have hδsmall (hs : L ≤ 24) : 1 / 3 ≤ δ := by
    dsimp [δ]
    rw [le_div_iff₀ hlog]
    linarith [(Real.log_le_log (by linarith : 0 < L) hs).trans_lt log_twentyfour_lt]
  have hE2 : 64 ≤ E ^ 2 := by nlinarith
  have hnorm : x ≤ bR := sum_norm_le_length _ _ (fun j ↦ phase_norm p (cubic a b c j))
  have hx0 : 0 ≤ x := norm_nonneg _
  have htriv := pow_le_pow_left₀ hx0 hnorm 4
  have hpr (r : ℝ) : (p : ℝ) ^ r = Real.exp (r * L) := by
    rw [Real.rpow_def_of_pos hp0, mul_comm r]
  have hdiv (hL' : 24 ≤ L) (n : ℕ) (hn : 0 < n) (hnp : 8 * n ≤ p) :
      (n.divisors.card : ℝ) ≤ E := divisor_bound hp0 hn hnp hL'
  have hsmallP (hL' : 24 ≤ L) : 3 < p := by
    by_contra! hn
    have H := Real.log_le_log hp0 (show (p : ℝ) ≤ 3 by exact_mod_cast hn)
    dsimp [L] at hL'
    linarith [Real.log_three_lt_d9]
  constructor
  · intro hshort
    have hsq : bR ^ 2 < (p : ℝ) / 2 := (Real.lt_sqrt hb.le).1 hshort
    have hbound : x ^ 4 ≤ 1.46 * bR * p * E * L := by
      by_cases hl : L ≤ 24
      · have hhalf : Real.exp (L / 2) ≤ 4 * L * E := by
          have he' : Real.exp (L / 6) * Real.exp (δ * L) ≤ 4 * L * E :=
            mul_le_mul_of_nonneg_right (exp_small_log hL.le hl) (Real.exp_pos (δ * L)).le
          rw [← Real.exp_add] at he'
          exact (Real.exp_le_exp.mpr (by
            nlinarith [mul_le_mul_of_nonneg_right (hδsmall hl) (show 0 ≤ L by linarith)])).trans he'
        have hpsq : Real.exp (L / 2) ^ 2 = (p : ℝ) := by
          rw [pow_two, ← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hp0]
        have hb' : bR ≤ 0.71 * Real.exp (L / 2) := by
          apply (pow_le_pow_iff_left₀ hb.le (by positivity) (by decide : 2 ≠ 0)).1
          rw [mul_pow, hpsq]
          nlinarith
        have hb3 : bR ^ 3 ≤ 1.42 * p * E * L := by
          calc
            _ ≤ (p / 2) * (0.71 * Real.exp (L / 2)) := by
              rw [pow_succ]
              gcongr
            _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hhalf hp0.le]
        exact htriv.trans (by
          nlinarith only [mul_le_mul_of_nonneg_left hb3 hb.le,
            mul_nonneg (by positivity : 0 ≤ bR * p) (by positivity : 0 ≤ E * L)])
      · have hl' : 24 ≤ L := le_of_not_ge hl
        have hBsq : 2 * B ^ 2 < p := by
          exact_mod_cast (show 2 * (B : ℝ) ^ 2 < p by linarith [hsq])
        have hBp : B ≤ p := by
          have hBr : (1 : ℝ) ≤ bR := by dsimp [bR]; exact_mod_cast hB
          have hbb : bR ≤ (p : ℝ) := by nlinarith
          dsimp [bR] at hbb
          exact_mod_cast hbb
        let A := (6 * a : ZMod p)
        have ha' : A ≠ 0 := nonzero_cubic_coefficient (hsmallP hl') a ha
        have H := cubic_fourth a b c ha' B hB0 hBp
        have HW := (short_weight_sum A ha' B hBsq E (by positivity) (hdiv hl')).trans
          (mul_le_mul_of_nonneg_left (capped_half_sines hp3 B hB0 hsq) (by positivity : 0 ≤ E))
        have hc : 8 * ((p : ℝ) / Real.pi * (L / 2 + 35 / 24)) ≤ 1.44 * p * L := by
          have hπ := mul_le_mul_of_nonneg_right (show (3.14 : ℝ) ≤ Real.pi by
            linarith [Real.pi_gt_d4]) (show 0 ≤ L by linarith)
          have hcoef : 8 * (L / 2 + 35 / 24) ≤ 1.44 * Real.pi * L := by
            nlinarith only [hπ, hl']
          have := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ (p : ℝ) / Real.pi by positivity)
          convert this using 1 <;> field_simp
        have hdiag : 3 * bR ^ 3 ≤ 0.02 * bR * p * E * L := by
          have ht : (1.5 : ℝ) ≤ 0.02 * E * L := by
            have hh := mul_le_mul hE hl' (by norm_num) (by positivity : 0 ≤ E)
            linarith
          have hB2 : 3 * bR ^ 2 ≤ 0.02 * p * E * L :=
            (by nlinarith only [hsq] : 3 * bR ^ 2 ≤ (p : ℝ) * 1.5).trans
              (by nlinarith only [mul_le_mul_of_nonneg_left ht hp0.le])
          nlinarith only [mul_le_mul_of_nonneg_left hB2 hb.le]
        refine H.trans ?_
        have ht := mul_le_mul_of_nonneg_left HW (show 0 ≤ 8 * bR by positivity)
        have ht' := mul_le_mul_of_nonneg_left hc (show 0 ≤ bR * E by positivity)
        change _ ≤ 1.46 * bR * p * E * L
        change 8 * bR * (∑ q ∈ shiftPairs B,
          min bR (sineWeight (A * ((q.1 * q.2 : ℕ) : ZMod p)))) ≤
          8 * bR * (E * (p / Real.pi * (L / 2 + 35 / 24))) at ht
        nlinarith only [ht, ht', hdiag]
    change x ≤ 1.1 * bR ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 4 + δ / 4) *
      L ^ ((1 : ℝ) / 4)
    apply take_fourth_root hx0 (by positivity)
    simp only [mul_pow, fourth_rpow _ _ hb.le, fourth_rpow _ _ hp0.le,
      fourth_rpow _ _ hLp.le]
    rw [show ((1 : ℝ) / 4 + δ / 4) * 4 = 1 + δ by ring, Real.rpow_add hp0, Real.rpow_one, hpr]
    norm_num
    nlinarith only [hbound, show 0 ≤ bR * p * E * L by positivity]
  · intro hlong hBp
    have hsq : (p : ℝ) / 2 < bR ^ 2 := (Real.sqrt_lt' hb).1 hlong
    have hfactor : 1 ≤ 1 + p / bR ^ 2 := le_add_of_nonneg_right (by positivity)
    have hbase : 64 ≤ E ^ 2 * L := by
      nlinarith only [hE2, mul_le_mul_of_nonneg_left hL.le (sq_nonneg E)]
    have hgoalbase : 0 ≤ (1 + p / bR ^ 2) * bR ^ 3 * E ^ 2 * L := by positivity
    have hnorm4 : x ^ 4 ≤ 3.6 * (1 + p / bR ^ 2) * bR ^ 3 * E ^ 2 * L := by
      have hthresh : (3 : ℝ) + 3.2 * E ^ 2 * L ≤ 3.6 * E ^ 2 * L := by linarith
      -- Use the triangle bound before estimating the shifted sums.
      by_cases ht : bR ≤ 3 * E ^ 2 * L
      · refine htriv.trans ?_
        calc
          bR ^ 4 ≤ 3 * bR ^ 3 * E ^ 2 * L := by
            nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ bR ^ 3 by positivity)]
          _ ≤ _ := by
            have H := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ bR ^ 3 * E ^ 2 * L by positivity)
            nlinarith only [H, hgoalbase]
      have hp4 : 3 < p := by
        by_contra! hp'
        have hbr : bR ≤ (3 : ℝ) := by dsimp [bR]; exact_mod_cast (hBp.trans hp')
        have H : (3 : ℝ) ≤ 3 * E ^ 2 * L := by linarith
        exact ht (hbr.trans H)
      let A := (6 * a : ZMod p)
      have ha' : A ≠ 0 := nonzero_cubic_coefficient hp4 a ha
      have HF := cubic_fourth a b c ha' B hB0 hBp
      have hrow := row_weight_sum A ha' B hBp
      have hsum := total_sine_weights hp3
      have row_case (c : ℝ) (hc : (∑ r : ZMod p, sineWeight r) ≤ c * p * L)
          (hcoef : 8 * c * p ≤ 3.2 * bR * E ^ 2) :
          x ^ 4 ≤ 3.6 * (1 + p / bR ^ 2) * bR ^ 3 * E ^ 2 * L := by
        have Hw := hrow.trans (mul_le_mul_of_nonneg_left hc hb.le)
        have H1 := mul_le_mul_of_nonneg_left Hw (show 0 ≤ 8 * bR by positivity)
        have H2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ bR ^ 2 * L by positivity)
        have H3 := mul_le_mul_of_nonneg_right hthresh (show 0 ≤ bR ^ 3 by positivity)
        have H4 := mul_le_mul_of_nonneg_right hfactor
          (show 0 ≤ (3.6 : ℝ) * bR ^ 3 * E ^ 2 * L by positivity)
        exact HF.trans (by nlinarith only [H1,H2,H3,H4])
      by_cases hlarge : 24 ≤ L
      · -- For longer intervals, a row-by-row estimate suffices.
        by_cases hrow' : 2 * (p : ℝ) ≤ bR * E ^ 2
        · apply row_case (2 / 3) (hsum.2 hlarge)
          nlinarith only [hrow', show 0 ≤ (p : ℝ) by positivity]
        · have hdiag : 3 * bR ^ 3 ≤ (0.04 : ℝ) * bR ^ 3 * E ^ 2 * L := by
            have H := mul_le_mul hE2 hlarge (by norm_num) (sq_nonneg E)
            nlinarith only [mul_le_mul_of_nonneg_left
              (show 3 ≤ 0.04 * (E ^ 2 * L) by linarith) (show 0 ≤ bR ^ 3 by positivity)]
          have hBp8 : 8 * B ≤ p := by
            have hbe := mul_le_mul_of_nonneg_left hE2 hb.le
            exact_mod_cast (show 8 * (B : ℝ) ≤ p by linarith [hbe])
          have hprod (q : ℕ × ℕ) (hq : q ∈ shiftPairs B) :
              ((q.1 * q.2).divisors.card : ℝ) ≤ E ^ 2 := by
            obtain ⟨h,k,hk⟩ := mem_shiftPairs.mp hq
            apply (divisor_count_mul_le h.ne' k.ne').trans
            rw [pow_two]
            exact mul_le_mul (hdiv hlarge q.1 h (by omega)) (hdiv hlarge q.2 k (by omega))
              (by positivity) (by positivity)
          have HW := long_weight_sum A B (B ^ 2 / 4)
            (fun q hq ↦ (Nat.le_div_iff_mul_le (by decide)).2 (by
              rw [mul_comm]; exact shift_product_le B hq)) (E ^ 2) (by positivity) hprod
          have hperm : (∑ r : ZMod p, sineWeight (A * r)) = ∑ r : ZMod p, sineWeight r := by
            exact Fintype.sum_equiv (Equiv.mulLeft₀ A ha') _ _ (fun _ ↦ rfl)
          rw [hperm] at HW
          have hW := (mul_le_mul (block_count_le hp.pos hsq) (hsum.2 hlarge)
            (sum_nonneg fun _ _ ↦ weight_nonneg _) (by positivity))
          have hW' := mul_le_mul_of_nonneg_left hW (sq_nonneg E)
          have hW'' := mul_le_mul_of_nonneg_left hW' (show 0 ≤ 8 * bR by positivity)
          have hf : (p : ℝ) * (1 + bR ^ 2 / p) =
              bR ^ 2 * (1 + p / bR ^ 2) := by field_simp; ring
          have heq : 8 * bR * (E ^ 2 * (2 / 3 * (1 + bR ^ 2 / p) * (2 / 3 * p * L))) =
              (32 / 9) * (1 + p / bR ^ 2) * bR ^ 3 * E ^ 2 * L := by
            calc
              _ = (32 / 9) * bR * E ^ 2 * L * (p * (1 + bR ^ 2 / p)) := by ring
              _ = _ := by rw [hf]; ring
          rw [heq] at hW''
          have hg := mul_le_mul_of_nonneg_right hfactor
            (show 0 ≤ (0.04 : ℝ) * bR ^ 3 * E ^ 2 * L by positivity)
          refine HF.trans ?_
          nlinarith only [hW'', mul_le_mul_of_nonneg_left HW (show 0 ≤ 8 * bR by positivity),
            hdiag, hg, hgoalbase]
      · have hE4 : (p : ℝ) ≤ E ^ 4 := by
          have hδ' := hδsmall (le_of_not_ge hlarge)
          rw [show (p : ℝ) = Real.exp L by rw [Real.exp_log hp0],
            show E ^ 4 = Real.exp (4 * (δ * L)) by
              dsimp [E]
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
              norm_num
              ring]
          apply Real.exp_le_exp.mpr
          have H := mul_nonneg (show (0 : ℝ) ≤ 4 * δ - 1 by linarith) hLp.le
          nlinarith only [H]
        apply row_case (6 / 5) hsum.1
        have H : 3 * E ^ 2 ≤ bR := by
          have := mul_le_mul_of_nonneg_left hL.le (show 0 ≤ 3 * E ^ 2 by positivity)
          linarith
        nlinarith only [hE4, mul_le_mul_of_nonneg_right H (sq_nonneg E)]
    change x ≤ 1.38 * (1 + p / bR ^ 2) ^ ((1 : ℝ) / 4) * bR ^ ((3 : ℝ) / 4) *
      (p : ℝ) ^ (δ / 2) * L ^ ((1 : ℝ) / 4)
    apply take_fourth_root hx0 (by positivity)
    simp only [mul_pow, fourth_rpow _ _ hb.le, fourth_rpow _ _ hp0.le,
      fourth_rpow _ _ hLp.le, fourth_rpow _ _ (show 0 ≤ 1 + p / bR ^ 2 by positivity)]
    rw [show δ / 2 * 4 = δ + δ by ring, Real.rpow_add hp0, hpr]
    norm_num
    nlinarith only [hnorm4, hgoalbase]

end

end MetaMathlibExt
