/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.Analysis.SpecialFunctions.Gamma.IterateRpow


/-!
# Iterated Gamma values as power towers

For every fixed point `z > 1`, base `b > exp (1 / exp 1)`, and starting value `x > z`,
iterated Gamma values have power-tower representations with one fixed height offset and
strictly increasing, convergent seeds. A logarithmic squeeze gives the asymptotic ratio
at the limiting seed.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 10 (`jis-2025-25.2.8-thm-10`).
-/

namespace MetaMathlibExt

open Real Filter Topology

private theorem iterate_Gamma_tendsto_atTop {z x : ℝ} (hz : 1 < z)
    (hΓz : Real.Gamma z = z) (hx : z < x) :
    Tendsto (fun n : ℕ => Real.Gamma^[n] x) atTop atTop := by
  have hz2 : 2 < z := by
    by_contra h
    have hc := Real.convexOn_Gamma.le_on_segment' (x := 1) (y := 2)
      (by norm_num) (by norm_num) (a := 2 - z) (b := z - 1)
      (by linarith) (by linarith) (by ring)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, max_self] at hc
    have he : (2 - z) * 1 + (z - 1) * 2 = z := by ring
    rw [he, hΓz] at hc
    linarith
  let δ := (x - z) / (z - 2)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hx) (by linarith)
  have hstep {y : ℝ} (hy : x ≤ y) : y + δ ≤ Real.Gamma y := by
    have hzy : z < y := hx.trans_le hy
    have hs := Real.convexOn_Gamma.slope_mono_adjacent
      (x := 2) (y := z) (z := y) (by norm_num) (by simp; linarith) hz2 hzy
    rw [hΓz, Real.Gamma_two] at hs
    have hp := (div_le_div_iff₀ (by linarith : 0 < z - 2) (sub_pos.mpr hzy)).mp hs
    have hδeq : δ * (z - 2) = x - z := div_mul_cancel₀ _ (by linarith : z - 2 ≠ 0)
    nlinarith
  have hbound (n : ℕ) : x + n * δ ≤ Real.Gamma^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hnonneg : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
      have hs := hstep (by linarith : x ≤ Real.Gamma^[n] x)
      push_cast
      linarith
  have ht : Tendsto (fun n : ℕ => x + n * δ) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  exact tendsto_atTop_mono hbound ht

private theorem Gamma_polynomial_upper {s : ℝ} (hs : 4 ≤ s) :
    Real.Gamma s ≤ 24 * s ^ (s - 4) := by
  let n := ⌊s⌋₊
  have hn : 4 ≤ n := Nat.le_floor (by linarith : (4 : ℝ) ≤ s)
  have hns : (n : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hsn : s ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one s).le
  have hfac : n.factorial ≤ 24 * n ^ (n - 4) := calc
    _ = (4 : ℕ).factorial * (5 : ℕ).ascFactorial (n - 4) := by
      rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hn]
    _ ≤ (4 : ℕ).factorial * (4 + (n - 4)) ^ (n - 4) :=
      Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add 4 (n - 4))
    _ = 24 * n ^ (n - 4) := by norm_num [Nat.add_sub_of_le hn]
  have hc : Real.Gamma s ≤ (n.factorial : ℝ) := by
    have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (a := s) (b := (n : ℝ) + 1)
      (by change 2 ≤ s; linarith) (by
        change 2 ≤ (n : ℝ) + 1
        have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
        linarith) hsn
    simpa only [Real.Gamma_nat_eq_factorial] using h
  have hcast : (n.factorial : ℝ) ≤ 24 * (n : ℝ) ^ (n - 4) := by exact_mod_cast hfac
  calc
    Real.Gamma s ≤ 24 * (n : ℝ) ^ (n - 4) := hc.trans hcast
    _ = 24 * (n : ℝ) ^ ((n : ℝ) - 4) := by rw [← Real.rpow_natCast, Nat.cast_sub hn]; norm_num
    _ ≤ 24 * s ^ ((n : ℝ) - 4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow (Nat.cast_nonneg n) hns
      have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    _ ≤ 24 * s ^ (s - 4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

private theorem Gamma_log_upper {s : ℝ} (hs : 4 ≤ s) :
    Real.log (Real.Gamma s) ≤ Real.log 24 + (s - 4) * Real.log s := by
  have hΓ := Real.Gamma_pos_of_pos (by linarith : 0 < s)
  have h := Real.log_le_log hΓ (Gamma_polynomial_upper hs)
  rw [Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) (by positivity),
    Real.log_rpow (by linarith : 0 < s)] at h
  exact h

private theorem shifted_power_bound {s : ℝ} (hs : 1 ≤ s) :
    s ^ (s - 1) ≤ Real.exp 1 * (s - 1) ^ (s - 1) := by
  rcases hs.eq_or_lt with rfl | hs
  · norm_num
  have ht : 0 < s - 1 := by linarith
  have hlog : Real.log s - Real.log (s - 1) ≤ 1 / (s - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < s) ht)
    rw [Real.log_div (by linarith : s ≠ 0) ht.ne'] at h
    convert h using 1
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_right hlog ht.le
  have hexp : Real.log s * (s - 1) ≤ 1 + Real.log (s - 1) * (s - 1) := by
    rw [one_div_mul_cancel ht.ne'] at hmul
    linarith
  rw [Real.rpow_def_of_pos (by linarith : 0 < s), Real.rpow_def_of_pos ht,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp

private theorem Gamma_comparison_bounds {b : ℝ} (hb : 1 < b) :
    ∀ᶠ s : ℝ in atTop,
      b ^ s < Real.Gamma s ∧
      (Real.Gamma s - 1) * Real.log (Real.Gamma s - 1) / Real.log b ≤
        b ^ ((s - 1) * Real.log (s - 1) / Real.log b) ∧
      s ≤ (s - 1) * Real.log (s - 1) / Real.log b := by
  have hblog : 0 < Real.log b := Real.log_pos hb
  have hlogtop : Tendsto (fun s : ℝ => Real.log (s - 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (by
      simpa only [id_eq, sub_eq_add_neg, add_comm] using
        (tendsto_const_nhds (x := (-1 : ℝ))).add_atTop
          (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop))
  filter_upwards [eventually_ge_atTop (24 : ℝ),
    eventually_ge_atTop (24 * Real.exp 1 / Real.log b),
    eventually_ge_atTop (2 * b * Real.exp 1 + 2),
    hlogtop.eventually_gt_atTop (2 * Real.log b),
    hlogtop.eventually_gt_atTop 2] with s hs hslarge hsbase hslog hslog2
  have hspos : 0 < s := by linarith
  have htpos : 0 < s - 1 := by linarith
  have hΓpos := Real.Gamma_pos_of_pos hspos
  have hΓ2 : 2 ≤ Real.Gamma s := by
    have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (a := 3) (b := s)
      (by norm_num) (by change 2 ≤ s; linarith) (by linarith)
    simpa using h
  have hΓlog : Real.log (Real.Gamma s) ≤ s ^ 2 := by
    have h := Gamma_log_upper (by linarith : 4 ≤ s)
    have hl := Real.log_le_self hspos.le
    have h24 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 24)
    have hh := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s - 4)
    nlinarith
  have hproduct : Real.Gamma s * Real.log (Real.Gamma s) ≤
      24 * Real.exp 1 / s * (s - 1) ^ (s - 1) := calc
    _ ≤ (24 * s ^ (s - 4)) * s ^ 2 :=
      mul_le_mul (Gamma_polynomial_upper (by linarith)) hΓlog
        (Real.log_nonneg (by linarith)) (by positivity)
    _ = 24 / s * s ^ (s - 1) := by
      rw [← Real.rpow_two, mul_assoc, ← Real.rpow_add hspos]
      have he : s ^ (s - 1) = s ^ (s - 2) * s := by
        rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add hspos, Real.rpow_one]
      rw [he]
      field_simp
      congr 1
      ring
    _ ≤ 24 / s * (Real.exp 1 * (s - 1) ^ (s - 1)) :=
      mul_le_mul_of_nonneg_left (shifted_power_bound (by linarith)) (by positivity)
    _ = _ := by ring
  have hconstant : 24 * Real.exp 1 / s ≤ Real.log b := by
    apply (div_le_iff₀ hspos).mpr
    have h := (div_le_iff₀ hblog).mp hslarge
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hbase : 2 * b < (s - 1) / Real.exp 1 := by
      apply (lt_div_iff₀ (Real.exp_pos 1)).mpr
      linarith
    have hlower := div_exp_one_rpow_lt_Gamma_add_one (by linarith : 1 ≤ s - 1)
    rw [sub_add_cancel] at hlower
    have hp : b ^ s < (2 * b) ^ (s - 1) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < b),
        Real.rpow_def_of_pos (by linarith : 0 < 2 * b)]
      apply Real.exp_lt_exp.mpr
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : b ≠ 0)]
      have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hsmall : Real.log b < (s - 1) * Real.log 2 := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at h ⊢
          exact h
        have hbself := Real.log_le_self (by linarith : 0 ≤ b)
        have he := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)
        nlinarith
      nlinarith
    exact hp.trans ((Real.rpow_lt_rpow (by linarith : 0 ≤ 2 * b) hbase htpos).trans hlower)
  · have hshift : (Real.Gamma s - 1) * Real.log (Real.Gamma s - 1) ≤
        Real.Gamma s * Real.log (Real.Gamma s) :=
      mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by linarith)) hΓpos.le
    have heq : b ^ ((s - 1) * Real.log (s - 1) / Real.log b) = (s - 1) ^ (s - 1) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < b), Real.rpow_def_of_pos htpos]
      congr 1
      field_simp
    rw [heq]
    apply (div_le_iff₀ hblog).mpr
    apply hshift.trans
    apply hproduct.trans
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hconstant
      (Real.rpow_pos_of_pos htpos (s - 1)).le
  · apply (le_div_iff₀ hblog).mpr
    have hh := mul_lt_mul_of_pos_left hslog htpos
    nlinarith

private theorem log_Gamma_shifted_asymptotic :
    Tendsto (fun s : ℝ => Real.log (Real.Gamma s) /
      ((s - 1) * Real.log (s - 1))) atTop (𝓝 1) := by
  have ht : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    simpa only [id_eq, sub_eq_add_neg, add_comm] using
      (tendsto_const_nhds (x := (-1 : ℝ))).add_atTop
        (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop)
  have hl : Tendsto (fun s : ℝ => Real.log (s - 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have hden : Tendsto (fun s : ℝ => (s - 1) * Real.log (s - 1)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hl
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    have hp := Real.log_pos (by linarith : 1 < s - 1)
    nlinarith
  have hlo : Tendsto (fun s : ℝ => 1 - 1 / Real.log (s - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hl)
  have hup : Tendsto (fun s : ℝ => 1 + (Real.log 24 + 1) /
      ((s - 1) * Real.log (s - 1))) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero, Function.comp_def] using
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hden).const_mul (Real.log 24 + 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · filter_upwards [eventually_ge_atTop (5 : ℝ)] with s hs
    have hsp : 0 < s - 1 := by linarith
    have hlp : 0 < Real.log (s - 1) := Real.log_pos (by linarith)
    have hh := div_exp_one_rpow_lt_Gamma_add_one (by linarith : 1 ≤ s - 1)
    rw [sub_add_cancel] at hh
    have hlog := (Real.log_lt_log (by positivity : 0 < ((s - 1) / Real.exp 1) ^ (s - 1)) hh).le
    rw [Real.log_rpow (by positivity), Real.log_div hsp.ne' (Real.exp_pos 1).ne',
      Real.log_exp] at hlog
    apply (le_div_iff₀ (mul_pos hsp hlp)).mpr
    convert hlog using 1
    field_simp
  · filter_upwards [eventually_ge_atTop (5 : ℝ)] with s hs
    have hsp : 0 < s - 1 := by linarith
    have hlp : 0 < Real.log (s - 1) := Real.log_pos (by linarith)
    have hp := shifted_power_bound (by linarith : 1 ≤ s)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0 < s) (s - 1)) hp
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_rpow (by linarith : 0 < s), Real.log_rpow hsp] at hlog
    have hb := Gamma_log_upper (by linarith : 4 ≤ s)
    have hls : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    have hprod : (s - 4) * Real.log s ≤ (s - 1) * Real.log s := by nlinarith
    apply (div_le_iff₀ (mul_pos hsp hlp)).mpr
    have htotal : Real.log (Real.Gamma s) ≤ (s - 1) * Real.log (s - 1) + Real.log 24 + 1 := by
      linarith
    convert htotal using 1
    field_simp
    ring

private theorem exists_bounded_inverse_orbit (f u : ℝ → ℝ) (a : ℕ → ℝ)
    (hf : StrictMono f) (hc : Continuous f)
    (hstep : ∀ n, f (a n) < a (n + 1))
    (hupper : ∀ n, u (a (n + 1)) ≤ f (u (a n)))
    (hle : ∀ n, a n ≤ u (a n)) :
    ∃ d : ℕ → ℝ, ∃ L : ℝ,
      (∀ n, a 0 ≤ d n ∧ d n ≤ u (a 0) ∧ f^[n] (d n) = a n) ∧
      StrictMono d ∧ Tendsto d atTop (𝓝 L) ∧
      (∀ n, f^[n] L ≤ u (a n)) ∧ (∀ n, a n ≤ f^[n] L) := by
  classical
  have hlo (n : ℕ) : f^[n] (a 0) ≤ a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hf.monotone ih).trans (hstep n).le
  have hup (n m : ℕ) : u (a (n + m)) ≤ f^[m] (u (a n)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply']
      exact (hupper (n + m)).trans (hf.monotone ih)
  have hex (n : ℕ) : ∃ t ∈ Set.Icc (a 0) (u (a 0)), f^[n] t = a n := by
    apply intermediate_value_Icc (hle 0) (hc.iterate n).continuousOn
    exact ⟨hlo n, (hle n).trans (by simpa using hup 0 n)⟩
  choose d hd using hex
  have hmono : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply (hf.iterate (n + 1)).lt_iff_lt.mp
    rw [Function.iterate_succ_apply', (hd n).2, (hd (n + 1)).2]
    exact hstep n
  have hdt : Tendsto d atTop (𝓝 (⨆ n, d n)) :=
    tendsto_atTop_ciSup hmono.monotone ⟨u (a 0), by
      rintro t ⟨n, rfl⟩
      exact (hd n).1.2⟩
  have hdl (n : ℕ) : d n ≤ ⨆ m, d m := hmono.monotone.ge_of_tendsto hdt n
  refine ⟨d, ⨆ n, d n, fun n => ⟨(hd n).1.1, (hd n).1.2, (hd n).2⟩,
    hmono, hdt, ?_, ?_⟩
  · intro n
    apply le_of_tendsto ((hc.iterate n).tendsto _ |>.comp hdt)
    filter_upwards [eventually_ge_atTop n] with m hm
    apply (hf.iterate (m - n)).le_iff_le.mp
    calc
      f^[m - n] (f^[n] (d m)) = a m := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm, (hd m).2]
      _ ≤ u (a m) := hle m
      _ = u (a (n + (m - n))) := by rw [Nat.add_sub_of_le hm]
      _ ≤ f^[m - n] (u (a n)) := hup n (m - n)
  · intro n
    rw [← (hd n).2]
    exact (hf.iterate n).monotone (hdl n)

private theorem normalize_inverse_orbit {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b)
    (d : ℕ → ℝ) (L : ℝ) (hd : StrictMono d) (hdt : Tendsto d atTop (𝓝 L))
    (hlarge : 1 ≤ d 0) :
    ∃ p M : ℕ, ∃ c : ℝ, ∃ q : ℕ → ℝ,
      1 < c ∧ c ≤ b ∧ (fun t : ℝ => b ^ t)^[p] c = L ∧
      (∀ n, 1 < q n ∧ q n ≤ b ∧ (fun t : ℝ => b ^ t)^[p] (q n) = d (M + n)) ∧
      StrictMono q ∧ Tendsto q atTop (𝓝 c) := by
  classical
  let f : ℝ → ℝ := fun t => b ^ t
  have hb1 : 1 < b := (Real.one_lt_exp_iff.mpr (by positivity)).trans hb
  have hf : StrictMono f := Real.strictMono_rpow_of_base_gt_one hb1
  have hc : Continuous f := continuous_const_rpow (by linarith : b ≠ 0)
  have hdl (n : ℕ) : d n ≤ L := hd.monotone.ge_of_tendsto hdt n
  -- when `L ≤ exp (1 / exp 1)`, take `p = 0` and `c = L`
  have hL1 : 1 < L := hlarge.trans_lt ((hd zero_lt_one).trans_le (hdl 1))
  obtain ⟨p, c, hcI, he⟩ : ∃ p : ℕ, ∃ c ∈ Set.Ioc (1 : ℝ) b, f^[p] c = L := by
    by_cases hL : Real.exp (1 / Real.exp 1) < L
    · obtain ⟨p, c, hcI, hpc⟩ := exists_tetration_eq_iterate_rpow hL hb (n := 1) (by decide)
      exact ⟨p, c, hcI, by simpa only [Function.iterate_one, Real.rpow_one] using hpc.symm⟩
    · exact ⟨0, L, ⟨hL1, (not_lt.1 hL).trans hb.le⟩, rfl⟩
  have hfirst : f^[p] 1 < L := by
    rw [← he]
    exact hf.iterate p hcI.1
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hdt.eventually_const_lt hfirst)
  have hex (n : ℕ) : ∃ t ∈ Set.Icc (1 : ℝ) c, f^[p] t = d (M + n) := by
    apply intermediate_value_Icc hcI.1.le (hc.iterate p).continuousOn
    exact ⟨(hM (M + n) (by omega)).le, he.symm ▸ hdl (M + n)⟩
  choose q hq using hex
  have hqlo (n : ℕ) : 1 < q n := by
    apply (hf.iterate p).lt_iff_lt.mp
    rw [(hq n).2]
    exact hM (M + n) (by omega)
  have hqm : StrictMono q := by
    intro n m hnm
    apply (hf.iterate p).lt_iff_lt.mp
    rw [(hq n).2, (hq m).2]
    exact hd (Nat.add_lt_add_left hnm M)
  have hqt : Tendsto q atTop (𝓝 (⨆ n, q n)) :=
    tendsto_atTop_ciSup hqm.monotone ⟨c, by
      rintro t ⟨n, rfl⟩
      exact (hq n).1.2⟩
  have hs : Tendsto (fun n => d (M + n)) atTop (𝓝 L) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat M).2 hdt
  have hsame : Tendsto (fun n => f^[p] (q n)) atTop (𝓝 L) := by
    simpa only [(hq _).2] using hs
  have hlim : (⨆ n, q n) = c :=
    (hf.iterate p).injective
      ((tendsto_nhds_unique ((hc.iterate p).tendsto _ |>.comp hqt) hsame).trans he.symm)
  rw [hlim] at hqt
  exact ⟨p, M, c, q, hcI.1, hcI.2, he,
    fun n => ⟨hqlo n, (hq n).1.2.trans hcI.2, (hq n).2⟩, hqm, hqt⟩

@[expose] public section

/-- **Iterated Gamma values as power towers.** Let $z > 1$ be a real number with
$\Gamma(z) = z$, let $b > e^{1/e}$ and $x > z$ be real numbers, let $\Gamma^n$ be the $n$-fold
iterate of $\Gamma$, and for a real number $c$ and $m \ge 0$ let $E_m(b, c)$ be the $m$-fold
iterate of $y \mapsto b^y$ starting at $c$. Then there are an integer $\ell$, a natural number
$N > 0$, a sequence $(c_n)$ of real numbers and a real number $L$ with the following
properties: for every $n \ge N$ we have $n + \ell \ge 0$, $1 < c_n \le b$ and
$\Gamma^n(x) = E_{n+\ell}(b, c_n)$; the sequence $(c_n)_{n \ge N}$ is strictly increasing and
converges to $L$; and
$E_{n+\ell}(b, L) / ((\Gamma^n(x) - 1) \ln(\Gamma^n(x) - 1)) \to 1 / \ln b$ as $n \to \infty$.

This is a corrected reading of the printed statement: $x > z$ for the printed $x \ge z$ (at
$x = z$ the orbit is constant while $E_{n+\ell}(b, c_n)$ tends to infinity); $\Gamma^n(x)$ for
the printed $\Gamma^n(k)$ ($k$ is unbound); and $c_n \le b$, the bound of the proof and of its
restatement in the proof of Theorem 12, for the printed $c_n \le 10$ (copied from Theorem 5).

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 10 (`jis-2025-25.2.8-thm-10`). -/
public theorem exists_iterate_Gamma_eq_iterate_rpow {z b x : ℝ} (hz : 1 < z)
    (hΓz : Real.Gamma z = z) (hb : Real.exp (1 / Real.exp 1) < b) (hx : z < x) :
    ∃ ℓ : ℤ, ∃ N : ℕ, 0 < N ∧ ∃ c : ℕ → ℝ, ∃ L : ℝ,
      (∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ b ∧
        Real.Gamma^[n] x = (fun y : ℝ => b ^ y)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
      StrictMonoOn c (Set.Ici N) ∧ Tendsto c atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (fun y : ℝ => b ^ y)^[((n : ℤ) + ℓ).toNat] L /
          ((Real.Gamma^[n] x - 1) * Real.log (Real.Gamma^[n] x - 1)))
        atTop (𝓝 (1 / Real.log b))
    := by
  have hb1 : 1 < b := (Real.one_lt_exp_iff.mpr (by positivity)).trans hb
  have hblog : 0 < Real.log b := Real.log_pos hb1
  have hxt := iterate_Gamma_tendsto_atTop hz hΓz hx
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (hxt.eventually ((Gamma_comparison_bounds hb1).and (eventually_ge_atTop (max b 5))))
  let K := B + 1
  let a : ℕ → ℝ := fun n => Real.Gamma^[K + n] x
  let f : ℝ → ℝ := fun t => b ^ t
  let u : ℝ → ℝ := fun t => (t - 1) * Real.log (t - 1) / Real.log b
  have hbounds (n : ℕ) := hB (K + n) (by dsimp only [K]; omega)
  have ha5 (n : ℕ) : 5 ≤ a n := (le_max_right b 5).trans (hbounds n).2
  have hstep (n : ℕ) : a (n + 1) = Real.Gamma (a n) := by
    dsimp only [a]
    rw [show K + (n + 1) = (K + n) + 1 by omega, Function.iterate_succ_apply']
  have hat : Tendsto a atTop atTop := by
    simpa only [a, Nat.add_comm] using (tendsto_add_atTop_iff_nat K).2 hxt
  have hf : StrictMono f := Real.strictMono_rpow_of_base_gt_one hb1
  have hc : Continuous f := continuous_const_rpow (by linarith : b ≠ 0)
  obtain ⟨d, D, hd, hdm, hdt, hu, hl⟩ := exists_bounded_inverse_orbit f u a hf hc
    (fun n => by rw [hstep n]; exact (hbounds n).1.1)
    (fun n => by rw [hstep n]; exact (hbounds n).1.2.1)
    (fun n => (hbounds n).1.2.2)
  have hlarge : Real.exp (1 / Real.exp 1) < d 0 :=
    hb.trans_le (((le_max_left b 5).trans (hbounds 0).2).trans (hd 0).1)
  obtain ⟨p, M, c, q, _, _, hpc, hq, hqm, hqt⟩ :=
    normalize_inverse_orbit hb d D hdm hdt
      ((Real.one_lt_exp_iff.mpr (by positivity)).trans hlarge).le
  have hpos (n : ℕ) : 0 < (a n - 1) * Real.log (a n - 1) := by
    have hn := ha5 n
    exact mul_pos (by linarith) (Real.log_pos (by linarith))
  have hlower (n : ℕ) : Real.logb b (a (n + 1)) ≤ f^[n] D := by
    have hn := ha5 (n + 1)
    have h := Real.log_le_log (by linarith : 0 < a (n + 1)) (hl (n + 1))
    rw [Function.iterate_succ_apply', Real.log_rpow (by linarith : 0 < b)] at h
    rw [Real.logb]
    apply (div_le_iff₀ hblog).mpr
    simpa only [mul_comm] using h
  have hlowlimit : Tendsto (fun n : ℕ => Real.logb b (a (n + 1)) /
      ((a n - 1) * Real.log (a n - 1))) atTop (𝓝 (1 / Real.log b)) := by
    convert (log_Gamma_shifted_asymptotic.comp hat).div_const (Real.log b) using 1
    ext n
    rw [hstep n, Real.logb]
    dsimp only [Function.comp_apply]
    ring
  have hratio : Tendsto (fun n : ℕ => f^[n] D /
      ((a n - 1) * Real.log (a n - 1))) atTop (𝓝 (1 / Real.log b)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlimit tendsto_const_nhds
    · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (hlower n) (hpos n).le
    · apply Eventually.of_forall
      intro n
      apply (div_le_iff₀ (hpos n)).mpr
      simpa only [u, div_eq_mul_inv, mul_comm, mul_left_comm, one_mul] using hu n
  refine ⟨(p : ℤ) - K, K + M, by dsimp only [K]; omega,
    fun n => q (n - (K + M)), c, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hnK : K ≤ n := by omega
    have hheight : ((n : ℤ) + ((p : ℤ) - K)).toNat = (n - K) + p := by omega
    refine ⟨by omega, (hq (n - (K + M))).1, (hq (n - (K + M))).2.1, ?_⟩
    rw [hheight, Function.iterate_add_apply, (hq (n - (K + M))).2.2,
      show M + (n - (K + M)) = n - K by omega, (hd (n - K)).2.2]
    dsimp only [a]
    rw [Nat.add_sub_of_le hnK]
  · intro n hn m hm hnm
    apply hqm
    simp only [Set.mem_Ici] at hn hm
    omega
  · apply (tendsto_add_atTop_iff_nat (K + M)).1
    simpa only [Nat.add_sub_cancel_right] using hqt
  · apply (tendsto_add_atTop_iff_nat K).1
    convert hratio using 1
    ext n
    have hheight : (((n + K : ℕ) : ℤ) + ((p : ℤ) - K)).toNat = n + p := by omega
    rw [hheight, Function.iterate_add_apply, hpc]
    dsimp only [a]
    rw [Nat.add_comm n K]

end

end MetaMathlibExt
