/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# The Selberg–Delange estimate for powers over function fields

A uniform estimate for convolution with the coefficients of $(1-qu^h)^{-z}$.
-/

open Filter Topology Complex

namespace MetaMathlibExt

noncomputable section

private def pochCoeff (z : ℂ) (m : ℕ) : ℂ :=
  (ascPochhammer ℂ m).eval z / (m.factorial : ℂ)

private def scaledCoeff (z : ℂ) (m : ℕ) : ℂ :=
  pochCoeff z m * m / (m : ℂ) ^ z

private lemma scaledCoeff_limit (z : ℂ) :
    Tendsto (scaledCoeff z) atTop (𝓝 (Gamma z)⁻¹) := by
  by_cases hz : Gamma z = 0
  · obtain ⟨k, rfl⟩ := (Gamma_eq_zero_iff z).mp hz
    rw [hz, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    simp [scaledCoeff, pochCoeff, ascPochhammer_eval_neg_natCast_of_lt hm]
  have hprod (m : ℕ) : ∏ j ∈ Finset.range m, (z + (j : ℂ)) =
      (ascPochhammer ℂ m).eval z := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval]
  have ht : Tendsto (fun m : ℕ => 1 + z * (1 / (m : ℂ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ) |>.const_mul z)
  have hlim := ((GammaSeq_tendsto_Gamma z).inv₀ hz).div ht one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0, ht.eventually_ne one_ne_zero] with m hm he
  have hm₀ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  apply (div_eq_iff he).mpr
  change (GammaSeq z m)⁻¹ = scaledCoeff z m * (1 + z * (1 / (m : ℂ)))
  rw [GammaSeq, Finset.prod_range_succ, hprod, inv_div, scaledCoeff, pochCoeff]
  have hp := (Complex.cpow_ne_zero_iff (x := (m : ℂ)) (y := z)).mpr (Or.inl hm₀)
  have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

private lemma norm_one_sub_le {A : ℝ} {z : ℂ} (hz : ‖z‖ ≤ A) : ‖1 - z‖ ≤ A + 1 := by
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

private lemma cpow_step {A : ℝ} (hA : 0 < A) {z : ℂ} (hz : ‖z‖ ≤ A)
    {y : ℝ} (hy : 1 ≤ y) (hy' : y ≤ 2) :
    ‖(1 + z * ((y : ℂ) - 1)) * (y : ℂ) ^ (-z) - 1‖ ≤
      A * (A + 1) * 2 ^ A * (y - 1) * (y - 1) := by
  let f (x : ℝ) := (1 + z * ((x : ℂ) - 1)) * (x : ℂ) ^ (-z)
  let g (x : ℝ) := z * (1 - z) * (x : ℂ) ^ (-z - 1) * ((x : ℂ) - 1)
  have hd (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) y) : HasDerivAt f (g x) x := by
    have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hid : HasDerivAt (fun w : ℂ => w) 1 (x : ℂ) := hasDerivAt_id' _
    have hpow : HasDerivAt (fun w : ℂ => w ^ (-z))
        (-z * (x : ℂ) ^ (-z - 1)) (x : ℂ) :=
      (hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx₀)).hasDerivAt
    have h := ((hid.sub_const 1).const_mul z).const_add 1
    convert (h.mul hpow).comp_ofReal using 1
    dsimp [g]
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx₀.ne'), Complex.cpow_one]
    have hx' := Complex.ofReal_ne_zero.mpr hx₀.ne'
    field_simp
    ring
  have hb (x : ℝ) (hx : x ∈ Set.Ico (1 : ℝ) y) :
      ‖g x‖ ≤ A * (A + 1) * 2 ^ A * (y - 1) := by
    have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hpow : x ^ (-z - 1).re ≤ (2 : ℝ) ^ A := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hx.1 (z := A) ?_)
        (Real.rpow_le_rpow hx₀.le (hx.2.le.trans hy') hA.le)
      rw [sub_re, one_re]
      linarith [Complex.re_le_norm (-z), norm_neg z]
    have hnorm : ‖(x : ℂ) - 1‖ = x - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hx.1)]
    unfold g
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx₀, hnorm]
    have hx1 := sub_nonneg.mpr hx.1
    have h1 := norm_one_sub_le hz
    gcongr
    exact hx.2.le
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hd x hx).hasDerivWithinAt) hb y (Set.right_mem_Icc.mpr hy)
  simpa [f] using hm

private lemma scaledCoeff_step {A : ℝ} (hA : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ A → ∀ m : ℕ, 1 ≤ m →
      ‖scaledCoeff z (m + 1) - scaledCoeff z m‖ ≤
        ‖scaledCoeff z m‖ * (D * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1))) := by
  let C := A * (A + 1) * 2 ^ A
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C * 2, by positivity, fun z hz m hm => ?_⟩
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  let y := ((m : ℝ) + 1) / m
  have hy : 1 ≤ y := (le_div_iff₀ hm₀).mpr (by linarith)
  have hy' : y ≤ 2 := (div_le_iff₀ hm₀).mpr (by linarith)
  have heq : scaledCoeff z (m + 1) =
      scaledCoeff z m * ((1 + z * ((y : ℂ) - 1)) * (y : ℂ) ^ (-z)) := by
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have hp : (m : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hm')
    have hpow : (y : ℂ) ^ (-z) = (m : ℂ) ^ z / ((m : ℂ) + 1) ^ z := by
      rw [cpow_neg, show y = ((m : ℝ) + 1) / m from rfl, Complex.ofReal_div,
        div_cpow_ofReal_nonneg (by positivity) hm₀.le, inv_div]
      push_cast
      rfl
    rw [hpow, scaledCoeff, scaledCoeff, pochCoeff, pochCoeff, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    unfold y
    push_cast
    field_simp
    ring
  rw [heq, ← mul_sub_one, norm_mul]
  refine mul_le_mul_of_nonneg_left ((cpow_step hA hz hy hy').trans ?_) (norm_nonneg _)
  have he : y - 1 = 1 / (m : ℝ) := by unfold y; field_simp; ring
  rw [he]
  change C * _ * _ ≤ _
  rw [mul_assoc C (1 / (m : ℝ)), mul_assoc C 2]
  apply mul_le_mul_of_nonneg_left _ hC
  field_simp
  linarith

private lemma scaledCoeff_estimate {A : ℝ} (hA : 0 < A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ℂ, ‖z‖ ≤ A → ‖(Gamma z)⁻¹‖ ≤ L ∧
      ∀ m : ℕ, 1 ≤ m → ‖scaledCoeff z m - (Gamma z)⁻¹‖ ≤ L / m := by
  obtain ⟨D, hD, hstep⟩ := scaledCoeff_step hA
  let U := A * Real.exp D
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨U + U * D, by positivity, fun z hz => ?_⟩
  have hbound (m : ℕ) (hm : 1 ≤ m) : ‖scaledCoeff z m‖ ≤ U := by
    suffices ‖scaledCoeff z m‖ ≤ A * Real.exp (D * (1 - 1 / (m : ℝ))) by
      refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
      exact mul_le_of_le_one_right hD (sub_le_self _ (by positivity))
    induction m, hm using Nat.le_induction with
    | base => simpa [scaledCoeff, pochCoeff, ascPochhammer_succ_eval] using hz
    | succ m hm ih =>
      let r := D * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1))
      calc
        ‖scaledCoeff z (m + 1)‖ ≤
            ‖scaledCoeff z (m + 1) - scaledCoeff z m‖ + ‖scaledCoeff z m‖ :=
          norm_le_norm_sub_add _ _
        _ ≤ ‖scaledCoeff z m‖ * r + ‖scaledCoeff z m‖ :=
          add_le_add_left (hstep z hz m hm) _
        _ = ‖scaledCoeff z m‖ * (r + 1) := by ring
        _ ≤ ‖scaledCoeff z m‖ * Real.exp r :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp r) (norm_nonneg _)
        _ ≤ A * Real.exp (D * (1 - 1 / (m : ℝ))) * Real.exp r :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
          congr 2
          unfold r
          ring
  constructor
  · apply le_of_tendsto (scaledCoeff_limit z).norm
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (hbound m hm).trans (le_add_of_nonneg_right (by positivity))
  intro m hm
  apply le_of_tendsto ((tendsto_const_nhds (x := scaledCoeff z m)).sub
    (scaledCoeff_limit z)).norm
  filter_upwards [eventually_ge_atTop m] with k hk
  have hd : ‖scaledCoeff z m - scaledCoeff z k‖ ≤
      U * D * (1 / (m : ℝ) - 1 / (k : ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk₀ : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hr : 0 ≤ D * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        exact mul_nonneg hD (sub_nonneg.mpr (one_div_le_one_div_of_le hk₀ (by linarith)))
      have hb := (hstep z hz k (hm.trans hk)).trans
        (mul_le_mul_of_nonneg_right (hbound k (hm.trans hk)) hr)
      rw [norm_sub_rev] at hb
      apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (scaledCoeff z k) _)
      apply le_trans (add_le_add ih hb)
      rw [Nat.cast_succ]
      exact le_of_eq (by ring)
  refine hd.trans ?_
  rw [← mul_one_div (U + U * D)]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU) (by positivity))

private def mainCoeff (z : ℂ) (h n : ℕ) : ℂ :=
  (n : ℂ) ^ (z - 1) * (h : ℂ) ^ (1 - z) * (Gamma z)⁻¹

private def kernelCoeff (z : ℂ) (h n a : ℕ) : ℂ :=
  if a ≤ n then pochCoeff z ((n - a) / h) else 0

private lemma norm_cpow_shift {A : ℝ} {z : ℂ} (hz : ‖z‖ ≤ A) {x : ℝ} (hx : 1 ≤ x) :
    ‖(x : ℂ) ^ (1 - z)‖ ≤ x ^ A * x := by
  have hx₀ := lt_of_lt_of_le zero_lt_one hx
  rw [norm_cpow_eq_rpow_re_of_pos hx₀, ← Real.rpow_add_one hx₀.ne']
  apply Real.rpow_le_rpow_of_exponent_le hx
  rw [sub_re, one_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]

private lemma cpow_shift {A : ℝ} (hA : 0 < A) {z : ℂ} (hz : ‖z‖ ≤ A)
    {h y : ℝ} (hh : 1 ≤ h) (hy : h ≤ y) :
    ‖(y : ℂ) ^ (1 - z) - (h : ℂ) ^ (1 - z)‖ ≤ (A + 1) * y ^ A * (y - h) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ => (x : ℂ) ^ (1 - z))
    (f' := fun x : ℝ => (1 - z) * (x : ℂ) ^ (1 - z - 1))
    (b := y) ?_ ?_ y (Set.right_mem_Icc.mpr hy)
  · intro x hx
    have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one (hh.trans hx.1)
    exact (hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hx₀)).hasDerivAt.comp_ofReal.hasDerivWithinAt
  · intro x hx
    have hx₁ := hh.trans hx.1
    have hx₀ := lt_of_lt_of_le zero_lt_one hx₁
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx₀, sub_re, sub_re, one_re]
    refine mul_le_mul (norm_one_sub_le hz) ?_ (by positivity) (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le hx₁ ?_).trans
      (Real.rpow_le_rpow hx₀.le hx.2.le hA.le)
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]

private lemma shift_estimate {A L : ℝ} (hA : 0 < A) (hL : 0 ≤ L) {z : ℂ} (hz : ‖z‖ ≤ A)
    {s : ℂ} (hG : ‖(Gamma z)⁻¹‖ ≤ L) {m n a h : ℝ}
    (hs : ‖s - (Gamma z)⁻¹‖ ≤ L / m) (hm : 1 ≤ m) (hh : 1 ≤ h)
    (ha : 0 ≤ a) (hn : n = h * m + a) :
    n * ‖(↑(n / m) : ℂ) ^ (1 - z) * s - (h : ℂ) ^ (1 - z) * (Gamma z)⁻¹‖ ≤
      L * (A + 2) * h ^ (A + 2) * (a + 1) ^ (2 * A + 2) := by
  let y := n / m
  let X := h * (a + 1)
  have hm₀ : 0 < m := by linarith
  have hh₀ : 0 < h := by linarith
  have hn₀ : 0 ≤ n := by rw [hn]; positivity
  have hy : h ≤ y := (le_div_iff₀ hm₀).mpr (by linarith)
  have hy₀ : 0 < y := hh₀.trans_le hy
  have hyX : y ≤ X := by
    apply (div_le_iff₀ hm₀).mpr
    unfold X
    have hhm := one_le_mul_of_one_le_of_one_le hh hm
    nlinarith [mul_le_mul_of_nonneg_right hhm ha]
  have haX : a ≤ X := (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) hh)
  have hX : 0 < X := hy₀.trans_le hyX
  have hp : y ^ A ≤ X ^ A := Real.rpow_le_rpow hy₀.le hyX hA.le
  have hdiff : n * (y - h) = a * y := by
    unfold y
    field_simp
    rw [hn]
    ring
  have he : (y : ℂ) ^ (1 - z) * s - (h : ℂ) ^ (1 - z) * (Gamma z)⁻¹ =
      (y : ℂ) ^ (1 - z) * (s - (Gamma z)⁻¹) +
      ((y : ℂ) ^ (1 - z) - (h : ℂ) ^ (1 - z)) * (Gamma z)⁻¹ := by ring
  rw [he]
  calc
    _ ≤ n * (y ^ A * y * (L / m) + (A + 1) * y ^ A * (y - h) * L) := by
      apply mul_le_mul_of_nonneg_left _ hn₀
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul (norm_cpow_shift hz (hh.trans hy)) hs (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul (cpow_shift hA hz hh hy) hG (norm_nonneg _)
          (mul_nonneg (by positivity) (sub_nonneg.mpr hy))
    _ = L * y ^ A * y * y + L * (A + 1) * y ^ A * a * y := by
      rw [mul_add, show n * ((A + 1) * y ^ A * (y - h) * L) =
          L * (A + 1) * y ^ A * (n * (y - h)) by ring, hdiff]
      unfold y
      ring
    _ ≤ L * X ^ A * X * X + L * (A + 1) * X ^ A * X * X := by gcongr
    _ = L * (A + 2) * X ^ (A + 2) := by
      rw [Real.rpow_add hX, Real.rpow_two]
      ring
    _ ≤ _ := by
      rw [show X = h * (a + 1) from rfl, Real.mul_rpow hh₀.le (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith)) (by positivity)

private lemma pochCoeff_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (z : ℂ) :
    pochCoeff z m = (n : ℂ) ^ (z - 1) *
      ((↑((n : ℝ) / m) : ℂ) ^ (1 - z) * scaledCoeff z m) := by
  have hm₀ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : (n : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn₀)
  have hp' : (m : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hm₀)
  rw [Complex.ofReal_div, div_cpow_ofReal_nonneg n.cast_nonneg m.cast_nonneg,
    Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.cpow_sub _ _ hn₀,
    Complex.cpow_sub _ _ hn₀, Complex.cpow_sub _ _ hm₀, Complex.cpow_one, Complex.cpow_one,
    scaledCoeff]
  field_simp

private lemma kernel_estimate {A : ℝ} (hA : 0 < A) {h : ℕ} (hh : 1 ≤ h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ A → ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ, h ∣ n - a →
      ‖kernelCoeff z h n a - mainCoeff z h n‖ ≤
        D * (n : ℝ) ^ (z.re - 2) * ((a : ℝ) + 1) ^ (2 * A + 2) := by
  obtain ⟨L, hL, hest⟩ := scaledCoeff_estimate hA
  let D := L * (A + 2) * (h : ℝ) ^ (A + 2)
  let E := (h : ℝ) ^ A * h * L
  have hE : 0 ≤ E := by unfold E; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max D (1 + E), le_max_of_le_left hD, fun z hz n hn a hd => ?_⟩
  obtain ⟨hG, hs⟩ := hest z hz
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hn₀ : (0 : ℝ) < n := by linarith
  have hnz : ‖(n : ℂ) ^ (z - 1)‖ = (n : ℝ) ^ (z.re - 2) * n := by
    rw [norm_natCast_cpow_of_pos hn, sub_re, one_re, ← Real.rpow_add_one hn₀.ne']
    congr 1
    ring
  by_cases ha : a < n
  · let m := (n - a) / h
    have hnm : n = h * m + a := by rw [show h * m = n - a from Nat.mul_div_cancel' hd]; omega
    have hm : 1 ≤ m := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro he
      rw [he, mul_zero] at hnm
      omega
    have hb := shift_estimate hA hL hz hG (hs m hm) (by exact_mod_cast hm) hh₁
      (Nat.cast_nonneg a) (by exact_mod_cast hnm : (n : ℝ) = h * (m : ℝ) + a)
    rw [Complex.ofReal_natCast] at hb
    rw [kernelCoeff, ite_eq_left ha.le, pochCoeff_eq hm hn, mainCoeff, mul_assoc
      ((n : ℂ) ^ (z - 1)) ((h : ℂ) ^ (1 - z)), ← mul_sub, norm_mul, hnz, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    change _ * (D * _) ≤ _
    rw [← mul_assoc, mul_comm _ D]
    gcongr
    exact le_max_left _ _
  · have han : (n : ℝ) ≤ a := by exact_mod_cast le_of_not_gt ha
    have hw : (n : ℝ) ^ (A + 2) ≤ ((a : ℝ) + 1) ^ (2 * A + 2) := by
      refine (Real.rpow_le_rpow hn₀.le (show (n : ℝ) ≤ a + 1 by linarith) (by positivity :
        0 ≤ A + 2)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    have hone : 1 ≤ (n : ℝ) ^ (z.re - 2) * ((a : ℝ) + 1) ^ (2 * A + 2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
      rw [← Real.rpow_add hn₀]
      exact Real.one_le_rpow hn₁ (by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1])
    have hnw : (n : ℝ) ≤ ((a : ℝ) + 1) ^ (2 * A + 2) := by
      refine le_trans ?_ hw
      exact (Real.rpow_one (n : ℝ)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith))
    have hk : ‖kernelCoeff z h n a‖ ≤ 1 := by
      unfold kernelCoeff
      split_ifs with he
      · have heq : a = n := by omega
        simp [heq, pochCoeff]
      · simp
    have hmain : ‖mainCoeff z h n‖ ≤
        E * ((n : ℝ) ^ (z.re - 2) * ((a : ℝ) + 1) ^ (2 * A + 2)) := by
      have hpow := norm_cpow_shift hz hh₁
      rw [Complex.ofReal_natCast] at hpow
      rw [mainCoeff, norm_mul, norm_mul, hnz]
      unfold E
      rw [show (h : ℝ) ^ A * h * L * ((n : ℝ) ^ (z.re - 2) * ((a : ℝ) + 1) ^ (2 * A + 2)) =
          (n : ℝ) ^ (z.re - 2) * ((a : ℝ) + 1) ^ (2 * A + 2) * ((h : ℝ) ^ A * h) * L by ring]
      gcongr
    refine (norm_sub_le_of_le (hk.trans hone) hmain).trans ?_
    rw [← one_add_mul, ← mul_assoc]
    gcongr
    exact le_max_right _ _

private def normalizedB (q : ℝ) (h : ℕ) (b : ℕ → ℂ) (a : ℕ) : ℂ :=
  b a / (q ^ ((a : ℝ) / h) : ℝ)

private lemma pow_eq_iff_sub_dvd {h n a : ℕ} (hh : 1 ≤ h) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ h) (ha : a ≤ n) : ξ ^ n = ξ ^ a ↔ h ∣ n - a := by
  have h0 := hξ.ne_zero (by omega)
  rw [← hξ.pow_eq_one_iff_dvd, pow_sub₀ _ h0 ha, ← div_eq_mul_inv,
    div_eq_one_iff_eq (pow_ne_zero _ h0)]

private lemma convolution_sum {q : ℝ} (hq : 0 < q) {h : ℕ} (hh : 1 ≤ h)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) (b : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    HasSum (fun a : ℕ => if ξ ^ n = ξ ^ a then
      (q ^ ((n : ℝ) / h) : ℝ) * normalizedB q h b a * kernelCoeff z h n a else 0)
      (∑ a ∈ (Finset.range (n + 1)).filter (fun a => h ∣ n - a),
        b a * (q : ℂ) ^ ((n - a) / h) * (ascPochhammer ℂ ((n - a) / h)).eval z /
          (((n - a) / h).factorial : ℂ)) := by
  let s := (Finset.range (n + 1)).filter (fun a => h ∣ n - a)
  have hs (a : ℕ) : a ∈ s ↔ a ≤ n ∧ h ∣ n - a := by
    simp [s]
  have transfer {f : ℕ → ℂ} {x : ℂ} (hf : ∀ a ∉ s, f a = 0)
      (hx : ∑ a ∈ s, f a = x) : HasSum f x := hx ▸ hasSum_sum_of_ne_finset_zero hf
  refine transfer ?_ ?_
  · intro a ha
    by_cases hle : a ≤ n
    · have hne : ξ ^ n ≠ ξ ^ a := fun he => ha ((hs a).mpr
        ⟨hle, (pow_eq_iff_sub_dvd hh hξ hle).mp he⟩)
      simp [hne]
    · simp [kernelCoeff, hle]
  · apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨hle, hd⟩ := (hs a).mp ha
    have hh₀ : (h : ℝ) ≠ 0 := by positivity
    have hm : (((n - a) / h : ℕ) : ℝ) = (n : ℝ) / h - (a : ℝ) / h := by
      rw [← sub_div, eq_div_iff hh₀, ← Nat.cast_mul, Nat.div_mul_cancel hd, Nat.cast_sub hle]
    have hqpow : (q : ℂ) ^ ((n - a) / h) =
        ((q ^ ((n : ℝ) / h) : ℝ) : ℂ) / (q ^ ((a : ℝ) / h) : ℝ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, hm, Real.rpow_sub hq, Complex.ofReal_div]
    rw [ite_eq_left ((pow_eq_iff_sub_dvd hh hξ hle).mpr hd), kernelCoeff, ite_eq_left hle,
      normalizedB, pochCoeff, hqpow]
    ring

private lemma main_sum {q : ℝ} (hq : 0 < q) {h : ℕ} (hh : 1 ≤ h)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) (b : ℕ → ℂ) (z : ℂ) (n : ℕ)
    (hb : Summable (normalizedB q h b)) :
    HasSum (fun a : ℕ => if ξ ^ n = ξ ^ a then
      (q ^ ((n : ℝ) / h) : ℝ) * normalizedB q h b a * mainCoeff z h n else 0)
      (((q ^ ((n : ℝ) / h) : ℝ) : ℂ) * (n : ℂ) ^ (z - 1) /
          ((h : ℂ) ^ z * Complex.Gamma z) *
          ∑ j ∈ Finset.range h, ξ ^ (j * n) *
            ∑' a : ℕ, b a * (((q ^ ((1 : ℝ) / h) : ℝ) : ℂ) * ξ ^ j)⁻¹ ^ a) := by
  have hξ₀ := hξ.ne_zero (by omega)
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hξ.pow_eq_one (by omega)
  let f (j a : ℕ) := b a * (((q ^ ((1 : ℝ) / h) : ℝ) : ℂ) * ξ ^ j)⁻¹ ^ a
  have hf (j a : ℕ) : f j a = normalizedB q h b a * ((ξ ^ a)⁻¹) ^ j := by
    have hqpow : (q ^ ((1 : ℝ) / h)) ^ a = q ^ ((a : ℝ) / h) := by
      rw [← Real.rpow_mul_natCast hq.le, show (1 : ℝ) / h * a = (a : ℝ) / h by ring]
    unfold f normalizedB
    rw [inv_pow, mul_pow, ← Complex.ofReal_pow, hqpow, ← pow_mul, mul_comm j a,
      pow_mul, inv_pow, mul_inv, div_eq_mul_inv (b a), mul_assoc]
  have hs (j : ℕ) : Summable (f j) := by
    refine hb.norm.of_norm_bounded fun a => ?_
    simp [hf, hnorm]
  have ht := hasSum_sum (s := Finset.range h)
    (f := fun j a => ξ ^ (j * n) * f j a)
    (a := fun j => ξ ^ (j * n) * ∑' a, f j a)
    (fun j _ => (hs j).hasSum.mul_left _)
  refine (ht.mul_left _).congr_fun fun a => ?_
  have hsum : (∑ j ∈ Finset.range h, ξ ^ (j * n) * f j a) =
      normalizedB q h b a * ∑ j ∈ Finset.range h, (ξ ^ n / ξ ^ a) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf, mul_comm j n, pow_mul, div_eq_mul_inv, mul_pow]
    ring
  rw [hsum]
  split_ifs with he
  · have hh₀ : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [he, div_self (pow_ne_zero _ hξ₀), mainCoeff, Complex.cpow_sub _ _ hh₀,
      Complex.cpow_one]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  · have hr : ξ ^ n / ξ ^ a ≠ 1 := mt (div_eq_one_iff_eq (pow_ne_zero _ hξ₀)).mp he
    have hrh : (ξ ^ n / ξ ^ a) ^ h = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm n h, mul_comm a h, pow_mul, pow_mul,
        hξ.pow_eq_one, one_pow, one_pow, div_one]
    rw [geom_sum_eq hr, hrh, sub_self, zero_div, mul_zero, mul_zero]

end

/-- **Selberg–Delange theorem, $h$-th power version.** Let $q > 1$ and $A > 0$ be real numbers,
let $h \ge 1$ be an integer, let $\xi$ be a primitive $h$-th root of unity in $\mathbb{C}$, and
let $B_z(n)$ and $C_z(n)$ be complex numbers, for $z \in \mathbb{C}$ and integers $n \ge 0$,
such that for all $z$ and $n$
$$C_z(n) = \sum_{\substack{0 \le a \le n \\ h \mid n - a}} B_z(a)\, q^{(n-a)/h}
\frac{(z)_{(n-a)/h}}{((n-a)/h)!},$$
where $(z)_m = z(z+1)\cdots(z+m-1)$ is the rising factorial. Suppose there is a constant $M$
such that for every complex $z$ with $|z| \le A$ the series
$\sum_{n \ge 0} |B_z(n)| (n+1)^{2A+2} q^{-n/h}$ converges and its sum is at most $M$. Then there
is a constant $K$ such that for every complex $z$ with $|z| \le A$ and every integer $n \ge 1$,
$$\left| C_z(n) - \frac{q^{n/h} n^{z-1}}{h^z \Gamma(z)} \sum_{j=0}^{h-1} \xi^{jn}
\sum_{a \ge 0} B_z(a) \left(q^{1/h} \xi^j\right)^{-a} \right|
\le K q^{n/h} n^{\operatorname{Re} z - 2}.$$

In terms of the generating functions $B(u, z) = \sum_{n \ge 0} B_z(n) u^n$ and
$C(u, z) = \sum_{n \ge 0} C_z(n) u^n$, and with $Z_q(u) = (1 - qu)^{-1}$, the hypothesis on
$C_z(n)$ says $C(u, z) = B(u, z) Z_q(u^h)^z$, and the inner sums are
$B((q^{1/h} \xi^j)^{-1}, z)$. The paper's $q$ is the size of the field. As in the case $h = 1$,
the weight is $(n+1)^{2A+2}$ rather than $n^{2A+2}$, so that $B_z(0)$ is bounded uniformly.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 11 (`integers-2025-A9-thm-11`). -/
public theorem selbergDelange_functionField_pow
    (q : ℝ) (hq : 1 < q) (h : ℕ) (hh : 1 ≤ h) (ξ : ℂ) (hξ : IsPrimitiveRoot ξ h)
    (A : ℝ) (hA : 0 < A) (B Cz : ℂ → ℕ → ℂ)
    (hC : ∀ z n, Cz z n = ∑ a ∈ (Finset.range (n + 1)).filter (fun a => h ∣ n - a),
      B z a * (q : ℂ) ^ ((n - a) / h) * (ascPochhammer ℂ ((n - a) / h)).eval z /
        (((n - a) / h).factorial : ℂ))
    (hB : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ A →
      Summable (fun n : ℕ => ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) / q ^ ((n : ℝ) / h)) ∧
        ∑' n : ℕ, ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) / q ^ ((n : ℝ) / h) ≤ M) :
    ∃ K : ℝ, ∀ z : ℂ, ‖z‖ ≤ A → ∀ n : ℕ, 1 ≤ n →
      ‖Cz z n - ((q ^ ((n : ℝ) / h) : ℝ) : ℂ) * (n : ℂ) ^ (z - 1) /
          ((h : ℂ) ^ z * Complex.Gamma z) *
          ∑ j ∈ Finset.range h, ξ ^ (j * n) *
            ∑' a : ℕ, B z a * (((q ^ ((1 : ℝ) / h) : ℝ) : ℂ) * ξ ^ j)⁻¹ ^ a‖
        ≤ K * q ^ ((n : ℝ) / h) * (n : ℝ) ^ (z.re - 2) := by
  obtain ⟨D, hD, hest⟩ := kernel_estimate hA hh
  obtain ⟨M, hM⟩ := hB
  refine ⟨D * M, fun z hz n hn => ?_⟩
  have hq₀ : 0 < q := by linarith
  obtain ⟨hs, ht⟩ := hM z hz
  have hnorm (a : ℕ) : ‖normalizedB q h (B z) a‖ = ‖B z a‖ / q ^ ((a : ℝ) / h) := by
    rw [normalizedB, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hq₀ _)]
  have hb : Summable (normalizedB q h (B z)) := by
    apply hs.of_norm_bounded
    intro a
    rw [hnorm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow (by simp) (by positivity))
  rw [hC]
  have hsum := (convolution_sum hq₀ hh hξ (B z) z n).sub (main_sum hq₀ hh hξ (B z) z n hb)
  let c := D * q ^ ((n : ℝ) / h) * (n : ℝ) ^ (z.re - 2)
  have hc : 0 ≤ c := by unfold c; positivity
  refine le_trans (hsum.norm_le_of_bounded (hs.hasSum.mul_left c) ?_) ?_
  · intro a
    split_ifs with he
    · have hd : h ∣ n - a := by
        by_cases ha : a ≤ n
        · exact (pow_eq_iff_sub_dvd hh hξ ha).mp he
        · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ a)]
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hq₀ _), hnorm]
      apply le_trans (mul_le_mul_of_nonneg_left (hest z hz n hn a hd) (by positivity))
      unfold c
      exact le_of_eq (by ring)
    · rw [sub_zero, norm_zero]
      positivity
  · apply le_trans (mul_le_mul_of_nonneg_left ht hc)
    unfold c
    exact le_of_eq (by ring)

end MetaMathlibExt
