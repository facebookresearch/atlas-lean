/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathlibExt.NumberTheory.KusminLandau
import MathlibExt.NumberTheory.DiophantineApproximation.SecondDerivativeTest
import MathlibExt.NumberTheory.DirichletAbelSeries

/-!
# A subconvexity bound for the Dirichlet L-function modulo 4

For the non-principal Dirichlet character $\chi$ modulo $4$ and $\varepsilon > 0$ there is a
constant $C$ such that
$|L(\sigma + it, \chi)| \le C (1 + |t|)^{\max((1 - \sigma)/3,\, 0) + \varepsilon}$ for all real
$\sigma$ and $t$ with $1/2 \le \sigma \le 1 + \varepsilon$ and $|t| \ge 1$.
-/

namespace MetaMathlibExt

open Finset Complex
open scoped ComplexConjugate

namespace DirichletModFour

/-! ### Weyl differencing -/

/-- The sequence `z` restricted to `[a, b]` and extended by zero. -/
private noncomputable def ext0 (a b : ℤ) (z : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n ∈ Icc a b then z n else 0

/-- The correlation of `ext0 a b z` with its shift by `r`. -/
private noncomputable def corr (a b : ℤ) (z : ℤ → ℂ) (r : ℤ) : ℂ :=
  ∑ n ∈ Icc a b, ext0 a b z (n + r) * conj (ext0 a b z n)

private lemma ext0_of_not_mem {a b : ℤ} {z : ℤ → ℂ} {n : ℤ} (h : n ∉ Icc a b) :
    ext0 a b z n = 0 := by
  simp [ext0, h]

private lemma sum_shift (s t c : ℤ) (g : ℤ → ℂ) :
    ∑ m ∈ Icc s t, g (m + c) = ∑ n ∈ Icc (s + c) (t + c), g n := by
  rw [← map_add_right_Icc, sum_map]
  rfl

private lemma sum_vanish {a b : ℤ} {s : Finset ℤ} (g : ℤ → ℂ) (hs : Icc a b ⊆ s)
    (hg : ∀ n, n ∉ Icc a b → g n = 0) : ∑ n ∈ s, g n = ∑ n ∈ Icc a b, g n :=
  (sum_subset hs fun n _ hn ↦ hg n hn).symm

private lemma norm_corr_neg (a b : ℤ) (z : ℤ → ℂ) (r : ℤ) :
    ‖corr a b z (-r)‖ = ‖corr a b z r‖ := by
  have h1 : corr a b z (-r) = ∑ m ∈ Icc (a - r) (b - r), ext0 a b z m *
      conj (ext0 a b z (m + r)) := by
    unfold corr
    rw [show a - r = a + -r by ring, show b - r = b + -r by ring, ← sum_shift]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [show n + -r + r = n by ring]
  have h2 : ∑ m ∈ Icc (a - r) (b - r), ext0 a b z m * conj (ext0 a b z (m + r)) =
      ∑ m ∈ Icc a b, ext0 a b z m * conj (ext0 a b z (m + r)) := by
    rw [← sum_vanish (s := Icc (a - r) (b - r) ∪ Icc a b) _ subset_union_left,
      ← sum_vanish (s := Icc (a - r) (b - r) ∪ Icc a b) _ subset_union_right]
    · intro n hn
      rw [ext0_of_not_mem hn, zero_mul]
    · intro n hn
      have : n + r ∉ Icc a b := by
        simp only [mem_Icc, not_and_or, not_le] at hn ⊢
        omega
      rw [ext0_of_not_mem this, map_zero, mul_zero]
  rw [h1, h2, corr, ← norm_conj, map_sum]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, conj_conj, mul_comm]

private lemma corr_of_nonneg {a b : ℤ} (z : ℤ → ℂ) {r : ℤ} (hr : 0 ≤ r) :
    corr a b z r = ∑ n ∈ Icc a (b - r), z (n + r) * conj (z n) := by
  unfold corr
  rw [sum_vanish (s := Icc a b) (a := a) (b := b - r)
    (fun n ↦ ext0 a b z (n + r) * conj (ext0 a b z n)) (Icc_subset_Icc le_rfl (by omega))]
  · refine sum_congr rfl fun n hn ↦ ?_
    rcases (mem_Icc.mp hn) with ⟨h1, h2⟩
    have hn1 : n ∈ Icc a b := mem_Icc.mpr ⟨h1, by omega⟩
    have hn2 : n + r ∈ Icc a b := mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [ext0, hn1, hn2, ite_true]
  · intro n hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn | hn
    · rw [ext0_of_not_mem (by simp only [mem_Icc, not_and_or, not_le]; omega : n ∉ Icc a b),
        map_zero, mul_zero]
    · rw [ext0_of_not_mem (by simp only [mem_Icc, not_and_or, not_le]; omega : n + r ∉ Icc a b),
        zero_mul]

private lemma corr_zero (a b : ℤ) (z : ℤ → ℂ) :
    corr a b z 0 = ∑ n ∈ Icc a b, ((‖z n‖ ^ 2 : ℝ) : ℂ) := by
  unfold corr
  refine sum_congr rfl fun n hn ↦ ?_
  simp only [add_zero, ext0, hn, ite_true, mul_conj, normSq_eq_norm_sq, ofReal_pow]

/-- **Weyl differencing.** For integers `a ≤ b`, a sequence `z` and `1 ≤ H`,
`H ‖∑_{n=a}^{b} z n‖² ≤ (b - a + H) ∑_{|r| < H} ‖corr a b z r‖`. -/
private lemma weyl_diff {a b : ℤ} (hab : a ≤ b) (z : ℤ → ℂ) (H : ℕ) (hH : 1 ≤ H) :
    (H : ℝ) * ‖∑ n ∈ Icc a b, z n‖ ^ 2 ≤
      ((b - a + H : ℤ) : ℝ) * ∑ r ∈ Ioo (-(H : ℤ)) H, ‖corr a b z r‖ := by
  let W : ℤ → ℂ := fun m ↦ ∑ h ∈ range H, ext0 a b z (m + h)
  have h1 : (H : ℂ) * ∑ n ∈ Icc a b, z n = ∑ m ∈ Icc (a - H + 1) b, W m := by
    simp only [W]
    rw [sum_comm]
    have : ∀ h ∈ range H, ∑ m ∈ Icc (a - H + 1) b, ext0 a b z (m + h) =
        ∑ n ∈ Icc a b, z n := by
      intro h hh
      have hh' := mem_range.mp hh
      rw [sum_shift, sum_vanish (a := a) (b := b) _ ?_ (fun n hn ↦ ext0_of_not_mem hn)]
      · exact sum_congr rfl fun n hn ↦ by simp [ext0, hn]
      · intro n hn
        simp only [mem_Icc] at hn ⊢
        omega
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have hcard : (#(Icc (a - H + 1) b) : ℝ) = ((b - a + H : ℤ) : ℝ) := by
    rw [Int.card_Icc, show b + 1 - (a - H + 1) = b - a + H by ring]
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ b - a + H)
  have h2 : ‖∑ m ∈ Icc (a - H + 1) b, W m‖ ^ 2 ≤
      #(Icc (a - H + 1) b) * ∑ m ∈ Icc (a - H + 1) b, ‖W m‖ ^ 2 := by
    calc ‖∑ m ∈ Icc (a - H + 1) b, W m‖ ^ 2 ≤ (∑ m ∈ Icc (a - H + 1) b, ‖W m‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have hW : ∀ m, ‖W m‖ ^ 2 = (∑ h ∈ range H, ∑ h' ∈ range H,
      ext0 a b z (m + h) * conj (ext0 a b z (m + h'))).re := by
    intro m
    rw [← sum_mul_sum, ← map_sum, mul_conj, normSq_eq_norm_sq, ofReal_re]
  have hshift : ∀ h ∈ range H, ∀ h' ∈ range H, ∑ m ∈ Icc (a - H + 1) b,
      ext0 a b z (m + h) * conj (ext0 a b z (m + h')) = corr a b z (h - h') := by
    intro h hh h' hh'
    have hh2 := mem_range.mp hh'
    have e := sum_shift (a - H + 1) b (h' : ℤ)
      (fun n ↦ ext0 a b z (n + ((h : ℤ) - h')) * conj (ext0 a b z n))
    simp only [show ∀ m : ℤ, m + (h' : ℤ) + ((h : ℤ) - h') = m + h from
      fun m ↦ by ring] at e
    rw [e, sum_vanish (a := a) (b := b)]
    · rfl
    · intro n hn
      simp only [mem_Icc] at hn ⊢
      omega
    · intro n hn
      rw [ext0_of_not_mem hn, map_zero, mul_zero]
  have h3 : ∑ m ∈ Icc (a - H + 1) b, ‖W m‖ ^ 2 ≤
      H * ∑ r ∈ Ioo (-(H : ℤ)) H, ‖corr a b z r‖ := by
    calc ∑ m ∈ Icc (a - H + 1) b, ‖W m‖ ^ 2
        = (∑ h ∈ range H, ∑ h' ∈ range H, corr a b z (h - h')).re := by
          simp_rw [hW]
          rw [← re_sum]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun h hh ↦ ?_
          rw [sum_comm]
          exact sum_congr rfl fun h' hh' ↦ hshift h hh h' hh'
      _ ≤ ‖∑ h ∈ range H, ∑ h' ∈ range H, corr a b z (h - h')‖ := re_le_norm _
      _ ≤ ∑ h ∈ range H, ∑ h' ∈ range H, ‖corr a b z (h - h')‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun h _ ↦ norm_sum_le _ _)
      _ ≤ ∑ h ∈ range H, ∑ r ∈ Ioo (-(H : ℤ)) H, ‖corr a b z r‖ := by
          refine sum_le_sum fun h hh ↦ ?_
          have hh2 := mem_range.mp hh
          rw [← sum_image (s := range H) (g := fun h' : ℕ ↦ (h : ℤ) - h')
            (f := fun r ↦ ‖corr a b z r‖)]
          · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
            intro r hr
            simp only [mem_image, mem_range] at hr
            obtain ⟨h', hh', rfl⟩ := hr
            simp only [mem_Ioo]
            omega
          · intro x _ y _ hxy
            simp only [sub_right_inj, Nat.cast_inj] at hxy
            exact hxy
      _ = H * ∑ r ∈ Ioo (-(H : ℤ)) H, ‖corr a b z r‖ := by
          rw [sum_const, card_range, nsmul_eq_mul]
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have key : (H : ℝ) * ((H : ℝ) * ‖∑ n ∈ Icc a b, z n‖ ^ 2) ≤
      (H : ℝ) * (((b - a + H : ℤ) : ℝ) * ∑ r ∈ Ioo (-(H : ℤ)) H, ‖corr a b z r‖) := by
    have e1 : (H : ℝ) * ((H : ℝ) * ‖∑ n ∈ Icc a b, z n‖ ^ 2) =
        ‖∑ m ∈ Icc (a - H + 1) b, W m‖ ^ 2 := by
      rw [← h1, norm_mul, mul_pow, norm_natCast]
      ring
    rw [e1]
    calc _ ≤ _ := h2
      _ ≤ #(Icc (a - H + 1) b) * (H * ∑ r ∈ Ioo (-(H : ℤ)) H, ‖corr a b z r‖) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = _ := by rw [hcard]; ring
  exact le_of_mul_le_mul_left key hHpos

private lemma sum_Ioo_symm {H : ℕ} (hH : 1 ≤ H) (φ : ℤ → ℝ) (hφ : ∀ r, φ (-r) = φ r) :
    ∑ r ∈ Ioo (-(H : ℤ)) H, φ r = φ 0 + 2 * ∑ k ∈ range (H - 1), φ (k + 1) := by
  induction H, hH using Nat.le_induction with
  | base =>
    rw [show Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} by ext r; simp; omega]
    simp
  | succ H hH ih =>
    have e : Ioo (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ) =
        insert (-(H : ℤ)) (insert (H : ℤ) (Ioo (-(H : ℤ)) H)) := by
      ext r
      simp only [mem_Ioo, mem_insert]
      push_cast
      omega
    rw [e, sum_insert (by simp; omega), sum_insert (by simp), ih, hφ,
      show H + 1 - 1 = (H - 1) + 1 by omega, sum_range_succ,
      show ((H - 1 : ℕ) : ℤ) + 1 = H by omega]
    ring

private lemma sum_inv_sqrt_le (H : ℕ) : ∑ k ∈ range H, 1 / √((k : ℝ) + 1) ≤ 2 * √(H : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ]
    have hu : 0 < √((H : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hu2 : √((H : ℝ) + 1) ^ 2 = H + 1 := Real.sq_sqrt (by positivity)
    have hv2 : √(H : ℝ) ^ 2 = H := Real.sq_sqrt (by positivity)
    have hvu : √(H : ℝ) ≤ √((H : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hv : 0 ≤ √(H : ℝ) := Real.sqrt_nonneg _
    have key : 1 / √((H : ℝ) + 1) ≤ 2 * √((H : ℝ) + 1) - 2 * √(H : ℝ) := by
      rw [div_le_iff₀ hu]
      nlinarith [mul_le_mul_of_nonneg_right
        (by linarith : 2 * √(H : ℝ) ≤ √((H : ℝ) + 1) + √(H : ℝ)) (sub_nonneg.mpr hvu)]
    push_cast
    linarith

/-! ### The third-derivative test -/

/-- The additive character `x ↦ e^{2πix}`. -/
private noncomputable def ex (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  simp [ex, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma conj_ex (x : ℝ) : conj (ex x) = ex (-x) := by
  simp only [ex, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma ex_mul_conj (x y : ℝ) : ex x * conj (ex y) = ex (x - y) := by
  rw [conj_ex, ex, ex, ex, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma card_Icc_real {a b : ℤ} (hab : a ≤ b) :
    (#(Icc a b) : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
  rw [Int.card_Icc, show b + 1 - a = b - a + 1 by ring]
  exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ b - a + 1)

private lemma norm_sum_ex_le_card {a b : ℤ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ‖∑ n ∈ Icc a b, ex (f n)‖ ≤ ((b - a + 1 : ℤ) : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ex, sum_const, nsmul_eq_mul, mul_one]
  rw [card_Icc_real hab]

private lemma norm_corr_le {a b : ℤ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {μ α : ℝ} (hμ : 0 < μ) (hα : 1 ≤ α)
    (h3 : ∀ x ∈ Set.Icc (a : ℝ) b, μ ^ 6 ≤ deriv (deriv (deriv f)) x ∧
      deriv (deriv (deriv f)) x ≤ α * μ ^ 6) {r : ℕ} (hr : 1 ≤ r) :
    ‖corr a b (fun n ↦ ex (f n)) r‖ ≤
      (((b - a + 1 : ℤ) : ℝ) * α * (√r) ^ 2 * μ ^ 6 + 2) * (4 / (√r * μ ^ 3) + 3) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsr : (√r) ^ 2 = (r : ℝ) := Real.sq_sqrt hr0.le
  have hpos : 0 ≤ (((b - a + 1 : ℤ) : ℝ) * α * (√r) ^ 2 * μ ^ 6 + 2) *
      (4 / (√r * μ ^ 3) + 3) := by
    have : (0 : ℝ) ≤ ((b - a + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ b - a + 1)
    have : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr0
    positivity
  rw [corr_of_nonneg _ (by positivity)]
  simp_rw [ex_mul_conj]
  set g : ℝ → ℝ := fun x ↦ f (x + r) - f x with hg
  have hsum : ∀ n : ℤ, f ((n + r : ℤ) : ℝ) - f n = g n := by
    intro n
    simp [g]
  simp_rw [hsum]
  rcases lt_trichotomy a (b - r) with hlt | heq | hgt
  · have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf1 : ContDiff ℝ 2 (deriv f) := hf.deriv'
    have hd1 : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
    have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := hf1.deriv'
    have hd2 : Differentiable ℝ (deriv (deriv f)) := hf2.differentiable (by norm_num)
    have hdg : deriv g = fun x ↦ deriv f (x + r) - deriv f x := by
      funext x
      exact (((hd (x + r)).hasDerivAt.comp_add_const x (r : ℝ)).sub (hd x).hasDerivAt).deriv
    have hddg : deriv (deriv g) = fun x ↦ deriv (deriv f) (x + r) - deriv (deriv f) x := by
      rw [hdg]
      funext x
      exact (((hd1 (x + r)).hasDerivAt.comp_add_const x (r : ℝ)).sub (hd1 x).hasDerivAt).deriv
    have hg2 : ContDiff ℝ 2 g :=
      ((hf.comp (contDiff_id.add contDiff_const)).sub hf).of_le (by norm_num)
    have hsub : ∀ x ∈ Set.Icc (a : ℝ) ((b - r : ℤ) : ℝ),
        x ∈ Set.Icc (a : ℝ) b ∧ x + r ∈ Set.Icc (a : ℝ) b := by
      intro x hx
      have hb : ((b - r : ℤ) : ℝ) = (b : ℝ) - r := by push_cast; ring
      rw [hb] at hx
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hlow : ∀ x ∈ Set.Icc (a : ℝ) ((b - r : ℤ) : ℝ), r * μ ^ 6 ≤ deriv (deriv g) x := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hsub x hx
      have := (convex_Icc (a : ℝ) b).mul_sub_le_image_sub_of_le_deriv
        hd2.continuous.continuousOn hd2.differentiableOn
        (fun t ht ↦ (h3 t (interior_subset ht)).1) x hx1 (x + r) hx2 (by linarith)
      rw [hddg]
      simp only
      nlinarith
    have hupp : ∀ x ∈ Set.Icc (a : ℝ) ((b - r : ℤ) : ℝ),
        deriv (deriv g) x ≤ α * r * μ ^ 6 := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hsub x hx
      have := (convex_Icc (a : ℝ) b).image_sub_le_mul_sub_of_deriv_le
        hd2.continuous.continuousOn hd2.differentiableOn
        (fun t ht ↦ (h3 t (interior_subset ht)).2) x hx1 (x + r) hx2 (by linarith)
      rw [hddg]
      simp only
      nlinarith
    have hρ : 0 < (r : ℝ) * μ ^ 6 := by positivity
    have hmain := norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two hlt hg2 hρ (Or.inl hlow)
    have hdgC : ContDiff ℝ 1 (deriv g) := hg2.deriv'
    have hab' : (a : ℝ) ≤ ((b - r : ℤ) : ℝ) := by exact_mod_cast hlt.le
    have hΔ1 := (convex_Icc (a : ℝ) ((b - r : ℤ) : ℝ)).image_sub_le_mul_sub_of_deriv_le
      hdgC.continuous.continuousOn (hdgC.differentiable (by norm_num)).differentiableOn
      (fun t ht ↦ hupp t (interior_subset ht)) a (Set.left_mem_Icc.mpr hab')
      ((b - r : ℤ) : ℝ) (Set.right_mem_Icc.mpr hab') hab'
    have hΔ2 := (convex_Icc (a : ℝ) ((b - r : ℤ) : ℝ)).mul_sub_le_image_sub_of_le_deriv
      hdgC.continuous.continuousOn (hdgC.differentiable (by norm_num)).differentiableOn
      (fun t ht ↦ hlow t (interior_subset ht)) a (Set.left_mem_Icc.mpr hab')
      ((b - r : ℤ) : ℝ) (Set.right_mem_Icc.mpr hab') hab'
    have hlen : ((b - r : ℤ) : ℝ) - a ≤ ((b - a + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hlen0 : 0 ≤ ((b - r : ℤ) : ℝ) - a := by linarith
    have habs : |deriv g ((b - r : ℤ) : ℝ) - deriv g a| ≤
        ((b - a + 1 : ℤ) : ℝ) * α * (√r) ^ 2 * μ ^ 6 := by
      rw [abs_of_nonneg (by nlinarith), hsr]
      have : 0 ≤ α * r * μ ^ 6 := by positivity
      nlinarith
    have hsq : √((r : ℝ) * μ ^ 6) = √r * μ ^ 3 := by
      rw [Real.sqrt_mul hr0.le, show μ ^ 6 = (μ ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq] at hmain
    refine hmain.trans ?_
    have : 0 ≤ 4 / (√r * μ ^ 3) + 3 := by positivity
    gcongr
  · rw [← heq, Icc_self, sum_singleton, norm_ex]
    have : (6 : ℝ) ≤ (((b - a + 1 : ℤ) : ℝ) * α * (√r) ^ 2 * μ ^ 6 + 2) *
        (4 / (√r * μ ^ 3) + 3) := by
      have h0 : (0 : ℝ) ≤ ((b - a + 1 : ℤ) : ℝ) * α * (√r) ^ 2 * μ ^ 6 := by
        have : (0 : ℝ) ≤ ((b - a + 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (0 : ℤ) ≤ b - a + 1)
        positivity
      have h1 : (0 : ℝ) ≤ 4 / (√r * μ ^ 3) := by positivity
      nlinarith
    linarith
  · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]
    exact hpos


private lemma term_arith {L α μ ν q : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμν : μ * ν = 1) (hq : 0 < q) (hqμ : q * μ ≤ 1) :
    (L * α * q ^ 2 * μ ^ 6 + 2) * (4 / (q * μ ^ 3) + 3) ≤
      7 * L * α * μ ^ 2 + 6 + 8 * ν ^ 3 * (1 / q) := by
  have hν : ν = μ⁻¹ := eq_inv_of_mul_eq_one_right hμν
  set w := 1 / (q * μ ^ 3) with hw
  have hw0 : 0 < w := by positivity
  have hqw : q * μ ^ 3 * w = 1 := by rw [hw]; field_simp
  have h4 : 4 / (q * μ ^ 3) = 4 * w := by rw [hw]; ring
  have h8 : 8 * ν ^ 3 * (1 / q) = 8 * w := by rw [hw, hν]; field_simp
  rw [h4, h8]
  have e : (L * α * q ^ 2 * μ ^ 6 + 2) * (4 * w + 3) =
      4 * (L * α) * (q * μ ^ 3) + 3 * (L * α) * (q ^ 2 * μ ^ 6) + 8 * w + 6 := by
    linear_combination (4 * L * α * q * μ ^ 3) * hqw
  rw [e]
  have hLα : 0 ≤ L * α := mul_nonneg hL hα
  have hμ2 : 0 ≤ μ ^ 2 := by positivity
  have hq1 : q * μ ^ 3 ≤ μ ^ 2 := by
    have : q * μ ^ 3 = (q * μ) * μ ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_left hμ2 hqμ
  have hq2 : q ^ 2 * μ ^ 6 ≤ μ ^ 2 := by
    have hqμ2 : (q * μ) ^ 2 ≤ 1 := by
      have : 0 ≤ q * μ := by positivity
      nlinarith
    have hμ42 : μ ^ 4 ≤ μ ^ 2 := by
      have : μ ^ 4 = μ ^ 2 * μ ^ 2 := by ring
      rw [this]
      exact mul_le_of_le_one_left hμ2 (by nlinarith)
    calc q ^ 2 * μ ^ 6 = (q * μ) ^ 2 * μ ^ 4 := by ring
      _ ≤ 1 * μ ^ 4 := mul_le_mul_of_nonneg_right hqμ2 (by positivity)
      _ ≤ μ ^ 2 := by rw [one_mul]; exact hμ42
  have := mul_le_mul_of_nonneg_left hq1 hLα
  have := mul_le_mul_of_nonneg_left hq2 hLα
  nlinarith

private lemma final_arith {L α μ ν S2 H : ℝ} (hL1 : 1 ≤ L) (hα : 1 ≤ α) (hμ : 0 < μ)
    (hμν : μ * ν = 1) (hH : ν ^ 2 ≤ 2 * H) (hS2 : 0 ≤ S2)
    (hHS : H * S2 ≤ 2 * L * (15 * L * α + 44 * ν ^ 4)) :
    S2 ≤ (8 * α * L * μ + 14 * √L / μ) ^ 2 := by
  have hν : ν = μ⁻¹ := eq_inv_of_mul_eq_one_right hμν
  have hνpos : 0 < ν := by rw [hν]; positivity
  have hsL : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsL0 : 0 ≤ √L := Real.sqrt_nonneg _
  have hν2S : ν ^ 2 * S2 ≤ 4 * L * (15 * L * α + 44 * ν ^ 4) := by
    have := mul_le_mul_of_nonneg_right hH hS2
    nlinarith
  have e1 : 8 * α * L * μ + 14 * √L / μ = (8 * α * L + 14 * √L * ν ^ 2) * μ := by
    rw [hν]
    field_simp
  rw [e1, mul_pow]
  have hμ2 : μ ^ 2 * ν ^ 2 = 1 := by rw [← mul_pow, hμν, one_pow]
  have key : ν ^ 2 * S2 ≤ (8 * α * L + 14 * √L * ν ^ 2) ^ 2 := by
    have hαα : α ≤ α ^ 2 := by nlinarith
    have hcross : 0 ≤ α * L * √L * ν ^ 2 := by positivity
    have hA : L ^ 2 * α ≤ L ^ 2 * α ^ 2 := mul_le_mul_of_nonneg_left hαα (sq_nonneg L)
    have hB : 0 ≤ L * ν ^ 4 := by positivity
    have expand : (8 * α * L + 14 * √L * ν ^ 2) ^ 2 =
        64 * (L ^ 2 * α ^ 2) + 224 * (α * L * √L * ν ^ 2) + 196 * (L * ν ^ 4) := by
      have : (√L * ν ^ 2) ^ 2 = L * ν ^ 4 := by rw [mul_pow, hsL]; ring
      linear_combination 196 * this
    rw [expand]
    calc ν ^ 2 * S2 ≤ 4 * L * (15 * L * α + 44 * ν ^ 4) := hν2S
      _ = 60 * (L ^ 2 * α) + 176 * (L * ν ^ 4) := by ring
      _ ≤ _ := by
        have : 0 ≤ L ^ 2 * α ^ 2 := by positivity
        linarith
  have : S2 = μ ^ 2 * (ν ^ 2 * S2) := by rw [← mul_assoc, hμ2, one_mul]
  rw [this, mul_comm (μ ^ 2)]
  exact mul_le_mul_of_nonneg_right key (by positivity)

/-- **Third-derivative test.** If `f` is `C³`, `0 < μ ≤ 1`, `1 ≤ α` and
`μ⁶ ≤ f''' ≤ α μ⁶` on `[a, b]`, then `‖∑_{n=a}^{b} e(f n)‖ ≤ 8 α L μ + 14 √L / μ`, where
`L = b - a + 1`. -/
private lemma third_deriv_test {a b : ℤ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {μ α : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hα : 1 ≤ α)
    (h3 : ∀ x ∈ Set.Icc (a : ℝ) b, μ ^ 6 ≤ deriv (deriv (deriv f)) x ∧
      deriv (deriv (deriv f)) x ≤ α * μ ^ 6) :
    ‖∑ n ∈ Icc a b, ex (f n)‖ ≤
      8 * α * ((b - a + 1 : ℤ) : ℝ) * μ + 14 * √((b - a + 1 : ℤ) : ℝ) / μ := by
  set L : ℝ := ((b - a + 1 : ℤ) : ℝ) with hL
  have hL1 : 1 ≤ L := by rw [hL]; exact_mod_cast (by omega : (1 : ℤ) ≤ b - a + 1)
  set ν : ℝ := μ⁻¹ with hν
  have hνpos : 0 < ν := inv_pos.mpr hμ
  have hν1 : 1 ≤ ν := one_le_inv₀ hμ |>.mpr hμ1
  have hμν : μ * ν = 1 := mul_inv_cancel₀ hμ.ne'
  set H : ℕ := ⌊ν ^ 2⌋₊ with hH
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_cast; nlinarith)
  have hHle : (H : ℝ) ≤ ν ^ 2 := Nat.floor_le (by positivity)
  have hH1' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHge : ν ^ 2 ≤ 2 * H := by
    have := Nat.lt_floor_add_one (ν ^ 2)
    linarith
  have hS := norm_sum_ex_le_card hab f
  have hsqL : 0 ≤ √L := Real.sqrt_nonneg _
  have hRHS : 0 ≤ 8 * α * L * μ + 14 * √L / μ := by positivity
  by_cases hcase : (H : ℝ) ≤ L
  · have hW := weyl_diff hab (fun n ↦ ex (f n)) H hH1
    rw [sum_Ioo_symm hH1 _ (fun r ↦ norm_corr_neg _ _ _ _), corr_zero] at hW
    have hc0 : ‖∑ n ∈ Icc a b, ((‖ex (f n)‖ ^ 2 : ℝ) : ℂ)‖ = L := by
      simp only [norm_ex, one_pow, ofReal_one, sum_const, nsmul_eq_mul, mul_one, norm_natCast]
      rw [card_Icc_real hab]
    rw [hc0] at hW
    -- bound each correlation
    have hterm : ∀ k ∈ range (H - 1), ‖corr a b (fun n ↦ ex (f n)) ((k : ℤ) + 1)‖ ≤
        7 * L * α * μ ^ 2 + 6 + 8 * ν ^ 3 * (1 / √((k : ℝ) + 1)) := by
      intro k hk
      have hk' := mem_range.mp hk
      have h := norm_corr_le hab hf hμ hα h3 (r := k + 1) (by omega)
      rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
      refine h.trans ?_
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
      refine term_arith (le_trans zero_le_one hL1) (by linarith) hμ hμ1 hμν ?_ ?_
      · exact Real.sqrt_pos.mpr (by positivity)
      · have hqν : √((k : ℝ) + 1) ≤ ν := by
          calc √((k : ℝ) + 1) ≤ √(H : ℝ) := Real.sqrt_le_sqrt (by
                have : ((k + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (by omega : k + 1 ≤ H)
                push_cast at this
                exact this)
            _ ≤ √(ν ^ 2) := Real.sqrt_le_sqrt hHle
            _ = ν := Real.sqrt_sq hνpos.le
        calc √((k : ℝ) + 1) * μ ≤ ν * μ := mul_le_mul_of_nonneg_right hqν hμ.le
          _ = 1 := by rw [mul_comm, hμν]
    have hsumk := sum_le_sum hterm
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsumk
    have hinv := sum_inv_sqrt_le (H - 1)
    have hsqrtH : √((H - 1 : ℕ) : ℝ) ≤ ν := by
      calc √((H - 1 : ℕ) : ℝ) ≤ √(ν ^ 2) := Real.sqrt_le_sqrt (by
            have : ((H - 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H 1
            linarith)
        _ = ν := Real.sqrt_sq hνpos.le
    have hHm1 : ((H - 1 : ℕ) : ℝ) ≤ ν ^ 2 := by
      have : ((H - 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H 1
      linarith
    have hν2 : ν ^ 2 ≤ ν ^ 4 := by nlinarith
    have hμ2ν : μ ^ 2 * ν ^ 2 = 1 := by rw [← mul_pow, hμν, one_pow]
    have hsum2 : ∑ k ∈ range (H - 1), ‖corr a b (fun n ↦ ex (f n)) ((k : ℤ) + 1)‖ ≤
        7 * L * α + 22 * ν ^ 4 := by
      have h7 : ((H - 1 : ℕ) : ℝ) * (7 * L * α * μ ^ 2 + 6) ≤ 7 * L * α + 6 * ν ^ 4 := by
        have hLα : 0 ≤ 7 * L * α * μ ^ 2 + 6 := by positivity
        calc ((H - 1 : ℕ) : ℝ) * (7 * L * α * μ ^ 2 + 6) ≤ ν ^ 2 * (7 * L * α * μ ^ 2 + 6) :=
              mul_le_mul_of_nonneg_right hHm1 hLα
          _ = 7 * L * α * (μ ^ 2 * ν ^ 2) + 6 * ν ^ 2 := by ring
          _ ≤ 7 * L * α + 6 * ν ^ 4 := by rw [hμ2ν]; linarith
      have h16 : 8 * ν ^ 3 * ∑ k ∈ range (H - 1), 1 / √((k : ℝ) + 1) ≤ 16 * ν ^ 4 := by
        have h8 : 0 ≤ 8 * ν ^ 3 := by positivity
        calc 8 * ν ^ 3 * ∑ k ∈ range (H - 1), 1 / √((k : ℝ) + 1) ≤ 8 * ν ^ 3 * (2 * ν) :=
              mul_le_mul_of_nonneg_left (hinv.trans (by linarith)) h8
          _ = 16 * ν ^ 4 := by ring
      linarith
    have hcoef : ((b - a + H : ℤ) : ℝ) ≤ 2 * L := by
      rw [hL]
      push_cast
      push_cast at hcase hL
      linarith
    have hcoef0 : 0 ≤ ((b - a + H : ℤ) : ℝ) := by
      push_cast
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    set S2 := ‖∑ n ∈ Icc a b, ex (f n)‖ ^ 2 with hS2
    have hbr : L + 2 * ∑ k ∈ range (H - 1), ‖corr a b (fun n ↦ ex (f n)) ((k : ℤ) + 1)‖ ≤
        15 * L * α + 44 * ν ^ 4 := by nlinarith
    have hbr0 : 0 ≤ L + 2 * ∑ k ∈ range (H - 1), ‖corr a b (fun n ↦ ex (f n)) ((k : ℤ) + 1)‖ := by
      have := sum_nonneg fun k (_ : k ∈ range (H - 1)) ↦
        norm_nonneg (corr a b (fun n ↦ ex (f n)) ((k : ℤ) + 1))
      linarith
    have hHS : (H : ℝ) * S2 ≤ 2 * L * (15 * L * α + 44 * ν ^ 4) := by
      refine hW.trans ?_
      calc ((b - a + H : ℤ) : ℝ) * (L + 2 * ∑ k ∈ range (H - 1),
            ‖corr a b (fun n ↦ ex (f n)) ((k : ℤ) + 1)‖)
          ≤ (2 * L) * (15 * L * α + 44 * ν ^ 4) := mul_le_mul hcoef hbr hbr0 (by positivity)
        _ = _ := by ring
    have hfinal := final_arith hL1 hα hμ hμν hHge (by positivity) hHS
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hRHS (by norm_num)).mp hfinal
  · have hcase := not_le.mp hcase
    have hLH : L ≤ ν ^ 2 := by linarith
    have hsLν : √L ≤ ν := by
      calc √L ≤ √(ν ^ 2) := Real.sqrt_le_sqrt hLH
        _ = ν := Real.sqrt_sq hνpos.le
    calc ‖∑ n ∈ Icc a b, ex (f n)‖ ≤ L := hS
      _ = √L * √L := (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ √L * ν := mul_le_mul_of_nonneg_left hsLν hsqL
      _ = √L / μ := by rw [hν, div_eq_mul_inv]
      _ ≤ 8 * α * L * μ + 14 * √L / μ := by
          have : 0 ≤ 8 * α * L * μ := by positivity
          have : √L / μ ≤ 14 * √L / μ := by
            rw [mul_div_assoc]
            have : 0 ≤ √L / μ := by positivity
            linarith
          linarith


/-! ### Kusmin–Landau with antitone increments -/

private lemma ex_add_int (x : ℝ) (k : ℤ) : ex (x + k) = ex x := by
  rw [ex, ex, show (2 * (Real.pi : ℂ) * I * ((x + k : ℝ) : ℂ)) =
    2 * Real.pi * I * (x : ℂ) + k * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma kusmin_landau' {N : ℕ} {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hmono : MonotoneOn (fun j ↦ a (j + 1) - a j) (Set.Iio N) ∨
      AntitoneOn (fun j ↦ a (j + 1) - a j) (Set.Iio N))
    (hgap : ∀ j < N, a (j + 1) - a j ∈ Set.Icc δ (1 - δ)) :
    ‖∑ j ∈ range (N + 1), ex (a j)‖ ≤ Real.cot (Real.pi * δ / 2) := by
  rcases hmono with h | h
  · exact Real.kusmin_landau hδ hhalf h hgap
  · have hb := Real.kusmin_landau (N := N) (a := fun j ↦ -a j + j) hδ hhalf ?_ ?_
    · rw [← norm_conj, map_sum]
      have e : ∀ j ∈ range (N + 1), conj (ex (a j)) = ex (-a j + j) := by
        intro j _
        rw [conj_ex]
        have := ex_add_int (-a j) j
        simp only [Int.cast_natCast] at this
        rw [this]
      rw [sum_congr rfl e]
      exact hb
    · intro j hj k hk hjk
      have := h hj hk hjk
      simp only [Nat.cast_add, Nat.cast_one] at this ⊢
      linarith
    · intro j hj
      have := hgap j hj
      simp only [Set.mem_Icc, Nat.cast_add, Nat.cast_one] at this ⊢
      constructor <;> linarith

/-! ### The phases -/

/-- A smooth function, at least `1/4`, equal to the identity on `[1/2, ∞)`. -/
private noncomputable def cut (x : ℝ) : ℝ :=
  1 / 4 + Real.smoothTransition (4 * x - 1) * (x - 1 / 4)

private lemma cut_contDiff : ContDiff ℝ 3 cut :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

private lemma cut_pos (x : ℝ) : 0 < cut x := by
  unfold cut
  rcases le_total x (1 / 4) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have := Real.smoothTransition.nonneg (4 * x - 1)
    have : 0 ≤ x - 1 / 4 := by linarith
    positivity

private lemma cut_eq {x : ℝ} (hx : 1 / 2 ≤ x) : cut x = x := by
  unfold cut
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The phase `x ↦ c x - (t / 2π) log x`, made smooth near `0`. -/
private noncomputable def phase (c t x : ℝ) : ℝ := c * x - t / (2 * Real.pi) * Real.log (cut x)

private lemma phase_contDiff (c t : ℝ) : ContDiff ℝ 3 (phase c t) :=
  (contDiff_const.mul contDiff_id).sub
    (contDiff_const.mul (cut_contDiff.log fun x ↦ (cut_pos x).ne'))

private lemma phase_eventually (c t : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    phase c t =ᶠ[nhds x] fun y ↦ c * y - t / (2 * Real.pi) * Real.log y := by
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [phase, cut_eq hy.le]

private lemma phase_of_one_le (c t : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    phase c t x = c * x - t / (2 * Real.pi) * Real.log x := by
  rw [phase, cut_eq (by linarith)]

private lemma deriv_phase (c t : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    deriv (phase c t) x = c - t / (2 * Real.pi) * x⁻¹ := by
  rw [(phase_eventually c t hx).deriv_eq]
  have hx0 : x ≠ 0 := by positivity
  exact (((hasDerivAt_id x).const_mul c).sub ((Real.hasDerivAt_log hx0).const_mul _)).deriv.trans
    (by simp)

private lemma deriv2_phase (c t : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    deriv (deriv (phase c t)) x = t / (2 * Real.pi) * (x ^ 2)⁻¹ := by
  have he : deriv (phase c t) =ᶠ[nhds x] fun y ↦ c - t / (2 * Real.pi) * y⁻¹ := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_phase c t hy
  rw [he.deriv_eq]
  have hx0 : x ≠ 0 := by positivity
  exact ((hasDerivAt_const x c).sub ((hasDerivAt_inv hx0).const_mul _)).deriv.trans
    (by ring)

private lemma deriv3_phase (c t : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    deriv (deriv (deriv (phase c t))) x = -(t / Real.pi) * (x ^ 3)⁻¹ := by
  have he : deriv (deriv (phase c t)) =ᶠ[nhds x] fun y ↦ t / (2 * Real.pi) * (y ^ 2)⁻¹ := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv2_phase c t hy
  rw [he.deriv_eq]
  have hx0 : x ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 2 x).inv hx0).const_mul (t / (2 * Real.pi))
  refine h.deriv.trans ?_
  have : x ≠ 0 := fun h0 ↦ hx0 (by rw [h0]; ring)
  norm_num
  field_simp


/-! ### Exponential sums with the phases -/

private lemma log_incr_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Real.log (x + 1) - Real.log x := by
  have := Real.log_le_log hx (by linarith : x ≤ x + 1)
  linarith

private lemma log_incr_le {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by linarith) hx.ne']
  have := Real.log_le_sub_one_of_pos (by positivity : 0 < (x + 1) / x)
  rw [show (x + 1) / x - 1 = 1 / x by rw [add_div, div_self hx.ne']; ring] at this
  exact this

private lemma log_incr_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y + 1) - Real.log y ≤ Real.log (x + 1) - Real.log x := by
  have hy : 0 < y := by linarith
  rw [← Real.log_div (by linarith) hy.ne', ← Real.log_div (by linarith) hx.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hy hx]
  nlinarith

private lemma incr_small {t x : ℝ} (hx : 1 ≤ x) (htx : 2 * |t| ≤ x) :
    |t / (2 * Real.pi) * (Real.log (x + 1) - Real.log x)| ≤ 1 / 8 := by
  have hx0 : 0 < x := by linarith
  have h0 := log_incr_nonneg hx0
  have h1 := log_incr_le hx0
  have hpi := Real.pi_gt_three
  rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_nonneg h0]
  have h2 : |t| * (Real.log (x + 1) - Real.log x) ≤ 1 / 2 := by
    calc |t| * (Real.log (x + 1) - Real.log x) ≤ |t| * (1 / x) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hx0]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Kusmin–Landau for the phases with `c = ±1/4` beyond `2|t|`. -/
private lemma kl_phase {c t : ℝ} (hc : c = 1 / 4 ∨ c = -1 / 4) {a b : ℤ} (hab : a ≤ b)
    (ha1 : 1 ≤ a) (ha : 2 * |t| ≤ a) :
    ‖∑ n ∈ Icc a b, ex (phase c t n)‖ ≤ Real.cot (Real.pi * (1 / 8) / 2) := by
  have hN : (b + 1 - a).toNat = (b - a).toNat + 1 := by omega
  rw [Int.Icc_eq_finset_map, sum_map, hN]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  set N := (b - a).toNat
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hpt : ∀ j : ℕ, (1 : ℝ) ≤ ((a + j : ℤ) : ℝ) := by
    intro j
    push_cast
    linarith [j.cast_nonneg (α := ℝ)]
  have hinc : ∀ j : ℕ, phase c t (((a + (j + 1 : ℕ) : ℤ) : ℝ)) - phase c t (((a + j : ℤ) : ℝ)) =
      c - t / (2 * Real.pi) * (Real.log ((a : ℝ) + j + 1) - Real.log ((a : ℝ) + j)) := by
    intro j
    rw [phase_of_one_le _ _ (hpt _), phase_of_one_le _ _ (hpt _),
      show (((a + (j + 1 : ℕ) : ℤ) : ℝ)) = (a : ℝ) + j + 1 by push_cast; ring,
      show (((a + j : ℤ) : ℝ)) = (a : ℝ) + j by push_cast; ring]
    ring
  have hsmall : ∀ j : ℕ, |t / (2 * Real.pi) * (Real.log ((a : ℝ) + j + 1) -
      Real.log ((a : ℝ) + j))| ≤ 1 / 8 := by
    intro j
    exact incr_small (by linarith [j.cast_nonneg (α := ℝ)])
      (by linarith [j.cast_nonneg (α := ℝ)])
  have hmono : ∀ j k : ℕ, j ≤ k → Real.log ((a : ℝ) + k + 1) - Real.log ((a : ℝ) + k) ≤
      Real.log ((a : ℝ) + j + 1) - Real.log ((a : ℝ) + j) := by
    intro j k hjk
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact log_incr_anti (by linarith [j.cast_nonneg (α := ℝ)]) (by linarith)
  have hmono' : ∀ κ : ℝ, MonotoneOn (fun j : ℕ ↦ c - t / (2 * Real.pi) *
      (Real.log ((a : ℝ) + j + 1) - Real.log ((a : ℝ) + j)) + κ) (Set.Iio N) ∨
      AntitoneOn (fun j : ℕ ↦ c - t / (2 * Real.pi) *
      (Real.log ((a : ℝ) + j + 1) - Real.log ((a : ℝ) + j)) + κ) (Set.Iio N) := by
    intro κ
    rcases le_total 0 (t / (2 * Real.pi)) with ht | ht
    · left
      intro j _ k _ hjk
      have := mul_le_mul_of_nonneg_left (hmono j k hjk) ht
      simp only
      linarith
    · right
      intro j _ k _ hjk
      have := mul_le_mul_of_nonneg_left (hmono j k hjk) (neg_nonneg.mpr ht)
      simp only
      linarith
  rcases hc with rfl | rfl
  · refine kusmin_landau' (N := N) (a := fun j ↦ phase (1 / 4) t ((a + j : ℤ) : ℝ))
      (by norm_num) (by norm_num) ?_ ?_
    · rcases hmono' 0 with h | h
      · exact Or.inl (h.congr fun j _ ↦ by simp only [hinc j, add_zero])
      · exact Or.inr (h.congr fun j _ ↦ by simp only [hinc j, add_zero])
    · intro j _
      have h1 := hinc j
      have := abs_le.mp (hsmall j)
      simp only [Set.mem_Icc]
      push_cast at h1 ⊢
      constructor <;> linarith
  · have e : ∀ j ∈ range (N + 1), ex (phase (-1 / 4) t ((a + j : ℤ) : ℝ)) =
        ex (phase (-1 / 4) t ((a + j : ℤ) : ℝ) + j) := by
      intro j _
      have := ex_add_int (phase (-1 / 4) t ((a + j : ℤ) : ℝ)) j
      simp only [Int.cast_natCast] at this
      rw [this]
    rw [sum_congr rfl e]
    refine kusmin_landau' (N := N) (a := fun j ↦ phase (-1 / 4) t ((a + j : ℤ) : ℝ) + j)
      (by norm_num) (by norm_num) ?_ ?_
    · rcases hmono' 1 with h | h
      · refine Or.inl (h.congr fun j _ ↦ ?_)
        have h1 := hinc j
        simp only
        push_cast at h1 ⊢
        linarith
      · refine Or.inr (h.congr fun j _ ↦ ?_)
        have h1 := hinc j
        simp only
        push_cast at h1 ⊢
        linarith
    · intro j _
      have h1 := hinc j
      have := abs_le.mp (hsmall j)
      simp only [Set.mem_Icc]
      push_cast at h1 ⊢
      constructor <;> linarith

private lemma norm_sum_ex_neg (s : Finset ℤ) (f : ℝ → ℝ) :
    ‖∑ n ∈ s, ex (-f n)‖ = ‖∑ n ∈ s, ex (f n)‖ := by
  rw [← norm_conj, map_sum]
  simp_rw [conj_ex, neg_neg]

/-- The third-derivative test when the third derivative has either constant sign. -/
private lemma third_deriv_test' {a b : ℤ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {μ α : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hα : 1 ≤ α)
    (h3 : (∀ x ∈ Set.Icc (a : ℝ) b, μ ^ 6 ≤ deriv (deriv (deriv f)) x ∧
      deriv (deriv (deriv f)) x ≤ α * μ ^ 6) ∨
      (∀ x ∈ Set.Icc (a : ℝ) b, μ ^ 6 ≤ -deriv (deriv (deriv f)) x ∧
      -deriv (deriv (deriv f)) x ≤ α * μ ^ 6)) :
    ‖∑ n ∈ Icc a b, ex (f n)‖ ≤
      8 * α * ((b - a + 1 : ℤ) : ℝ) * μ + 14 * √((b - a + 1 : ℤ) : ℝ) / μ := by
  rcases h3 with h | h
  · exact third_deriv_test hab hf hμ hμ1 hα h
  · have he : deriv (deriv (deriv (fun x ↦ -f x))) = fun x ↦ -deriv (deriv (deriv f)) x := by
      have e1 : deriv (fun x ↦ -f x) = fun x ↦ -deriv f x := funext fun _ ↦ deriv.neg
      have e2 : deriv (fun x ↦ -deriv f x) = fun x ↦ -deriv (deriv f) x :=
        funext fun _ ↦ deriv.neg
      have e3 : deriv (fun x ↦ -deriv (deriv f) x) = fun x ↦ -deriv (deriv (deriv f)) x :=
        funext fun _ ↦ deriv.neg
      rw [e1, e2, e3]
    have := third_deriv_test hab hf.neg hμ hμ1 hα (f := fun x ↦ -f x) (by rw [he]; exact h)
    rwa [norm_sum_ex_neg] at this

/-- The third-derivative test for the phases on a block `[N, 2N]`, with `|t| = A⁶`. -/
private lemma third_phase {c t A N : ℝ} (hA : 0 < A) (hT : |t| = A ^ 6) (hN : 1 ≤ N)
    (hAN : A ^ 2 ≤ 9 * N) {a b : ℤ} (hab : a ≤ b) (ha : N ≤ a) (hb : (b : ℝ) ≤ 2 * N) :
    ‖∑ n ∈ Icc a b, ex (phase c t n)‖ ≤
      8 * 243 * ((b - a + 1 : ℤ) : ℝ) * (A / (3 * √N)) +
        14 * √((b - a + 1 : ℤ) : ℝ) / (A / (3 * √N)) := by
  have hsN : 0 < √N := Real.sqrt_pos.mpr (by linarith)
  have hsN2 : √N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hμ : 0 < A / (3 * √N) := by positivity
  have hμ1 : A / (3 * √N) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hμ6 : (A / (3 * √N)) ^ 6 = A ^ 6 / (729 * N ^ 3) := by
    rw [div_pow, mul_pow, show √N ^ 6 = (√N ^ 2) ^ 3 by ring, hsN2]
    norm_num
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hbound : ∀ x ∈ Set.Icc (a : ℝ) b, (A / (3 * √N)) ^ 6 ≤ |t| / Real.pi * (x ^ 3)⁻¹ ∧
      |t| / Real.pi * (x ^ 3)⁻¹ ≤ 243 * (A / (3 * √N)) ^ 6 := by
    intro x hx
    have hx1 : N ≤ x := ha.trans hx.1
    have hx2 : x ≤ 2 * N := hx.2.trans hb
    have hx0 : 0 < x := by linarith
    have hN3 : N ^ 3 ≤ x ^ 3 := by gcongr
    have hx3 : x ^ 3 ≤ 8 * N ^ 3 := by
      calc x ^ 3 ≤ (2 * N) ^ 3 := by gcongr
        _ = 8 * N ^ 3 := by ring
    rw [hμ6, hT]
    have hA6 : 0 < A ^ 6 := by positivity
    constructor
    · rw [div_le_iff₀ (by positivity)]
      rw [show A ^ 6 / Real.pi * (x ^ 3)⁻¹ * (729 * N ^ 3) =
        A ^ 6 * (729 * N ^ 3 / (Real.pi * x ^ 3)) by field_simp]
      have : 1 ≤ 729 * N ^ 3 / (Real.pi * x ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    · rw [show A ^ 6 / Real.pi * (x ^ 3)⁻¹ = A ^ 6 / (Real.pi * x ^ 3) by field_simp,
        show 243 * (A ^ 6 / (729 * N ^ 3)) = A ^ 6 / (3 * N ^ 3) by
        rw [mul_div_assoc', show (729 : ℝ) * N ^ 3 = 243 * (3 * N ^ 3) by ring,
          mul_div_mul_left _ _ (by norm_num : (243 : ℝ) ≠ 0)]]
      apply div_le_div_of_nonneg_left hA6.le (by positivity)
      nlinarith
  refine third_deriv_test' hab (phase_contDiff c t) hμ hμ1 (by norm_num) ?_
  have hN1 : ∀ x ∈ Set.Icc (a : ℝ) b, 1 / 2 < x := fun x hx ↦ by linarith [ha.trans hx.1]
  rcases le_or_gt t 0 with ht | ht
  · left
    intro x hx
    rw [deriv3_phase c t (hN1 x hx)]
    have := hbound x hx
    rw [abs_of_nonpos ht] at this
    rw [show -(t / Real.pi) * (x ^ 3)⁻¹ = -t / Real.pi * (x ^ 3)⁻¹ by ring]
    exact this
  · right
    intro x hx
    rw [deriv3_phase c t (hN1 x hx)]
    have := hbound x hx
    rw [abs_of_pos ht] at this
    rw [show -(-(t / Real.pi) * (x ^ 3)⁻¹) = t / Real.pi * (x ^ 3)⁻¹ by ring]
    exact this

/-- The second-derivative test for the phases on a block `[N, 2N]`, with `|t| = A⁶`. -/
private lemma second_phase {c t A N : ℝ} (hA : 0 < A) (hT : |t| = A ^ 6) (hN : 1 ≤ N)
    {a b : ℤ} (hab : a ≤ b) (ha : N ≤ a) (hb : (b : ℝ) ≤ 2 * N) :
    ‖∑ n ∈ Icc a b, ex (phase c t n)‖ ≤ (A ^ 6 / (6 * N) + 2) * (24 * N / A ^ 3 + 3) := by
  have hpos : 0 ≤ A ^ 6 / (6 * N) := by positivity
  have hpos' : 0 ≤ 24 * N / A ^ 3 := by positivity
  rcases hab.lt_or_eq with hlt | heq
  · have hpi := Real.pi_gt_three
    have hpi4 := Real.pi_lt_four
    have hN1 : ∀ x ∈ Set.Icc (a : ℝ) b, 1 / 2 < x := fun x hx ↦ by linarith [ha.trans hx.1]
    have hρ : 0 < A ^ 6 / (36 * N ^ 2) := by positivity
    have hsec : ∀ x ∈ Set.Icc (a : ℝ) b,
        A ^ 6 / (36 * N ^ 2) ≤ |t| / (2 * Real.pi) * (x ^ 2)⁻¹ := by
      intro x hx
      have hx1 : N ≤ x := ha.trans hx.1
      have hx2 : x ≤ 2 * N := hx.2.trans hb
      have hx0 : 0 < x := by linarith
      rw [hT, show A ^ 6 / (2 * Real.pi) * (x ^ 2)⁻¹ = A ^ 6 / (2 * Real.pi * x ^ 2) by
        field_simp]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have hmain := norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two hlt
      ((phase_contDiff c t).of_le (by norm_num)) hρ (by
        rcases le_or_gt 0 t with ht | ht
        · left
          intro x hx
          rw [deriv2_phase c t (hN1 x hx)]
          have := hsec x hx
          rwa [abs_of_nonneg ht] at this
        · right
          intro x hx
          rw [deriv2_phase c t (hN1 x hx)]
          have := hsec x hx
          rw [abs_of_neg ht] at this
          have e : -t / (2 * Real.pi) * (x ^ 2)⁻¹ = -(t / (2 * Real.pi) * (x ^ 2)⁻¹) := by ring
          linarith)
    have hsq : √(A ^ 6 / (36 * N ^ 2)) = A ^ 3 / (6 * N) := by
      rw [show A ^ 6 / (36 * N ^ 2) = (A ^ 3 / (6 * N)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq, show 4 / (A ^ 3 / (6 * N)) = 24 * N / A ^ 3 by rw [div_div_eq_mul_div]; ring] at hmain
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have ha0 : (1 / 2 : ℝ) < a := by linarith
    have hb0 : (1 / 2 : ℝ) < b := by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    rw [deriv_phase c t hb0, deriv_phase c t ha0]
    have hdiff : |c - t / (2 * Real.pi) * (b : ℝ)⁻¹ - (c - t / (2 * Real.pi) * (a : ℝ)⁻¹)| =
        |t| / (2 * Real.pi) * ((a : ℝ)⁻¹ - (b : ℝ)⁻¹) := by
      rw [show c - t / (2 * Real.pi) * (b : ℝ)⁻¹ - (c - t / (2 * Real.pi) * (a : ℝ)⁻¹) =
        t / (2 * Real.pi) * ((a : ℝ)⁻¹ - (b : ℝ)⁻¹) by ring, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      congr 1
      apply abs_of_nonneg
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      rw [sub_nonneg]
      exact inv_anti₀ (by linarith) this
    rw [hdiff, hT]
    have hainv : (a : ℝ)⁻¹ ≤ N⁻¹ := inv_anti₀ (by linarith) ha
    have hb' : 0 ≤ (b : ℝ)⁻¹ := by positivity
    have h1 : A ^ 6 / (2 * Real.pi) * ((a : ℝ)⁻¹ - (b : ℝ)⁻¹) ≤ A ^ 6 / (2 * Real.pi) * N⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : A ^ 6 / (2 * Real.pi) * N⁻¹ ≤ A ^ 6 / (6 * N) := by
      rw [show A ^ 6 / (2 * Real.pi) * N⁻¹ = A ^ 6 / (2 * Real.pi * N) by field_simp]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    linarith
  · rw [heq, Icc_self, sum_singleton, norm_ex]
    nlinarith


/-! ### The character as a difference of additive characters -/

private lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, ex, ex, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ex_quarter : ex (1 / 4) = I := by
  rw [ex, show 2 * (Real.pi : ℂ) * I * ((1 / 4 : ℝ) : ℂ) = Real.pi / 2 * I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

private lemma ex_half : ex (1 / 2) = -1 := by
  rw [ex, show 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = Real.pi * I by push_cast; ring]
  exact Complex.exp_pi_mul_I

private lemma chi_values {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    χ 0 = 0 ∧ χ 1 = 1 ∧ χ 2 = 0 ∧ χ 3 = -1 := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  refine ⟨χ.map_nonunit not_isUnit_zero, χ.map_one, ?_, ?_⟩
  · apply χ.map_nonunit
    intro h
    have := h.pow 2
    rw [show (2 : ZMod 4) ^ 2 = 0 by decide] at this
    exact not_isUnit_zero this
  · have h33 : χ 3 * χ 3 = 1 := by
      rw [← map_mul, show (3 : ZMod 4) * 3 = 1 by decide, map_one]
    rcases mul_self_eq_one_iff.mp h33 with h | h
    · exfalso
      apply hχ
      apply MulChar.ext
      intro u
      have hu : ∀ v : (ZMod 4)ˣ, (v : ZMod 4) = 1 ∨ (v : ZMod 4) = 3 := by decide
      rw [MulChar.one_apply_coe]
      rcases hu u with hu | hu
      · rw [hu, χ.map_one]
      · rw [hu, h]
    · exact h

private lemma chi_eq {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) (n : ℤ) :
    χ (n : ZMod 4) = (ex (n / 4) - ex (-n / 4)) / (2 * I) := by
  obtain ⟨h0, h1, h2, h3⟩ := chi_values hχ
  obtain ⟨q, r, rfl, hr0, hr4⟩ : ∃ q r : ℤ, n = 4 * q + r ∧ 0 ≤ r ∧ r < 4 :=
    ⟨n / 4, n % 4, by omega, by omega, by omega⟩
  have hcast : ((4 * q + r : ℤ) : ZMod 4) = ((r : ℤ) : ZMod 4) := by
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
  have hex1 : ex (((4 * q + r : ℤ) : ℝ) / 4) = ex ((r : ℝ) / 4) := by
    rw [← ex_add_int ((r : ℝ) / 4) q]
    congr 1
    push_cast
    ring
  have hex2 : ex (-((4 * q + r : ℤ) : ℝ) / 4) = ex (-(r : ℝ) / 4) := by
    rw [← ex_add_int (-(r : ℝ) / 4) (-q)]
    congr 1
    push_cast
    ring
  rw [hcast, hex1, hex2]
  have hq := ex_quarter
  have hh := ex_half
  have hq' : ex (-1 / 4) = -I := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, ← conj_ex, hq, Complex.conj_I]
  have hh' : ex (-1 / 2) = -1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, ← conj_ex, hh, map_neg, map_one]
  have h34 : ex (3 / 4) = -I := by
    rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, ex_add, hq, hh]
    ring
  have h34' : ex (-3 / 4) = I := by
    rw [show (-3 / 4 : ℝ) = -1 / 4 + -1 / 2 by norm_num, ex_add, hq', hh']
    ring
  interval_cases r
  · simp only [Int.cast_zero, zero_div, neg_zero, sub_self]
    exact h0
  · simp only [Int.cast_one]
    rw [hq, hq', h1]
    field_simp
    ring
  · simp only [Int.cast_ofNat]
    rw [show ((2 : ℝ) / 4) = 1 / 2 by norm_num, show (-(2 : ℝ) / 4) = -1 / 2 by norm_num, hh, hh',
      h2]
    simp
  · simp only [Int.cast_ofNat]
    rw [show (-(3 : ℝ) / 4) = -3 / 4 by norm_num, h34, h34', h3]
    field_simp
    ring

private lemma ex_phase {c t : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    ex (phase c t n) = ex (c * n) * (n : ℂ) ^ (-(t : ℂ) * I) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [phase_of_one_le _ _ hn', sub_eq_add_neg, ex_add]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'), ex,
    show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hn0.le]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

private lemma chi_mul_cpow {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {n : ℤ} (hn : 1 ≤ n)
    (t : ℝ) : χ (n : ZMod 4) * (n : ℂ) ^ (-(t : ℂ) * I) =
      (ex (phase (1 / 4) t n) - ex (phase (-1 / 4) t n)) / (2 * I) := by
  rw [chi_eq hχ, ex_phase hn, ex_phase hn,
    show ((1 / 4 : ℝ) * n) = (n : ℝ) / 4 by ring, show ((-1 / 4 : ℝ) * n) = -(n : ℝ) / 4 by ring]
  ring

private lemma norm_sum_chi_le {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {a b : ℤ} (ha : 1 ≤ a)
    (t : ℝ) {B : ℝ} (h1 : ‖∑ n ∈ Icc a b, ex (phase (1 / 4) t n)‖ ≤ B)
    (h2 : ‖∑ n ∈ Icc a b, ex (phase (-1 / 4) t n)‖ ≤ B) :
    ‖∑ n ∈ Icc a b, χ (n : ZMod 4) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ B := by
  rw [sum_congr rfl fun n hn ↦ chi_mul_cpow hχ (ha.trans (mem_Icc.mp hn).1) t, ← sum_div,
    sum_sub_distrib, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (∑ n ∈ Icc a b, ex (phase (1 / 4) t n))
    (∑ n ∈ Icc a b, ex (phase (-1 / 4) t n))
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-! ### Partial summation -/

private lemma abel_ineq {a : ℤ} (z : ℤ → ℂ) (w : ℤ → ℝ) {B : ℝ} {b : ℤ} (hab : a ≤ b)
    (hw : AntitoneOn w (Set.Icc a b)) (hw0 : ∀ n ∈ Set.Icc a b, 0 ≤ w n)
    (hB : ∀ u ∈ Set.Icc a b, ‖∑ n ∈ Icc a u, z n‖ ≤ B) :
    ‖∑ n ∈ Icc a b, (w n : ℂ) * z n‖ ≤ w a * B := by
  have key : ∀ k : ℕ, a + k ≤ b → ‖∑ n ∈ Icc a (a + k), (w n : ℂ) * z n -
      (w (a + k) : ℂ) * ∑ n ∈ Icc a (a + k), z n‖ ≤ (w a - w (a + k)) * B := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hcb
      set c := a + k with hc
      have hck : a + ((k + 1 : ℕ) : ℤ) = c + 1 := by rw [hc]; push_cast; ring
      rw [hck]
      have hins : Icc a (c + 1) = insert (c + 1) (Icc a c) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnot : c + 1 ∉ Icc a c := by simp
      rw [hins, sum_insert hnot, sum_insert hnot]
      have e : (w (c + 1) : ℂ) * z (c + 1) + ∑ n ∈ Icc a c, (w n : ℂ) * z n -
          (w (c + 1) : ℂ) * (z (c + 1) + ∑ n ∈ Icc a c, z n) =
          (∑ n ∈ Icc a c, (w n : ℂ) * z n - (w c : ℂ) * ∑ n ∈ Icc a c, z n) +
            ((w c - w (c + 1) : ℝ) : ℂ) * ∑ n ∈ Icc a c, z n := by
        push_cast
        ring
      rw [e]
      have hc' : c ∈ Set.Icc a b := ⟨by omega, by omega⟩
      have hc1 : c + 1 ∈ Set.Icc a b := ⟨by omega, by omega⟩
      have hmon : w (c + 1) ≤ w c := hw hc' hc1 (by omega)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have := ih (by omega)
      have := mul_le_mul_of_nonneg_left (hB c hc') (by linarith : 0 ≤ w c - w (c + 1))
      linarith
  have hk := key (b - a).toNat (by omega)
  rw [show a + ((b - a).toNat : ℤ) = b by omega] at hk
  have hZ := hB b ⟨hab, le_rfl⟩
  have hwb := hw0 b ⟨hab, le_rfl⟩
  have h1 : ‖(w b : ℂ) * ∑ n ∈ Icc a b, z n‖ ≤ w b * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb]
    exact mul_le_mul_of_nonneg_left hZ hwb
  calc ‖∑ n ∈ Icc a b, (w n : ℂ) * z n‖ = ‖(∑ n ∈ Icc a b, (w n : ℂ) * z n -
        (w b : ℂ) * ∑ n ∈ Icc a b, z n) + (w b : ℂ) * ∑ n ∈ Icc a b, z n‖ := by ring_nf
    _ ≤ (w a - w b) * B + w b * B := (norm_add_le _ _).trans (add_le_add hk h1)
    _ = w a * B := by ring


/-! ### Exponent bookkeeping on dyadic blocks -/

private lemma rpow_le_of_le_pow {N A : ℝ} {k : ℕ} {r : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A)
    (h : N ≤ A ^ k) (hr : 0 ≤ r) : N ^ r ≤ A ^ ((k : ℝ) * r) := by
  rw [Real.rpow_mul hA, Real.rpow_natCast]
  exact Real.rpow_le_rpow hN h hr

private lemma rpow_le_of_pow_le {N A : ℝ} {k : ℕ} {r : ℝ} (hA : 0 < A) (h : A ^ k ≤ N)
    (hr : r ≤ 0) : N ^ r ≤ A ^ ((k : ℝ) * r) := by
  rw [Real.rpow_mul hA.le, Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h hr

private lemma regime_one {N A σ : ℝ} (hN : 1 ≤ N) (hA : 1 ≤ A) (hσ1 : σ ≤ 1) (h : N ≤ A ^ 2) :
    N ^ (-σ) * N ≤ A ^ (2 * (1 - σ)) := by
  rw [← Real.rpow_add_one (by linarith : N ≠ 0)]
  calc N ^ (-σ + 1) ≤ A ^ (((2 : ℕ) : ℝ) * (-σ + 1)) :=
        rpow_le_of_le_pow (by linarith) (by linarith) h (by linarith)
    _ = A ^ (2 * (1 - σ)) := by congr 1; push_cast; ring

private lemma regime_two {N A σ : ℝ} (hN : 1 ≤ N) (hA : 1 ≤ A) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
    (h1 : A ^ 2 ≤ N) (h2 : N ≤ A ^ 4) :
    N ^ (-σ) * (648 * √N * A + 42 * N / A) ≤ 690 * A ^ (2 * (1 - σ)) := by
  have hN0 : 0 < N := by linarith
  have hA0 : 0 < A := by linarith
  have ha : N ^ (-σ) * √N * A ≤ A ^ (2 * (1 - σ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN0]
    calc N ^ (-σ + 1 / 2) * A ≤ A ^ (((2 : ℕ) : ℝ) * (-σ + 1 / 2)) * A :=
          mul_le_mul_of_nonneg_right (rpow_le_of_pow_le hA0 h1 (by linarith)) hA0.le
      _ = A ^ (((2 : ℕ) : ℝ) * (-σ + 1 / 2) + 1) := (Real.rpow_add_one hA0.ne' _).symm
      _ = A ^ (2 * (1 - σ)) := by congr 1; push_cast; ring
  have hb : N ^ (-σ) * N / A ≤ A ^ (2 * (1 - σ)) := by
    rw [← Real.rpow_add_one hN0.ne']
    calc N ^ (-σ + 1) / A ≤ A ^ (((4 : ℕ) : ℝ) * (-σ + 1)) / A :=
          div_le_div_of_nonneg_right (rpow_le_of_le_pow hN0.le hA0.le h2 (by linarith)) hA0.le
      _ = A ^ (((4 : ℕ) : ℝ) * (-σ + 1) - 1) := (Real.rpow_sub_one hA0.ne' _).symm
      _ ≤ A ^ (2 * (1 - σ)) := Real.rpow_le_rpow_of_exponent_le hA (by push_cast; linarith)
  calc N ^ (-σ) * (648 * √N * A + 42 * N / A) =
        648 * (N ^ (-σ) * √N * A) + 42 * (N ^ (-σ) * N / A) := by ring
    _ ≤ 648 * A ^ (2 * (1 - σ)) + 42 * A ^ (2 * (1 - σ)) := by gcongr
    _ = 690 * A ^ (2 * (1 - σ)) := by ring

private lemma regime_three {N A σ : ℝ} (hN : 1 ≤ N) (hA : 1 ≤ A) (hσ : 1 / 2 ≤ σ)
    (hσ1 : σ ≤ 1) (h1 : A ^ 4 ≤ N) (h2 : N ≤ 2 * A ^ 6) :
    N ^ (-σ) * (4 * A ^ 3 + A ^ 6 / (2 * N) + 48 * N / A ^ 3 + 6) ≤
      107 * A ^ (2 * (1 - σ)) := by
  have hN0 : 0 < N := by linarith
  have hA0 : 0 < A := by linarith
  have hE : 1 ≤ A ^ (2 * (1 - σ)) := Real.one_le_rpow hA (by linarith)
  have hcube : A ^ 3 = A ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast A 3).symm
  have hsix : A ^ 6 = A ^ ((6 : ℕ) : ℝ) := (Real.rpow_natCast A 6).symm
  have ha : N ^ (-σ) * A ^ 3 ≤ A ^ (2 * (1 - σ)) := by
    calc N ^ (-σ) * A ^ 3 ≤ A ^ (((4 : ℕ) : ℝ) * (-σ)) * A ^ 3 :=
          mul_le_mul_of_nonneg_right (rpow_le_of_pow_le hA0 h1 (by linarith)) (by positivity)
      _ = A ^ (((4 : ℕ) : ℝ) * (-σ) + ((3 : ℕ) : ℝ)) := by
          rw [hcube, ← Real.rpow_add hA0]
      _ ≤ A ^ (2 * (1 - σ)) := Real.rpow_le_rpow_of_exponent_le hA (by push_cast; linarith)
  have hb : N ^ (-σ) * (A ^ 6 / N) ≤ A ^ (2 * (1 - σ)) := by
    rw [show N ^ (-σ) * (A ^ 6 / N) = N ^ (-σ) / N * A ^ 6 by ring,
      ← Real.rpow_sub_one hN0.ne']
    calc N ^ (-σ - 1) * A ^ 6 ≤ A ^ (((4 : ℕ) : ℝ) * (-σ - 1)) * A ^ 6 :=
          mul_le_mul_of_nonneg_right (rpow_le_of_pow_le hA0 h1 (by linarith)) (by positivity)
      _ = A ^ (((4 : ℕ) : ℝ) * (-σ - 1) + ((6 : ℕ) : ℝ)) := by
          rw [hsix, ← Real.rpow_add hA0]
      _ ≤ A ^ (2 * (1 - σ)) := Real.rpow_le_rpow_of_exponent_le hA (by push_cast; linarith)
  have hc : N ^ (-σ) * N / A ^ 3 ≤ 2 * A ^ (2 * (1 - σ)) := by
    rw [← Real.rpow_add_one hN0.ne']
    have h2' : N ^ (-σ + 1) ≤ (2 * A ^ 6) ^ (-σ + 1) :=
      Real.rpow_le_rpow hN0.le h2 (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity), hsix, ← Real.rpow_mul hA0.le] at h2'
    have h22 : (2 : ℝ) ^ (-σ + 1) ≤ 2 := by
      calc (2 : ℝ) ^ (-σ + 1) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc N ^ (-σ + 1) / A ^ 3 ≤ 2 ^ (-σ + 1) * A ^ (((6 : ℕ) : ℝ) * (-σ + 1)) / A ^ 3 :=
          div_le_div_of_nonneg_right h2' (by positivity)
      _ ≤ 2 * A ^ (((6 : ℕ) : ℝ) * (-σ + 1)) / A ^ 3 := by gcongr
      _ = 2 * A ^ (((6 : ℕ) : ℝ) * (-σ + 1) - ((3 : ℕ) : ℝ)) := by
          rw [hcube, Real.rpow_sub hA0]
          ring
      _ ≤ 2 * A ^ (2 * (1 - σ)) := by
          have := Real.rpow_le_rpow_of_exponent_le hA
            (show ((6 : ℕ) : ℝ) * (-σ + 1) - ((3 : ℕ) : ℝ) ≤ 2 * (1 - σ) by push_cast; linarith)
          linarith
  have hd : N ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  calc N ^ (-σ) * (4 * A ^ 3 + A ^ 6 / (2 * N) + 48 * N / A ^ 3 + 6) =
        4 * (N ^ (-σ) * A ^ 3) + (N ^ (-σ) * (A ^ 6 / N)) / 2 +
          48 * (N ^ (-σ) * N / A ^ 3) + 6 * N ^ (-σ) := by
        field_simp
    _ ≤ 4 * A ^ (2 * (1 - σ)) + A ^ (2 * (1 - σ)) / 2 + 48 * (2 * A ^ (2 * (1 - σ))) +
          6 * A ^ (2 * (1 - σ)) := by gcongr; linarith
    _ ≤ 107 * A ^ (2 * (1 - σ)) := by linarith


/-! ### Blocks and tail of the partial sums -/

private lemma cpow_split {n : ℤ} (hn : 1 ≤ n) (σ t : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + t * I)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show -((σ : ℂ) + t * I) = ((-σ : ℝ) : ℂ) + (-(t : ℂ) * I) by push_cast; ring,
    Complex.cpow_add _ _ (by exact_mod_cast hn0.ne'),
    show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hn0.le]

private lemma weights_anti {σ : ℝ} (hσ : 0 ≤ σ) {a b : ℤ} (ha : 1 ≤ a) :
    AntitoneOn (fun n : ℤ ↦ (n : ℝ) ^ (-σ)) (Set.Icc a b) := by
  intro x hx y _ hxy
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le one_pos (ha.trans hx.1))
  exact Real.rpow_le_rpow_of_nonpos hx0 (by exact_mod_cast hxy) (by linarith)

private lemma weighted_sum {χ : DirichletCharacter ℂ 4} {σ t : ℝ} {a b : ℤ} (ha : 1 ≤ a) :
    ∑ n ∈ Icc a b, χ (n : ZMod 4) * (n : ℂ) ^ (-((σ : ℂ) + t * I)) =
      ∑ n ∈ Icc a b, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (χ (n : ZMod 4) * (n : ℂ) ^ (-(t : ℂ) * I)) := by
  refine sum_congr rfl fun n hn ↦ ?_
  rw [cpow_split (ha.trans (mem_Icc.mp hn).1)]
  ring

private lemma tail_bound {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {σ t : ℝ} (hσ : 0 ≤ σ)
    {a b : ℤ} (hab : a ≤ b) (ha1 : 1 ≤ a) (ha : 2 * |t| ≤ a) :
    ‖∑ n ∈ Icc a b, χ (n : ZMod 4) * (n : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤
      Real.cot (Real.pi * (1 / 8) / 2) := by
  rw [weighted_sum ha1]
  have hB : ∀ u ∈ Set.Icc a b, ‖∑ n ∈ Icc a u, χ (n : ZMod 4) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      Real.cot (Real.pi * (1 / 8) / 2) := fun u hu ↦
    norm_sum_chi_le hχ ha1 t (kl_phase (Or.inl rfl) hu.1 ha1 ha)
      (kl_phase (Or.inr rfl) hu.1 ha1 ha)
  have hB0 : 0 ≤ Real.cot (Real.pi * (1 / 8) / 2) :=
    (norm_nonneg _).trans (hB a ⟨le_rfl, hab⟩)
  have h := abel_ineq (fun n ↦ χ (n : ZMod 4) * (n : ℂ) ^ (-(t : ℂ) * I))
    (fun n : ℤ ↦ (n : ℝ) ^ (-σ)) hab (weights_anti hσ ha1)
    (fun n hn ↦ Real.rpow_nonneg (by have := hn.1; exact_mod_cast (by omega : (0 : ℤ) ≤ n)) _) hB
  refine h.trans ?_
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have : (a : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha' (by linarith)
  nlinarith

private lemma block_bound {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {σ t A : ℝ}
    (hσ : 1 / 2 ≤ σ) (hA : 1 ≤ A) (hT : |t| = A ^ 6) {N : ℕ} (hN : 1 ≤ N)
    (hN2 : (N : ℝ) ≤ 2 * |t|) {b : ℤ} (hb1 : (N : ℤ) ≤ b) (hb2 : b ≤ 2 * N - 1) :
    ‖∑ n ∈ Icc (N : ℤ) b, χ (n : ZMod 4) * (n : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤
      700 * A ^ (2 * (1 - min σ 1)) := by
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hA0 : 0 < A := by linarith
  set σ' := min σ 1 with hσ'
  have hσ'1 : σ' ≤ 1 := min_le_right _ _
  have hσ'2 : 1 / 2 ≤ σ' := le_min hσ (by norm_num)
  have hE : 1 ≤ A ^ (2 * (1 - σ')) := Real.one_le_rpow hA (by linarith)
  rw [weighted_sum hN1]
  -- a bound `E` for every initial segment of the block
  have key : ∃ E : ℝ, (N : ℝ) ^ (-σ') * E ≤ 700 * A ^ (2 * (1 - σ')) ∧
      ∀ u ∈ Set.Icc (N : ℤ) b, ∀ c : ℝ,
        ‖∑ n ∈ Icc (N : ℤ) u, ex (phase c t n)‖ ≤ E := by
    have hlen : ∀ u ∈ Set.Icc (N : ℤ) b, ((u - N + 1 : ℤ) : ℝ) ≤ N := by
      intro u hu
      have := hu.2
      exact_mod_cast (by omega : u - N + 1 ≤ (N : ℤ))
    have hub : ∀ u ∈ Set.Icc (N : ℤ) b, (u : ℝ) ≤ 2 * N := by
      intro u hu
      have := hu.2
      exact_mod_cast (by omega : u ≤ 2 * (N : ℤ))
    rcases le_or_gt (N : ℝ) (A ^ 2) with h1 | h1
    · refine ⟨N, ?_, fun u hu c ↦ (norm_sum_ex_le_card hu.1 _).trans (hlen u hu)⟩
      have := regime_one hNr hA hσ'1 h1
      linarith
    rcases le_or_gt (N : ℝ) (A ^ 4) with h2 | h2
    · refine ⟨648 * √N * A + 42 * N / A, ?_, fun u hu c ↦ ?_⟩
      · have := regime_two hNr hA hσ'2 hσ'1 h1.le h2
        linarith
      · have hth := third_phase (c := c) hA0 hT hNr (by linarith) hu.1 le_rfl (hub u hu)
        refine hth.trans ?_
        have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hsN2 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by linarith)
        have hL := hlen u hu
        have hL0 : (0 : ℝ) ≤ ((u - N + 1 : ℤ) : ℝ) := by
          have := hu.1
          exact_mod_cast (by omega : (0 : ℤ) ≤ u - N + 1)
        have hsL : √((u - N + 1 : ℤ) : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt hL
        have e1 : 8 * 243 * ((u - N + 1 : ℤ) : ℝ) * (A / (3 * √N)) =
            648 * A * (((u - N + 1 : ℤ) : ℝ) / √N) := by
          field_simp
          ring
        have e2 : 14 * √((u - N + 1 : ℤ) : ℝ) / (A / (3 * √N)) =
            42 * (√((u - N + 1 : ℤ) : ℝ) * √N) / A := by
          field_simp
          ring
        have h3 : ((u - N + 1 : ℤ) : ℝ) / √N ≤ √N := by
          rw [div_le_iff₀ hsN, hsN2]
          exact hL
        have h4 : √((u - N + 1 : ℤ) : ℝ) * √N ≤ N :=
          (mul_le_mul_of_nonneg_right hsL hsN.le).trans hsN2.le
        rw [e1, e2]
        have h5 : 42 * (√((u - N + 1 : ℤ) : ℝ) * √N) / A ≤ 42 * N / A := by
          gcongr
        have h6 : 648 * A * (((u - N + 1 : ℤ) : ℝ) / √N) ≤ 648 * √N * A := by
          nlinarith
        linarith
    · refine ⟨4 * A ^ 3 + A ^ 6 / (2 * N) + 48 * N / A ^ 3 + 6, ?_, fun u hu c ↦ ?_⟩
      · have := regime_three hNr hA hσ'2 hσ'1 h2.le (by rw [hT] at hN2; exact hN2)
        linarith
      · refine (second_phase (c := c) hA0 hT hNr hu.1 le_rfl (hub u hu)).trans (le_of_eq ?_)
        field_simp
        ring
  obtain ⟨E, hE1, hE2⟩ := key
  have hB : ∀ u ∈ Set.Icc (N : ℤ) b,
      ‖∑ n ∈ Icc (N : ℤ) u, χ (n : ZMod 4) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ E := fun u hu ↦
    norm_sum_chi_le hχ hN1 t (hE2 u hu _) (hE2 u hu _)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hB N ⟨le_rfl, hb1⟩)
  have h := abel_ineq (fun n ↦ χ (n : ZMod 4) * (n : ℂ) ^ (-(t : ℂ) * I))
    (fun n : ℤ ↦ (n : ℝ) ^ (-σ)) hb1 (weights_anti (by linarith) hN1)
    (fun n hn ↦ Real.rpow_nonneg (by have := hn.1; exact_mod_cast (by omega : (0 : ℤ) ≤ n)) _) hB
  refine h.trans ?_
  have hw : ((N : ℤ) : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-σ') := by
    rw [Int.cast_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith [min_le_left σ 1])
  calc ((N : ℤ) : ℝ) ^ (-σ) * E ≤ (N : ℝ) ^ (-σ') * E := mul_le_mul_of_nonneg_right hw hE0
    _ ≤ _ := hE1


/-! ### Partial sums of the L-series -/

private lemma dyadic_sum (f : ℤ → ℂ) (K : ℕ) :
    ∑ n ∈ Icc (1 : ℤ) (2 ^ K - 1), f n =
      ∑ k ∈ range K, ∑ n ∈ Icc ((2 : ℤ) ^ k) (2 ^ (k + 1) - 1), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih]
    have hP : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rw [show (2 : ℤ) ^ (K + 1) = 2 * 2 ^ K by ring]
    generalize (2 : ℤ) ^ K = P at hP ⊢
    rw [← sum_union]
    · congr 1
      ext n
      simp only [mem_union, mem_Icc]
      omega
    · rw [disjoint_left]
      intro n h1 h2
      simp only [mem_Icc] at h1 h2
      omega

private lemma sum_Icc_natCast (g : ℤ → ℂ) (M : ℕ) :
    ∑ j ∈ Icc 1 M, g (j : ℤ) = ∑ n ∈ Icc (1 : ℤ) M, g n := by
  refine sum_nbij' (fun j ↦ (j : ℤ)) (fun n ↦ n.toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc] at hj ⊢
    omega
  · intro n hn
    simp only [mem_Icc] at hn ⊢
    omega
  · intro j _
    simp
  · intro n hn
    simp only [mem_Icc] at hn
    omega
  · intro j _
    rfl

private lemma sum_abel_terms (f : ℕ → ℂ) (s : ℂ) (M : ℕ) :
    ∑ n ∈ range M, (∑ j ∈ Icc 1 (n + 1), f j) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
      ∑ j ∈ Icc 1 M, f j * (j : ℂ) ^ (-s) - (∑ j ∈ Icc 1 M, f j) * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      show M + 1 + 1 = M + 2 by ring]
    ring

private lemma norm_sum_chi_le_kl {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ j ∈ Icc 1 M, χ (j : ZMod 4)‖ ≤ Real.cot (Real.pi * (1 / 8) / 2) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Icc_eq_empty (by norm_num : ¬(1 ≤ 0)), sum_empty, norm_zero]
    exact (norm_nonneg _).trans (kl_phase (t := 0) (Or.inl rfl) (le_refl (1 : ℤ)) le_rfl
      (by simp))
  have e := sum_Icc_natCast (fun n ↦ χ (n : ZMod 4) * (n : ℂ) ^ (-((0 : ℝ) : ℂ) * I)) M
  simp only [Int.cast_natCast, ofReal_zero, neg_zero, zero_mul, cpow_zero, mul_one] at e
  rw [e]
  have h1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have := norm_sum_chi_le hχ (le_refl (1 : ℤ)) 0 (b := M)
    (kl_phase (Or.inl rfl) h1 le_rfl (by simp)) (kl_phase (Or.inr rfl) h1 le_rfl (by simp))
  simpa using this

private lemma norm_L_le {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {σ t X : ℝ} (hσ : 0 < σ)
    {M₀ : ℕ} (hX : ∀ M, M₀ ≤ M →
      ‖∑ j ∈ Icc 1 M, χ (j : ZMod 4) * (j : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤ X) :
    ‖χ.LFunction (σ + t * I)‖ ≤ X + Real.cot (Real.pi * (1 / 8) / 2) := by
  have hs : 0 < ((σ : ℂ) + t * I).re := by simp [hσ]
  have h := (MathlibExt.NumberTheory.dirichlet_abel_series χ hχ _ hs).tendsto_sum_nat
  refine le_of_tendsto (tendsto_norm.comp h) ?_
  rw [Filter.eventually_atTop]
  refine ⟨M₀, fun M hM ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [sum_abel_terms (fun j ↦ χ (j : ZMod 4))]
  have hp : ‖((M + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ M + 1))
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hA := norm_sum_chi_le_kl hχ M
  calc _ ≤ ‖∑ j ∈ Icc 1 M, χ (j : ZMod 4) * (j : ℂ) ^ (-((σ : ℂ) + t * I))‖ +
        ‖∑ j ∈ Icc 1 M, χ (j : ZMod 4)‖ * ‖((M + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + t * I))‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ X + Real.cot (Real.pi * (1 / 8) / 2) * 1 := by
        gcongr
        · exact hX M hM
        · exact (norm_nonneg _).trans hA
    _ = X + Real.cot (Real.pi * (1 / 8) / 2) := by ring

private lemma partial_sum_bound {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {σ t A : ℝ}
    (hσ : 1 / 2 ≤ σ) (hA : 1 ≤ A) (hT : |t| = A ^ 6) {K : ℕ} (hK1 : 2 * |t| ≤ 2 ^ K)
    (hK2 : ∀ k < K, (2 : ℝ) ^ k < 2 * |t|) {M : ℕ} (hM : 2 ^ K ≤ M) :
    ‖∑ j ∈ Icc 1 M, χ (j : ZMod 4) * (j : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤
      K * (700 * A ^ (2 * (1 - min σ 1))) + Real.cot (Real.pi * (1 / 8) / 2) := by
  have e := sum_Icc_natCast (fun n ↦ χ (n : ZMod 4) * (n : ℂ) ^ (-((σ : ℂ) + t * I))) M
  simp only [Int.cast_natCast] at e
  rw [e]
  have hP : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hMP : (2 : ℤ) ^ K ≤ M := by exact_mod_cast hM
  have hsplit : Icc (1 : ℤ) M = Icc (1 : ℤ) (2 ^ K - 1) ∪ Icc ((2 : ℤ) ^ K) (M : ℤ) := by
    ext n
    simp only [mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (Icc (1 : ℤ) (2 ^ K - 1)) (Icc ((2 : ℤ) ^ K) (M : ℤ)) := by
    rw [disjoint_left]
    intro n h1 h2
    simp only [mem_Icc] at h1 h2
    omega
  rw [hsplit, sum_union hdisj, dyadic_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ range K, ‖∑ n ∈ Icc ((2 : ℤ) ^ k) (2 ^ (k + 1) - 1),
          χ (n : ZMod 4) * (n : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤
          ∑ _k ∈ range K, 700 * A ^ (2 * (1 - min σ 1)) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hk2 := hK2 k (mem_range.mp hk)
          have := block_bound hχ hσ hA hT (N := 2 ^ k) Nat.one_le_two_pow
            (by push_cast; exact hk2.le) (b := 2 ^ (k + 1) - 1)
            (by push_cast; rw [pow_succ]; have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
                omega)
            (by push_cast; rw [pow_succ]; omega)
          push_cast at this
          exact this
      _ = K * (700 * A ^ (2 * (1 - min σ 1))) := by simp
  · exact tail_bound hχ (by linarith) hMP hP (by push_cast; exact hK1)

private lemma exists_K {T : ℝ} (hT : 1 ≤ T) :
    ∃ K : ℕ, 2 * T ≤ 2 ^ K ∧ (∀ k < K, (2 : ℝ) ^ k < 2 * T) ∧ (2 : ℝ) ^ K < 4 * T := by
  have hex : ∃ K : ℕ, 2 * T ≤ 2 ^ K := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * T) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ not_le.mp (Nat.find_min hex hk), ?_⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, pow_zero] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hlt : (2 : ℝ) ^ k < 2 * T := not_le.mp (Nat.find_min hex (by omega))
  rw [hk, pow_succ]
  linarith

private lemma K_le {K : ℕ} {ε X : ℝ} (hε : 0 < ε) (hK : (2 : ℝ) ^ K ≤ X) :
    (K : ℝ) ≤ X ^ ε / (ε * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have h1 := Real.add_one_le_exp (K * ε * Real.log 2)
  have h2 : Real.exp (K * ε * Real.log 2) = ((2 : ℝ) ^ K) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have h3 : ((2 : ℝ) ^ K) ^ ε ≤ X ^ ε := Real.rpow_le_rpow (by positivity) hK hε.le
  nlinarith


end DirichletModFour

open DirichletModFour in
/-- **Subconvexity bound for the Dirichlet L-function modulo 4.** Let $\varepsilon > 0$ and let
$\chi$ be a non-principal Dirichlet character modulo $4$ (there is exactly one). Then there is a
constant $C$ such that for all real $\sigma$ and $t$ with $1/2 \le \sigma \le 1 + \varepsilon$ and
$|t| \ge 1$,
$$|L(\sigma + it, \chi)| \le C (1 + |t|)^{\max((1 - \sigma)/3,\, 0) + \varepsilon}.$$
The truncation at $0$ follows equation (23) of the source.

Source: Guodong Hua, *On Higher Moments of Dirichlet Coefficients Attached to Symmetric
Power L-Functions Over Certain Sequences of Positive Integers*, INTEGERS 24 (2024),
Article A28, Lemma 5, equation (23). -/
public theorem dirichletLFunction_mod_four_norm_le_subconvex {ε : ℝ} (hε : 0 < ε)
    (χ : DirichletCharacter ℂ 4) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 1 + ε → 1 ≤ |t| →
      ‖χ.LFunction (σ + t * I)‖ ≤ C * (1 + |t|) ^ (max (1 / 3 * (1 - σ)) 0 + ε) := by
  set κ := Real.cot (Real.pi * (1 / 8) / 2) with hκdef
  have hκ : 0 ≤ κ := (norm_nonneg _).trans
    (kl_phase (t := 0) (Or.inl rfl) (le_refl (1 : ℤ)) le_rfl (by simp))
  refine ⟨700 * (4 ^ ε / (ε * Real.log 2)) + 2 * κ, fun σ t hσ _ ht ↦ ?_⟩
  set T := |t| with hTdef
  set A := T ^ (1 / 6 : ℝ) with hAdef
  have hT0 : 0 ≤ T := abs_nonneg t
  have hA : 1 ≤ A := Real.one_le_rpow ht (by norm_num)
  have hA6 : |t| = A ^ 6 := by
    rw [hAdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0]
    norm_num
    exact hTdef.symm
  obtain ⟨K, hK1, hK2, hK3⟩ := exists_K ht
  set e := max (1 / 3 * (1 - σ)) 0 with hedef
  have he0 : 0 ≤ e := le_max_right _ _
  have hAe : A ^ (2 * (1 - min σ 1)) = T ^ e := by
    rw [hAdef, ← Real.rpow_mul hT0]
    congr 1
    rcases le_total σ 1 with h | h
    · rw [min_eq_left h, hedef, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, hedef, max_eq_right (by linarith)]
      ring
  have hL := norm_L_le hχ (X := K * (700 * A ^ (2 * (1 - min σ 1))) + κ) (by linarith)
    (M₀ := 2 ^ K) fun M hM ↦ partial_sum_bound hχ hσ hA hA6 hK1 hK2 hM
  rw [hAe] at hL
  have hKle := K_le hε hK3.le
  rw [Real.mul_rpow (by norm_num) hT0] at hKle
  have h1T : T ≤ 1 + T := by linarith
  have hpow : 1 ≤ (1 + T) ^ (e + ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hTe : T ^ ε * T ^ e ≤ (1 + T) ^ (e + ε) := by
    rw [← Real.rpow_add (by linarith), add_comm ε e]
    exact Real.rpow_le_rpow hT0 h1T (by linarith)
  have hTe0 : 0 ≤ T ^ e := Real.rpow_nonneg hT0 _
  have hc : 0 ≤ 4 ^ ε / (ε * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hmain : (K : ℝ) * (700 * T ^ e) ≤ 700 * (4 ^ ε / (ε * Real.log 2)) * (1 + T) ^ (e + ε) := by
    calc (K : ℝ) * (700 * T ^ e) ≤ (4 ^ ε * T ^ ε / (ε * Real.log 2)) * (700 * T ^ e) :=
          mul_le_mul_of_nonneg_right hKle (by positivity)
      _ = 700 * (4 ^ ε / (ε * Real.log 2)) * (T ^ ε * T ^ e) := by ring
      _ ≤ 700 * (4 ^ ε / (ε * Real.log 2)) * (1 + T) ^ (e + ε) :=
          mul_le_mul_of_nonneg_left hTe (by positivity)
  calc ‖χ.LFunction (σ + t * I)‖ ≤ K * (700 * T ^ e) + κ + κ := hL
    _ ≤ 700 * (4 ^ ε / (ε * Real.log 2)) * (1 + T) ^ (e + ε) + 2 * κ * (1 + T) ^ (e + ε) := by
        nlinarith
    _ = (700 * (4 ^ ε / (ε * Real.log 2)) + 2 * κ) * (1 + T) ^ (e + ε) := by ring

end MetaMathlibExt
