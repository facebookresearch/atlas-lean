/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HadamardProduct.DiscreteMonotonicity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Coefficients of an exponential

For an analytic germ vanishing at zero, differentiating its exponential gives
a recurrence for the coefficients. Cauchy–Schwarz controls the growth of the
partial sums of squares. A logarithmic estimate converts this into a triangularly
weighted sum for the original germ.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "J" => Complex.wimanTaylorCoefficient

private lemma exp_recurrence {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    (k + 1 : ℂ) * J (Complex.exp ∘ g) (k + 1) =
      ∑ i ∈ Finset.range (k + 1), (i + 1 : ℂ) * J g (i + 1) *
        J (Complex.exp ∘ g) (k - i) := by
  have h : Filter.EventuallyEq (nhds 0) (deriv (Complex.exp ∘ g))
      (fun z => deriv g z * (Complex.exp ∘ g) z) := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    exact hz.differentiableAt.hasDerivAt.cexp.deriv.trans (mul_comm _ _)
  rw [← coeff_deriv, coeff_congr h, coeff_mul hg.deriv hg.cexp]
  simp only [coeff_deriv]

private def mass (c : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ‖c i‖ ^ 2

private def moment (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * ‖a (i + 1)‖) ^ 2

private lemma mass_pos {c : ℕ → ℂ} (hc : c 0 = 1) (n : ℕ) : 0 < mass c n :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, by simp, by simp [hc]⟩

private lemma mass_growth {a c : ℕ → ℂ} {n : ℕ}
    (h : (n + 1 : ℂ) * c (n + 1) =
      ∑ i ∈ Finset.range (n + 1), (i + 1 : ℂ) * a (i + 1) * c (n - i)) :
    mass c (n + 1) ≤ mass c n * (1 + moment a (n + 1) / (n + 1 : ℝ) ^ 2) := by
  have h₁ : (n + 1 : ℝ) * ‖c (n + 1)‖ ≤
      ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℝ) * ‖a (i + 1)‖) * ‖c (n - i)‖ := by
    have hn (i : ℕ) : ‖(i + 1 : ℂ)‖ = (i + 1 : ℝ) := by
      simpa using Complex.norm_natCast (i + 1)
    rw [← hn, ← norm_mul, h]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, hn])
  have h₂ := (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h₃ := Finset.sum_range_reflect (fun i => ‖c i‖ ^ 2) (n + 1)
  simp only [Nat.add_sub_cancel] at h₃
  rw [h₃, mul_pow] at h₂
  rw [mul_add, mul_one, mul_div_assoc', mass, Finset.sum_range_succ]
  exact add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr (by
    rw [mul_comm, mul_comm (mass c n)]
    exact h₂))

private lemma log_growth {s t k e : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (he : 0 ≤ e) (h : t ≤ s * (1 + e / k ^ 2)) :
    Real.log t - Real.log (k + 1) ≤ Real.log s - Real.log k + (e - k) / (k * (k + 1)) := by
  have hlog : Real.log (1 + e / k ^ 2) - Real.log (1 + 1 / k) ≤ (e - k) / (k * (k + 1)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have hl := Real.log_le_log ht h
  rw [Real.log_mul hs.ne' (by positivity)] at hl
  rw [show 1 + 1 / k = (k + 1) / k by field_simp, Real.log_div (by positivity) hk.ne'] at hlog
  linarith

private def score (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ((i + 1 : ℝ) * ‖a (i + 1)‖ ^ 2 - 1 / (i + 1 : ℝ)) * ((n : ℝ) - i) / (n + 1 : ℝ)

private lemma score_step (a : ℕ → ℂ) (n : ℕ) :
    score a (n + 1) = score a n +
      (moment a (n + 1) - (n + 1 : ℝ)) / ((n + 1 : ℝ) * (n + 1 + 1 : ℝ)) := by
  have h : moment a (n + 1) - (n + 1 : ℝ) =
      ∑ i ∈ Finset.range (n + 1), (((i + 1 : ℝ) * ‖a (i + 1)‖) ^ 2 - 1) := by
    simp [moment, Finset.sum_sub_distrib]
  rw [h, Finset.sum_div, score, score, Finset.sum_range_succ, Finset.sum_range_succ _ n,
    ← add_assoc, ← Finset.sum_add_distrib]
  push_cast
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · field_simp
    ring
  · field_simp
    ring

private lemma mass_log {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hz : g 0 = 0) (m : ℕ) :
    Real.log (mass (J (Complex.exp ∘ g)) m) - Real.log (m + 1 : ℝ) ≤ score (J g) m := by
  have h0 : J (Complex.exp ∘ g) 0 = 1 := by simp [coeff_zero, hz]
  induction m with
  | zero => simp [mass, score, h0]
  | succ n ih =>
    rw [score_step, Nat.cast_succ]
    exact (log_growth (mass_pos h0 n) (mass_pos h0 _) (by positivity)
      (by unfold moment; positivity) (mass_growth (exp_recurrence hg n))).trans
        (add_le_add_left ih _)

/-- For a holomorphic injection on a disk about zero of radius greater than one
with value zero and derivative one at zero, there exists a sequence with
squared norms summing to at most `m + 1` from index zero through each `m`. Its
self-convolution at index `k` equals the original Taylor coefficient at index `k + 1`. -/
public theorem exists_factor {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hi : Set.InjOn f (Metric.ball 0 R))
    (hz : f 0 = 0) (hd : HasDerivAt f 1 0) :
    ∃ c : ℕ → ℂ, (∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), ‖c i‖ ^ 2 ≤ m + 1) ∧
      ∀ k : ℕ, J f (k + 1) = ∑ i ∈ Finset.range (k + 1), c i * c (k - i) := by
  have hsub := Metric.ball_subset_ball (x := (0 : ℂ)) hR.le
  have h : DiskMap f 1 := ⟨hf.mono hsub, hi.mono hsub, hz, zero_lt_one, by simpa using hd⟩
  let g := halfLog f 1
  have hg : AnalyticAt ℂ g 0 := h.analytic_halfLog
  refine ⟨J (Complex.exp ∘ g), fun m => ?_, fun k => ?_⟩
  · have h0 : J (Complex.exp ∘ g) 0 = 1 := by simp [g, coeff_zero, h.halfLog_zero]
    apply (Real.log_le_log_iff (mass_pos h0 m) (by positivity)).mp
    refine sub_nonpos.mp ((mass_log hg h.halfLog_zero m).trans ?_)
    rw [score, ← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (logarithmic_inequality hR hf hi hz hd m)
      (by positivity)
  · have he : Filter.EventuallyEq (nhds 0) (dslope f 0)
        (fun z => (Complex.exp ∘ g) z * (Complex.exp ∘ g) z) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hmem
      simpa only [g, Function.comp_apply, Complex.ofReal_one, div_one, two_mul,
        Complex.exp_add] using
        (h.exp_halfLog hmem).symm
    rw [← coeff_dslope (hf.analyticAt (Metric.ball_mem_nhds _ (zero_lt_one.trans hR))),
      coeff_congr he, coeff_mul hg.cexp hg.cexp]

end MathlibExt.Analysis.Complex.HadamardProduct
