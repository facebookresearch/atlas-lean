/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.CriticalValues
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.HyperbolicTrace
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.ZeroLyapunov

/-!
# Frequencies which are well approximated by rational numbers

If the Weyl function of the almost Mathieu operator with coupling `0 < λ ≤ 1` extends
holomorphically to a neighbourhood of a real energy in the sense of `KotExt`, then the frequency
is not well approximated by rational numbers, in the sense of `WellApprox`.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Polynomial

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- For every `C` and `N` there are an integer `p` and a coprime `q ≥ N`, `q ≠ 0`, with
`|α - p / q| < 1 / q ^ 2` and `C q ^ 10 |α - p / q| ^ 8 ≤ λ ^ (5 q)`: the frequency `α` has rational
approximations which are good compared with the powers of the coupling `λ`. -/
def WellApprox (lam α : ℝ) : Prop :=
  ∀ C : ℝ, ∀ N : ℕ, ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ q ≠ 0 ∧ IsCoprime p (q : ℤ) ∧
    |α - p / q| < 1 / (q : ℝ) ^ 2 ∧ C * (q : ℝ) ^ 10 * |α - p / q| ^ 8 ≤ lam ^ (5 * q)

/- At some phase the trace is not much larger than the Lyapunov exponent predicts. -/
private theorem exists_norm_trace_le {v : ℝ → ℝ} {B : ℝ} (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {α : ℝ} {p : ℤ} {q : ℕ} (hq : q ≠ 0) (hα : q * α = p) {z : ℂ}
    (hz : 0 < z.im) : ∃ x, ‖(transA v α x z q).trace‖ ≤ Real.exp (q * lyap v α z) + 1 := by
  have hc := continuous_weylM_left hv hB α hz
  have hne : ∀ y, weylM v α y z ≠ 0 := fun y ↦ weylM_ne_zero hB α y hz
  have hlc : Continuous fun x ↦ Real.log ‖weylM v α x z‖ :=
    hc.norm.log fun x ↦ (norm_pos_iff.mpr (hne x)).ne'
  have hgc : ∀ j : ℕ, Continuous fun x ↦ Real.log ‖weylM v α (x + j * α) z‖ := fun j ↦
    hlc.comp (by fun_prop : Continuous fun x : ℝ ↦ x + j * α)
  have hsum : ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ =
      -(q * lyap v α z) := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hgc j).intervalIntegrable _ _]
    have h1 : ∀ j ∈ Finset.range q, ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α (x + j * α) z‖ =
        ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α x z‖ := fun j _ ↦
      intervalIntegral_add_right_eq (f := fun x ↦ Real.log ‖weylM v α x z‖)
        (fun x ↦ by simp only [weylM_add_one hp]) (j * α)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, lyap]
    ring
  obtain ⟨x, hx⟩ : ∃ x, -(q * lyap v α z) ≤
      ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ := by
    by_contra hcon
    push Not at hcon
    have hsc : Continuous fun x ↦ ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ :=
      continuous_finsetSum _ fun j _ ↦ hgc j
    have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (one_pos : (0 : ℝ) < 1) (g := fun _ ↦ -(q * lyap v α z)) hsc.continuousOn continuousOn_const
      (fun x _ ↦ (hcon x).le) ⟨0, by simp, hcon 0⟩
    rw [hsum, intervalIntegral.integral_const] at h1
    simp at h1
  refine ⟨x, ?_⟩
  have hμ := weylMult_ne_zero hB α x hz q
  have h1 : ‖weylMult v α x z q‖⁻¹ ≤ Real.exp (q * lyap v α z) := by
    have h2 : Real.log ‖weylMult v α x z q‖ =
        ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ := by
      rw [weylMult, norm_prod, Real.log_prod]
      · simp only [norm_neg]
      · exact fun j _ ↦ (norm_pos_iff.mpr (neg_ne_zero.mpr (hne _))).ne'
    rw [← h2] at hx
    rw [← Real.exp_log (inv_pos.mpr (norm_pos_iff.mpr hμ)), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [trace_transA_eq hB hp hα x hz]
  have h3 := norm_weylMult_lt_one hB hp hq hα x hz
  calc _ ≤ ‖weylMult v α x z q‖ + ‖(weylMult v α x z q)⁻¹‖ := norm_add_le _ _
    _ ≤ 1 + Real.exp (q * lyap v α z) := by
        rw [norm_inv]
        exact add_le_add h3.le h1
    _ = _ := add_comm _ _

/- The trace over a period is real at real energies. -/
private theorem eval_tracePoly_real (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) (E : ℝ) :
    (tracePoly v α x n).eval (E : ℂ) = (((tracePoly v α x n).eval (E : ℂ)).re : ℂ) := by
  have h1 : (starRingEnd ℂ) ((tracePoly v α x n).eval (E : ℂ)) =
      (tracePoly v α x n).eval (E : ℂ) := by
    rw [eval_tracePoly, trace_transA, map_sub, ← dirDet_conj, ← dirDet_conj, Complex.conj_ofReal]
  exact (Complex.conj_eq_iff_re.mp h1).symm

/-- **Critical values of the trace of the almost Mathieu operator.** Let `0 < λ ≤ 1`, let `p` be
coprime to `n + 2` and let `(n + 2) α = p`. If the derivative in the energy of the trace of the
transfer matrix over `n + 2` steps at the phase `0` vanishes at the real energy `e`, then at some
phase the trace at `e` has absolute value at least `2 + 4 λ ^ (n + 2)`. -/
theorem exists_large_trace {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {α : ℝ} {p : ℤ} {n : ℕ}
    (hcop : IsCoprime p ((n + 2 : ℕ) : ℤ)) (hα : ((n + 2 : ℕ) : ℝ) * α = p) {e : ℝ}
    (hd : (tracePoly (amoV lam) α 0 n).derivative.eval (e : ℂ) = 0) :
    ∃ y, 2 + 4 * lam ^ (n + 2) ≤ ‖(transA (amoV lam) α y e (n + 2)).trace‖ := by
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  set q : ℕ := n + 2 with hq
  have hq0 : q ≠ 0 := by omega
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  -- the derivative does not depend on the phase
  have hder : ∀ y, (tracePoly (amoV lam) α y n).derivative =
      (tracePoly (amoV lam) α 0 n).derivative := by
    intro y
    have h2 : tracePoly (amoV lam) α y n = tracePoly (amoV lam) α 0 n +
        C ((2 * lam ^ q - 2 * lam ^ q * Real.cos (2 * Real.pi * (q * y)) : ℝ) : ℂ) := by
      refine Polynomial.funext fun z ↦ ?_
      obtain ⟨b, hb⟩ := exists_trace_eq_sub_cos lam hq0 hcop hα z
      rw [eval_add, eval_C, eval_tracePoly, eval_tracePoly, hb, hb]
      push_cast
      simp
    rw [h2, derivative_add, derivative_C, add_zero]
  have hcrit : ∀ y, 2 ≤ |((tracePoly (amoV lam) α y n).eval (e : ℂ)).re| := by
    intro y
    obtain ⟨hPm, hPdeg⟩ := tracePoly_monic (amoV lam) α y n
    refine two_le_abs_of_critical hPm (by rw [hPdeg]; omega)
      (t := fun x : ℝ ↦ ((tracePoly (amoV lam) α y n).eval (x : ℂ)).re)
      (fun x ↦ eval_tracePoly_real _ _ _ _ _) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      (by rw [hder]; exact hd)
    · rw [eval_tracePoly] at hz
      exact im_eq_zero_of_trace_transA hB hp hα y (c := 2) (by simp) hz
    · rw [eval_tracePoly] at hz
      exact im_eq_zero_of_trace_transA hB hp hα y (c := -2) (by simp) hz
  obtain ⟨b, hb⟩ := exists_trace_eq_sub_cos lam hq0 hcop hα (e : ℂ)
  set β : ℝ := b.re with hβ
  have hval : ∀ y, ((tracePoly (amoV lam) α y n).eval (e : ℂ)).re =
      β - 2 * lam ^ q * Real.cos (2 * Real.pi * (q * y)) := by
    intro y
    rw [eval_tracePoly, hb, Complex.sub_re, Complex.ofReal_re]
  have hnorm : ∀ y, |β - 2 * lam ^ q * Real.cos (2 * Real.pi * (q * y))| ≤
      ‖(transA (amoV lam) α y e q).trace‖ := by
    intro y
    rw [← hval, eval_tracePoly]
    exact Complex.abs_re_le_norm _
  have hl0 : 0 < lam ^ q := by positivity
  have hl1 : lam ^ q ≤ 1 := pow_le_one₀ h0.le h1
  have c0 : Real.cos (2 * Real.pi * (q * 0)) = 1 := by simp
  have c1 : Real.cos (2 * Real.pi * (q * (1 / 4 / q))) = 0 := by
    rw [show 2 * Real.pi * (q * (1 / 4 / q)) = Real.pi / 2 by field_simp; ring, Real.cos_pi_div_two]
  have c2 : Real.cos (2 * Real.pi * (q * (1 / 2 / q))) = -1 := by
    rw [show 2 * Real.pi * (q * (1 / 2 / q)) = Real.pi by field_simp, Real.cos_pi]
  have e0 := hcrit 0
  have e1 := hcrit (1 / 4 / q)
  have e2 := hcrit (1 / 2 / q)
  rw [hval, c0] at e0
  rw [hval, c1] at e1
  rw [hval, c2] at e2
  rw [mul_zero, sub_zero] at e1
  rcases le_abs.mp e1 with h2 | h2
  · refine ⟨1 / 2 / q, le_trans ?_ (hnorm _)⟩
    rw [c2]
    have h3 : 2 + 2 * lam ^ q ≤ β := by
      rcases le_abs.mp e0 with h4 | h4
      · linarith
      · linarith
    exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨0, le_trans ?_ (hnorm _)⟩
    rw [c0]
    have h3 : β ≤ -(2 + 2 * lam ^ q) := by
      rcases le_abs.mp e2 with h4 | h4
      · linarith
      · linarith
    exact le_trans (by linarith) (neg_le_abs _)

/- Two roots of the trace polynomial close to a real point produce a critical point close to
it. -/
private theorem exists_critical_of_two_roots {v : ℝ → ℝ} {α x : ℝ} {n : ℕ} {E₀ R : ℝ}
    (hr : ∀ r ∈ (tracePoly v α x n).roots, r.im = 0)
    (hcard : 2 ≤ Multiset.card ((tracePoly v α x n).roots.filter fun r ↦ |r.re - E₀| < R)) :
    ∃ e : ℝ, |e - E₀| < R ∧ (tracePoly v α x n).derivative.eval (e : ℂ) = 0 := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = tracePoly v α x n := ⟨_, rfl⟩
  have hreal : ∀ E : ℝ, (P.eval (E : ℂ)).im = 0 := by
    intro E
    rw [hP, eval_tracePoly_real]
    exact Complex.ofReal_im _
  have hP0 : P ≠ 0 := by rw [hP]; exact (tracePoly_monic v α x n).1.ne_zero
  rw [← hP] at hr hcard ⊢
  obtain ⟨a, b, t, hab⟩ : ∃ a b t, P.roots.filter (fun r ↦ |r.re - E₀| < R) = a ::ₘ b ::ₘ t := by
    obtain ⟨a, t', ht'⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < Multiset.card (P.roots.filter fun r ↦ |r.re - E₀| < R) by omega) |>.imp
      fun a ha ↦ Multiset.exists_cons_of_mem ha
    have h2 : 0 < Multiset.card t' := by
      rw [ht', Multiset.card_cons] at hcard; omega
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp h2
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hb
    exact ⟨a, b, t, by rw [ht', ht]⟩
  have ha : a ∈ P.roots.filter fun r ↦ |r.re - E₀| < R := by rw [hab]; simp
  have hb : b ∈ P.roots.filter fun r ↦ |r.re - E₀| < R := by rw [hab]; simp
  obtain ⟨ha1, ha2⟩ := Multiset.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := Multiset.mem_filter.mp hb
  have hare : a = (a.re : ℂ) := by apply Complex.ext <;> simp [hr a ha1]
  have hbre : b = (b.re : ℂ) := by apply Complex.ext <;> simp [hr b hb1]
  by_cases heq : a = b
  · -- a double root
    refine ⟨a.re, ha2, ?_⟩
    rw [← hare]
    have h2 : 1 < P.rootMultiplicity a := by
      rw [← count_roots]
      have h3 : Multiset.count a (P.roots.filter fun r ↦ |r.re - E₀| < R) ≤
          Multiset.count a P.roots := Multiset.count_le_of_le _ (Multiset.filter_le _ _)
      rw [hab, ← heq] at h3
      simp only [Multiset.count_cons_self] at h3
      omega
    exact ((one_lt_rootMultiplicity_iff_isRoot hP0).mp h2).2
  · -- two different roots and Rolle's theorem
    have key : ∀ a b : ℝ, a < b → P.eval (a : ℂ) = 0 → P.eval (b : ℂ) = 0 → |a - E₀| < R →
        |b - E₀| < R → ∃ e : ℝ, |e - E₀| < R ∧ P.derivative.eval (e : ℂ) = 0 := by
      intro a b hlt h1 h2 h3 h4
      have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (P.eval (x : ℂ)).re)
          (P.derivative.eval (x : ℂ)).re x := fun x ↦ (P.hasDerivAt (x : ℂ)).real_of_complex
      obtain ⟨e, he, he'⟩ := exists_hasDerivAt_eq_zero hlt
        (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (by rw [h1, h2]) fun x _ ↦ hd x
      refine ⟨e, ?_, ?_⟩
      · rw [abs_lt] at h3 h4 ⊢
        exact ⟨by linarith [he.1], by linarith [he.2]⟩
      · apply Complex.ext
        · simpa using he'
        · have h5 : HasDerivAt (fun x : ℝ ↦ (-I * P.eval (x : ℂ)).re)
              (-I * P.derivative.eval (e : ℂ)).re e :=
            ((P.hasDerivAt (e : ℂ)).const_mul (-I)).real_of_complex
          have h6 : (fun x : ℝ ↦ (-I * P.eval (x : ℂ)).re) = fun _ ↦ 0 := by
            funext x
            simp [hreal x]
          rw [h6] at h5
          have h7 := h5.unique (hasDerivAt_const e (0 : ℝ))
          simpa using h7
    have h1 : P.eval ((a.re : ℝ) : ℂ) = 0 := by rw [← hare]; exact (mem_roots'.mp ha1).2
    have h2 : P.eval ((b.re : ℝ) : ℂ) = 0 := by rw [← hbre]; exact (mem_roots'.mp hb1).2
    have hne : a.re ≠ b.re := fun h ↦ heq (by rw [hare, hbre, h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact key _ _ h h1 h2 ha2 hb2
    · exact key _ _ h h2 h1 hb2 ha2

/- For good rational approximations with large denominators, the trace polynomial has at least two
roots in a given neighbourhood of an energy across which the Weyl function extends. -/
private theorem exists_two_roots {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {α E₀ ρ : ℝ}
    {M : ℝ → ℂ → ℂ} (h : KotExt (amoV lam) α E₀ ρ M) (hρ : 0 < ρ) {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, ∃ δ > 0, ∀ (p : ℤ) (n : ℕ), N ≤ n + 2 → IsCoprime p ((n + 2 : ℕ) : ℤ) →
      |p / ((n + 2 : ℕ) : ℝ) - α| < δ →
      2 ≤ Multiset.card ((tracePoly (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) 0 n).roots.filter
        fun r ↦ |r.re - E₀| < R) := by
  have hv : Continuous (amoV lam) := continuous_amoV lam
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  obtain ⟨c, hc, hgrow⟩ := h.exists_lyap_growth hρ hv hp hB
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ / 4 ∧ ε ≤ c * R ^ 2 / 12 :=
    ⟨min (ρ / 4) (c * R ^ 2 / 12), by positivity, min_le_left _ _, min_le_right _ _⟩
  set κ : ℝ := c * ε / 8 with hκ
  have hκ0 : 0 < κ := by positivity
  have e1 := eventually_lyap_close hv hB hp hε E₀ E₀ α hκ0
  have e2 := eventually_lyap_close hv hB hp (show 0 < 2 * ε by positivity) E₀ E₀ α hκ0
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / κ)
  refine ⟨N, δ, hδ, fun p n hNn hcop hpq ↦ ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n + 2 := ⟨_, rfl⟩
  rw [← hq] at hNn hcop hpq ⊢
  have hq0 : q ≠ 0 := by omega
  have hqpos : (0 : ℝ) < q := by positivity
  obtain ⟨α', hα'def⟩ : ∃ α' : ℝ, α' = p / q := ⟨_, rfl⟩
  rw [← hα'def] at hpq ⊢
  have hα' : (q : ℝ) * α' = p := by rw [hα'def]; field_simp
  obtain ⟨d1, d2⟩ := hδ' (y := α') (by rw [Real.dist_eq]; exact hpq)
  have hE : E₀ ∈ Icc E₀ E₀ := ⟨le_rfl, le_rfl⟩
  have d1' := (abs_le.mp (d1 E₀ hE)).2
  have d2' := (abs_le.mp (d2 E₀ hE)).1
  obtain ⟨P, hP⟩ : ∃ P, P = tracePoly (amoV lam) α' 0 n := ⟨_, rfl⟩
  obtain ⟨hPm, hPdeg⟩ := tracePoly_monic (amoV lam) α' 0 n
  have hPr := im_eq_zero_of_mem_roots_tracePoly hB hp (α := α') (p := p) (n := n)
    (by rw [← hq]; exact hα') 0
  rw [← hP] at hPm hPdeg hPr ⊢
  rw [← hq] at hPdeg
  have hPe : ∀ z, P.eval z = (transA (amoV lam) α' 0 z q).trace := by
    intro z; rw [hP, eval_tracePoly, hq]
  by_contra hcon
  push Not at hcon
  have hgr := norm_eval_two_mul_le hPm hPr (E := E₀) (ε := ε) (R := R) hε hR
  rw [hPdeg] at hgr
  set L₁ : ℝ := lyap (amoV lam) α (E₀ + ε * I) with hL₁
  set L₂ : ℝ := lyap (amoV lam) α (E₀ + (2 * ε : ℝ) * I) with hL₂
  have hL₁0 : 0 ≤ L₁ := lyap_nonneg hv hp hB α (by simpa using hε)
  have hL : L₁ + 8 * κ ≤ L₂ := by
    have := hgrow ε hε hε1
    rw [hκ]; linarith
  -- lower bound at `E₀ + 2 i ε`
  have low : Real.exp (q * (L₂ - κ)) - 5 ≤ ‖P.eval ((E₀ : ℂ) + (2 * ε : ℝ) * I)‖ := by
    obtain ⟨x, hx⟩ := exists_norm_trace_ge hv hB hp hq0 hα' (z := (E₀ : ℂ) + (2 * ε : ℝ) * I)
      (by simpa using hε)
    have h2 := norm_trace_sub_trace_le h0 h1 hq0 hcop hα' x 0 ((E₀ : ℂ) + (2 * ε : ℝ) * I)
    have h4 : Real.exp (q * (L₂ - κ)) ≤
        Real.exp (q * lyap (amoV lam) α' (E₀ + (2 * ε : ℝ) * I)) := by
      refine Real.exp_le_exp.mpr ?_
      gcongr
      linarith
    rw [hPe]
    linarith
  -- upper bound at `E₀ + i ε`
  have upp : ‖P.eval ((E₀ : ℂ) + ε * I)‖ ≤ Real.exp (q * (L₁ + κ)) + 5 := by
    obtain ⟨x, hx⟩ := exists_norm_trace_le hv hB hp hq0 hα' (z := (E₀ : ℂ) + ε * I)
      (by simpa using hε)
    have h2 := norm_trace_sub_trace_le h0 h1 hq0 hcop hα' 0 x ((E₀ : ℂ) + ε * I)
    have h4 : Real.exp (q * lyap (amoV lam) α' (E₀ + ε * I)) ≤ Real.exp (q * (L₁ + κ)) := by
      refine Real.exp_le_exp.mpr ?_
      gcongr
      linarith
    rw [hPe]
    linarith
  have hs : 3 / 2 * ε ^ 2 / R ^ 2 ≤ κ := by
    rw [div_le_iff₀ (by positivity), hκ]
    nlinarith
  have h2pow : (2 : ℝ) ^ (Multiset.card (P.roots.filter fun r ↦ |r.re - E₀| < R)) ≤ 2 := by
    calc _ ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 := pow_one 2
  have h1le : 1 ≤ Real.exp (q * (L₁ + κ)) := Real.one_le_exp (by positivity)
  have hfin : Real.exp (q * (L₂ - κ)) - 5 ≤ 12 * Real.exp (q * (L₁ + 2 * κ)) := by
    calc Real.exp (q * (L₂ - κ)) - 5
        ≤ 2 * Real.exp (q * κ) * (Real.exp (q * (L₁ + κ)) + 5) := by
          refine low.trans (hgr.trans ?_)
          gcongr
      _ ≤ 2 * Real.exp (q * κ) * (6 * Real.exp (q * (L₁ + κ))) := by gcongr; linarith
      _ = 12 * (Real.exp (q * κ) * Real.exp (q * (L₁ + κ))) := by ring
      _ = 12 * Real.exp (q * (L₁ + 2 * κ)) := by rw [← Real.exp_add]; congr 2; ring
  have h1le' : 1 ≤ Real.exp (q * (L₁ + 2 * κ)) := Real.one_le_exp (by positivity)
  have h5 : Real.exp (q * (L₁ + 2 * κ)) * Real.exp (5 * (q * κ)) ≤ Real.exp (q * (L₂ - κ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : q * (L₁ + 8 * κ) ≤ q * L₂ := by gcongr
    linarith
  have hqκ : 1 ≤ q * κ := by
    have h6 : (N : ℝ) ≤ q := by exact_mod_cast hNn
    rw [div_le_iff₀ hκ0] at hN
    calc (1 : ℝ) ≤ N * κ := hN
      _ ≤ q * κ := by gcongr
  have h6 : 18 ≤ Real.exp (5 * (q * κ)) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 5 * (q * κ) by positivity)
    nlinarith
  nlinarith

/-- **The well approximable case.** Let `0 < λ ≤ 1` and let `α` be well approximated in the sense of
`WellApprox`. Then the Weyl function of the almost Mathieu operator with coupling `λ` and frequency
`α` does not extend, in the sense of `KotExt`, to a disc of radius `ρ > 0` around a real energy
`E₀`. -/
theorem false_of_wellApprox {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {α E₀ ρ : ℝ} {M : ℝ → ℂ → ℂ}
    (hWA : WellApprox lam α) (h : KotExt (amoV lam) α E₀ ρ M) (hρ : 0 < ρ) : False := by
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  obtain ⟨C, hC, hdist⟩ := h.exists_dist_le hρ hB (Cv := 4 * Real.pi) (by positivity)
    (amoV_lipschitz h0 h1)
  obtain ⟨N₁, δ, hδ, hroots⟩ := exists_two_roots h0 h1 h hρ (show 0 < ρ / 4 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / δ)
  obtain ⟨p, q, hNq, hq0, hcop, hpq, hsmall⟩ := hWA (C ^ 2) (max (max N₁ (N₂ + 1)) 2)
  have hq1 : N₁ ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hNq)
  have hq2 : N₂ + 1 ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hNq)
  have hq3 : 2 ≤ q := (le_max_right _ _).trans hNq
  have hqpos : (0 : ℝ) < q := by positivity
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  obtain ⟨α', hα'def⟩ : ∃ α' : ℝ, α' = p / q := ⟨_, rfl⟩
  have hα' : (q : ℝ) * α' = p := by rw [hα'def]; field_simp
  have hclose : |α' - α| < δ := by
    rw [hα'def, abs_sub_comm]
    refine hpq.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at hN₂
    have h2 : (N₂ : ℝ) ≤ q := by exact_mod_cast (by omega : N₂ ≤ q)
    calc (1 : ℝ) ≤ N₂ * δ := hN₂
      _ ≤ q * δ := by gcongr
      _ = δ * (q * 1) := by ring
      _ ≤ δ * (q * q) := by gcongr
      _ = δ * (q : ℝ) ^ 2 := by ring
  -- the critical point
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have hr2 := hroots p n hq1 hcop (by rw [← hα'def]; exact hclose)
  rw [← hα'def] at hr2 hsmall
  have hPr := im_eq_zero_of_mem_roots_tracePoly hB hp hα' 0
  obtain ⟨e, he, hd⟩ := exists_critical_of_two_roots hPr hr2
  obtain ⟨y, hy⟩ := exists_large_trace h0 h1 hcop hα' hd
  -- the upper bound
  have hball : (e : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (C * |α - α'| ^ 4) ^ (((5 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hη5 : η ^ 5 = C * |α - α'| ^ 4 := by
    rw [hηdef]; exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hηd : ∀ x, dist (h.pt hball x) (h.pt hball (x + (α' - α))) ≤ η := by
    intro x
    have h2 := hdist e hball he.le x (x + (α' - α))
    rw [show x - (x + (α' - α)) = α - α' by ring, ← hη5] at h2
    exact (pow_le_pow_iff_left₀ dist_nonneg hη0 (by norm_num)).mp h2
  have hup := h.norm_trace_le hball hα' hηd y
  set Q : ℝ := ((n + 2 : ℕ) : ℝ) with hQ
  set l : ℝ := lam ^ (n + 2) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := pow_le_one₀ h0.le h1
  have hs : (Q * η) ^ 2 ≤ l := by
    have h2 : ((Q * η) ^ 2) ^ 5 ≤ l ^ 5 := by
      calc ((Q * η) ^ 2) ^ 5 = Q ^ 10 * (η ^ 5) ^ 2 := by ring
        _ = C ^ 2 * Q ^ 10 * |α - α'| ^ 8 := by rw [hη5]; ring
        _ ≤ lam ^ (5 * (n + 2)) := hsmall
        _ = l ^ 5 := by rw [hl, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ (by positivity) hl0.le (by norm_num)).mp h2
  have hcosh : 2 * Real.cosh (Q * η / 2) ≤ 2 + l / 2 := by
    have h2 : Real.cosh (Q * η / 2) ≤ Real.exp ((Q * η / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    have h3 : (Q * η / 2) ^ 2 / 2 = (Q * η) ^ 2 / 8 := by ring
    have h4 : Real.exp ((Q * η) ^ 2 / 8) ≤ 1 + 2 * ((Q * η) ^ 2 / 8) := by
      have h5 : |(Q * η) ^ 2 / 8| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have h6 := Real.abs_exp_sub_one_le h5
      rw [abs_of_nonneg (by positivity : 0 ≤ (Q * η) ^ 2 / 8)] at h6
      linarith [(abs_le.mp h6).2]
    rw [h3] at h2
    linarith
  linarith

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
