/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Estimates for monic polynomials with real roots

For a monic polynomial `P` with real roots: comparison of `|P (E)|` with `|P (E + i ε)|` outside a
set of small measure, and lower bounds near points at some distance from the roots.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Polynomial
open scoped ENNReal

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- For a monic complex polynomial `P`, the modulus of `P z` is the product of `‖z - r‖` over the
roots `r` of `P`, counted with multiplicity. -/
theorem norm_eval_eq_prod {P : ℂ[X]} (hP : P.Monic) (z : ℂ) :
    ‖P.eval z‖ = (P.roots.map fun r ↦ ‖z - r‖).prod := by
  have hs : P = (P.roots.map fun a ↦ X - C a).prod := by
    have := (IsAlgClosed.splits P).eq_prod_roots
    rwa [hP.leadingCoeff, C_1, one_mul] at this
  have key : ∀ t : Multiset ℂ, ‖((t.map fun a ↦ X - C a).prod).eval z‖ =
      (t.map fun r ↦ ‖z - r‖).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  conv_lhs => rw [hs]
  exact key _

/-- The number of roots of a complex polynomial, counted with multiplicity, is its degree
`natDegree`. -/
theorem card_roots_eq (P : ℂ[X]) : Multiset.card P.roots = P.natDegree :=
  (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

/-- Let `P` be a monic complex polynomial, let `E` and `d` be real, let `M ≥ 1` and let all roots of
`P` have distance at least `M d` from `E`. If `‖s - E‖ ≤ d`, then
`(1 - 1 / M) ^ deg P * ‖P E‖ ≤ ‖P s‖`. -/
theorem norm_eval_ge_of_dist {P : ℂ[X]} (hP : P.Monic) {E d M : ℝ} (hM : 1 ≤ M)
    (h : ∀ r ∈ P.roots, M * d ≤ ‖(E : ℂ) - r‖) {s : ℂ} (hs : ‖s - E‖ ≤ d) :
    (1 - 1 / M) ^ P.natDegree * ‖P.eval (E : ℂ)‖ ≤ ‖P.eval s‖ := by
  have hM0 : 0 < M := by linarith
  have h1M : 0 ≤ 1 - 1 / M := by
    rw [sub_nonneg, div_le_one hM0]; exact hM
  rw [norm_eval_eq_prod hP, norm_eval_eq_prod hP, ← card_roots_eq]
  have key : ∀ t : Multiset ℂ, (∀ r ∈ t, M * d ≤ ‖(E : ℂ) - r‖) →
      (1 - 1 / M) ^ Multiset.card t * (t.map fun r ↦ ‖(E : ℂ) - r‖).prod ≤
        (t.map fun r ↦ ‖s - r‖).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro ht
      have h1 := ih fun r hr ↦ ht r (Multiset.mem_cons_of_mem hr)
      have h2 := ht a (Multiset.mem_cons_self a t)
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
        Multiset.prod_cons, pow_succ]
      have h3 : (1 - 1 / M) * ‖(E : ℂ) - a‖ ≤ ‖s - a‖ := by
        have h4 : ‖(E : ℂ) - a‖ ≤ ‖s - a‖ + d := by
          calc ‖(E : ℂ) - a‖ = ‖(s - a) - (s - E)‖ := by ring_nf
            _ ≤ ‖s - a‖ + ‖s - E‖ := norm_sub_le _ _
            _ ≤ ‖s - a‖ + d := by gcongr
        have h5 : d ≤ 1 / M * ‖(E : ℂ) - a‖ := by
          rw [one_div, le_inv_mul_iff₀ hM0]; exact h2
        linarith
      have h6 : 0 ≤ (t.map fun r ↦ ‖(E : ℂ) - r‖).prod :=
        Multiset.prod_nonneg fun x hx ↦ by
          obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
          exact norm_nonneg _
      calc (1 - 1 / M) ^ Multiset.card t * (1 - 1 / M) *
            (‖(E : ℂ) - a‖ * (t.map fun r ↦ ‖(E : ℂ) - r‖).prod)
          = ((1 - 1 / M) * ‖(E : ℂ) - a‖) *
            ((1 - 1 / M) ^ Multiset.card t * (t.map fun r ↦ ‖(E : ℂ) - r‖).prod) := by ring
        _ ≤ ‖s - a‖ * (t.map fun r ↦ ‖s - r‖).prod := by
            apply mul_le_mul h3 h1 (by positivity) (norm_nonneg _)
  exact key _ h

/- `½ log (1 + (ε / t)²) ≤ 2 √(ε / |t|)`, in multiplicative form. -/
private theorem norm_add_le_exp_sqrt {t ε : ℝ} (ht : t ≠ 0) (hε : 0 ≤ ε) :
    ‖(t : ℂ) + ε * I‖ ≤ Real.exp (2 * √(ε / |t|)) * ‖(t : ℂ)‖ := by
  have ht' : 0 < |t| := abs_pos.mpr ht
  set s : ℝ := √(ε / |t|) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ε / |t| := Real.sq_sqrt (by positivity)
  have h1 : 1 + s ^ 4 ≤ Real.exp (4 * s) := by
    calc 1 + s ^ 4 ≤ (1 + s) ^ 4 := by
          nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3, pow_nonneg hs0 4]
      _ ≤ (Real.exp s) ^ 4 := by
          gcongr
          linarith [Real.add_one_le_exp s]
      _ = Real.exp (4 * s) := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : ‖(t : ℂ) + ε * I‖ ^ 2 = |t| ^ 2 * (1 + s ^ 4) := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, sq_abs]
    have : t ^ 2 ≠ 0 := by positivity
    rw [div_pow, sq_abs]
    field_simp
  have h3 : ‖(t : ℂ) + ε * I‖ ^ 2 ≤ (Real.exp (2 * s) * |t|) ^ 2 := by
    rw [h2, mul_pow, ← Real.exp_nat_mul]
    calc |t| ^ 2 * (1 + s ^ 4) ≤ |t| ^ 2 * Real.exp (4 * s) := by gcongr
      _ = Real.exp ((2 : ℕ) * (2 * s)) * |t| ^ 2 := by push_cast; ring_nf
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_of_sq_le_sq h3 (by positivity)

/- Comparison of `|P (E + i ε)|` with `|P (E)|`. -/
private theorem norm_eval_add_le {P : ℂ[X]} (hP : P.Monic) (hr : ∀ r ∈ P.roots, r.im = 0) {E ε : ℝ}
    (hε : 0 ≤ ε) (hE : ∀ r ∈ P.roots, r ≠ (E : ℂ)) :
    ‖P.eval ((E : ℂ) + ε * I)‖ ≤
      Real.exp (P.roots.map fun r ↦ 2 * √(ε / |E - r.re|)).sum * ‖P.eval (E : ℂ)‖ := by
  rw [norm_eval_eq_prod hP, norm_eval_eq_prod hP]
  have key : ∀ t : Multiset ℂ, (∀ r ∈ t, r.im = 0) → (∀ r ∈ t, r ≠ (E : ℂ)) →
      (t.map fun r ↦ ‖(E : ℂ) + ε * I - r‖).prod ≤
        Real.exp (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum *
          (t.map fun r ↦ ‖(E : ℂ) - r‖).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _ _; simp
    | cons a t ih =>
      intro h1 h2
      have h3 := ih (fun r hr ↦ h1 r (Multiset.mem_cons_of_mem hr))
        fun r hr ↦ h2 r (Multiset.mem_cons_of_mem hr)
      have ha1 := h1 a (Multiset.mem_cons_self a t)
      have ha2 := h2 a (Multiset.mem_cons_self a t)
      have ha : a = (a.re : ℂ) := by apply Complex.ext <;> simp [ha1]
      have hne : E - a.re ≠ 0 := by
        intro h
        apply ha2
        rw [ha, sub_eq_zero.mp h]
      have h4 := norm_add_le_exp_sqrt hne hε
      have e1 : ((E - a.re : ℝ) : ℂ) + ε * I = (E : ℂ) + ε * I - a := by
        conv_rhs => rw [ha]
        push_cast
        ring
      have e2 : ((E - a.re : ℝ) : ℂ) = (E : ℂ) - a := by
        conv_rhs => rw [ha]
        push_cast
        ring
      rw [e1, e2] at h4
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.prod_cons, Real.exp_add]
      have h5 : 0 ≤ (t.map fun r ↦ ‖(E : ℂ) + ε * I - r‖).prod :=
        Multiset.prod_nonneg fun x hx ↦ by
          obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
          exact norm_nonneg _
      calc _ ≤ (Real.exp (2 * √(ε / |E - a.re|)) * ‖(E : ℂ) - a‖) *
            (Real.exp (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum *
              (t.map fun r ↦ ‖(E : ℂ) - r‖).prod) := mul_le_mul h4 h3 h5 (by positivity)
        _ = _ := by ring
  exact key _ hr hE

/-- The integral of `√(1 / |t|)` over `(-1, 1)`, as an extended nonnegative real number. -/
noncomputable def sqrtConst : ℝ≥0∞ := ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (√(1 / |t|))

/-- The constant `sqrtConst` is finite. -/
theorem sqrtConst_lt_top : sqrtConst < ∞ := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ √(1 / |t|)) volume 0 1 := by
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine h2.congr fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [abs_of_pos ht.1, Real.sqrt_eq_rpow, one_div t, Real.inv_rpow ht.1.le,
      Real.rpow_neg ht.1.le]
  have h2 : IntervalIntegrable (fun t : ℝ ↦ √(1 / |t|)) volume (-1) 0 := by
    have h3 := (IntervalIntegrable.iff_comp_neg (by simp)).mp h1
    simp only [abs_neg, neg_zero] at h3
    exact h3.symm
  have h3 := h2.trans h1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h3
  have h4 := h3.2
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ Real.sqrt_nonneg _)] at h4
  exact h4

private theorem lintegral_sqrt_le (a b x₀ : ℝ) :
    ∫⁻ E in Icc a b, ENNReal.ofReal (√(1 / |E - x₀|)) ≤ ENNReal.ofReal (b - a) + sqrtConst := by
  set g : ℝ → ℝ≥0∞ := (Ioo (-1 : ℝ) 1).indicator fun t ↦ ENNReal.ofReal (√(1 / |t|)) with hg
  have hgm : Measurable g := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    fun_prop
  have h1 : ∀ E, ENNReal.ofReal (√(1 / |E - x₀|)) ≤ 1 + g (E - x₀) := by
    intro E
    by_cases h : E - x₀ ∈ Ioo (-1 : ℝ) 1
    · rw [hg, indicator_of_mem h]
      exact le_add_self
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_le_one]
      have h2 : 1 ≤ |E - x₀| := by
        by_contra h3
        push Not at h3
        exact h (abs_lt.mp h3)
      rw [div_le_one (by linarith)]
      exact h2
  calc ∫⁻ E in Icc a b, ENNReal.ofReal (√(1 / |E - x₀|))
      ≤ ∫⁻ E in Icc a b, (1 + g (E - x₀)) := lintegral_mono fun E ↦ h1 E
    _ = volume (Icc a b) + ∫⁻ E in Icc a b, g (E - x₀) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ ENNReal.ofReal (b - a) + ∫⁻ E, g (E - x₀) := by
        rw [Real.volume_Icc]
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (b - a) + sqrtConst := by
        rw [lintegral_sub_right_eq_self g x₀, hg, lintegral_indicator measurableSet_Ioo]
        rfl

/-- Let `P` be a monic complex polynomial of positive degree all of whose roots are real, and let
`ε, κ > 0`. The set of `E ∈ [a, b]` with `exp (κ * deg P) * ‖P E‖ < ‖P (E + i ε)‖` has Lebesgue
measure at most `2 √ε / κ * (max (b - a) 0 + sqrtConst)`. -/
theorem volume_bad_le {P : ℂ[X]} (hP : P.Monic) (hr : ∀ r ∈ P.roots, r.im = 0) {a b ε κ : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (hdeg : P.natDegree ≠ 0) :
    volume {E : ℝ | E ∈ Icc a b ∧
      Real.exp (κ * P.natDegree) * ‖P.eval (E : ℂ)‖ < ‖P.eval ((E : ℂ) + ε * I)‖} ≤
      ENNReal.ofReal (2 * √ε / κ) * (ENNReal.ofReal (b - a) + sqrtConst) := by
  set q : ℕ := P.natDegree with hq
  have hqpos : (0 : ℝ) < q := by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (b - a) + sqrtConst with hc
  set S : ℝ → ℝ := fun E ↦ (P.roots.map fun r ↦ 2 * √(ε / |E - r.re|)).sum with hS
  -- the integral of the sum
  have hsum : ∀ t : Multiset ℂ,
      Measurable (fun E : ℝ ↦ (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum) ∧
      (∀ E : ℝ, 0 ≤ (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum) ∧
      ∫⁻ E in Icc a b, ENNReal.ofReal (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum ≤
        Multiset.card t * (ENNReal.ofReal (2 * √ε) * c) := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons r t ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hm : Measurable fun E : ℝ ↦ 2 * √(ε / |E - r.re|) := by fun_prop
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      refine ⟨hm.add h1, fun E ↦ add_nonneg (by positivity) (h2 E), ?_⟩
      have h4 : ∫⁻ E in Icc a b, ENNReal.ofReal (2 * √(ε / |E - r.re|)) ≤
          ENNReal.ofReal (2 * √ε) * c := by
        calc ∫⁻ E in Icc a b, ENNReal.ofReal (2 * √(ε / |E - r.re|))
            = ∫⁻ E in Icc a b, ENNReal.ofReal (2 * √ε) * ENNReal.ofReal (√(1 / |E - r.re|)) := by
              refine lintegral_congr fun E ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [div_eq_mul_one_div ε, Real.sqrt_mul hε.le]
              ring
          _ = ENNReal.ofReal (2 * √ε) * ∫⁻ E in Icc a b, ENNReal.ofReal (√(1 / |E - r.re|)) :=
              lintegral_const_mul _ (by fun_prop)
          _ ≤ _ := by
              gcongr
              exact lintegral_sqrt_le a b r.re
      calc ∫⁻ E in Icc a b, ENNReal.ofReal
            (2 * √(ε / |E - r.re|) + (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum)
          = ∫⁻ E in Icc a b, (ENNReal.ofReal (2 * √(ε / |E - r.re|)) +
            ENNReal.ofReal (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum) := by
            refine lintegral_congr fun E ↦ ?_
            rw [ENNReal.ofReal_add (by positivity) (h2 E)]
        _ = (∫⁻ E in Icc a b, ENNReal.ofReal (2 * √(ε / |E - r.re|))) +
            ∫⁻ E in Icc a b, ENNReal.ofReal (t.map fun r ↦ 2 * √(ε / |E - r.re|)).sum :=
            lintegral_add_left (by fun_prop) _
        _ ≤ ENNReal.ofReal (2 * √ε) * c + Multiset.card t * (ENNReal.ofReal (2 * √ε) * c) :=
            add_le_add h4 h3
        _ = _ := by push_cast; ring
  obtain ⟨hSm, hS0, hSint⟩ := hsum P.roots
  rw [card_roots_eq, ← hq] at hSint
  -- the roots form a null set
  have hroots : volume {E : ℝ | (E : ℂ) ∈ P.roots.toFinset} = 0 := by
    refine Set.Finite.measure_zero ?_ _
    refine Set.Finite.preimage (f := fun E : ℝ ↦ (E : ℂ)) (Complex.ofReal_injective.injOn)
      (P.roots.toFinset.finite_toSet)
  have hsub : {E : ℝ | E ∈ Icc a b ∧
      Real.exp (κ * q) * ‖P.eval (E : ℂ)‖ < ‖P.eval ((E : ℂ) + ε * I)‖} ⊆
      {E : ℝ | (E : ℂ) ∈ P.roots.toFinset} ∪
        {E | ENNReal.ofReal (κ * q) ≤ ENNReal.ofReal (S E)} ∩ Icc a b := by
    rintro E ⟨hE, hlt⟩
    by_cases hroot : (E : ℂ) ∈ P.roots.toFinset
    · exact Or.inl hroot
    · refine Or.inr ⟨?_, hE⟩
      apply ENNReal.ofReal_le_ofReal
      by_contra hcon
      push Not at hcon
      have h1 := norm_eval_add_le hP hr hε.le (E := E) fun r hr' h ↦
        hroot (by rw [← h]; exact Multiset.mem_toFinset.mpr hr')
      have h2 : Real.exp (S E) ≤ Real.exp (κ * q) := Real.exp_le_exp.mpr hcon.le
      have h3 : Real.exp (S E) * ‖P.eval (E : ℂ)‖ ≤ Real.exp (κ * q) * ‖P.eval (E : ℂ)‖ := by
        gcongr
      exact absurd hlt (not_lt.mpr (h1.trans h3))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hroots, zero_add, ← Measure.restrict_apply' measurableSet_Icc]
  have hκq : ENNReal.ofReal (κ * q) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (meas_ge_le_lintegral_div (by fun_prop) hκq ENNReal.ofReal_ne_top).trans ?_
  rw [ENNReal.div_le_iff hκq ENNReal.ofReal_ne_top]
  refine hSint.trans (le_of_eq ?_)
  have h1 : ENNReal.ofReal (2 * √ε / κ) * ENNReal.ofReal (κ * q) = q * ENNReal.ofReal (2 * √ε) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc (q : ℝ≥0∞) * (ENNReal.ofReal (2 * √ε) * c) = (q * ENNReal.ofReal (2 * √ε)) * c := by ring
    _ = _ := by rw [← h1]; ring

/-- For a complex polynomial `P` and a real `δ`, the set of real numbers at distance less than `δ`
from some root of `P` has Lebesgue measure at most `deg P * max (2 δ) 0`. -/
theorem volume_near_roots_le (P : ℂ[X]) (δ : ℝ) :
    volume {E : ℝ | ∃ r ∈ P.roots, ‖(E : ℂ) - r‖ < δ} ≤ P.natDegree * ENNReal.ofReal (2 * δ) := by
  rw [← card_roots_eq]
  have key : ∀ t : Multiset ℂ, volume {E : ℝ | ∃ r ∈ t, ‖(E : ℂ) - r‖ < δ} ≤
      Multiset.card t * ENNReal.ofReal (2 * δ) := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have hsub : {E : ℝ | ∃ r ∈ a ::ₘ t, ‖(E : ℂ) - r‖ < δ} ⊆
          Metric.ball a.re δ ∪ {E : ℝ | ∃ r ∈ t, ‖(E : ℂ) - r‖ < δ} := by
        rintro E ⟨r, hr, hlt⟩
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · left
          rw [Metric.mem_ball, Real.dist_eq]
          have := (Complex.abs_re_le_norm ((E : ℂ) - r)).trans_lt hlt
          simpa using this
        · exact Or.inr ⟨r, hr, hlt⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_ball, Multiset.card_cons]
      push_cast
      rw [add_mul, one_mul, add_comm]
      gcongr
  exact key _

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
