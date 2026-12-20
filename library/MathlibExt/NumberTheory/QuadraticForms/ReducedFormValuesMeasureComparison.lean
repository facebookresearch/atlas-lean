/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.NumberTheory.QuadraticForms.ReducedFormValuesSum

/-!
# Comparing the values of a reduced form with a continuous measure

Let `q(m, n) = a m² + b m n + c n²` with integers `|b| ≤ a ≤ c` and `d = 4ac - b² > 0`, let `μ` be
the sum of the Dirac masses at the values `q(m, n)`, `(m, n) ∈ ℤ × ℤ_{≥1}`, and let `μ'` be
`(π/2) δ_{√d/2}` plus `π/√d` times Lebesgue measure on `[√d/2, ∞)`. Then
`∫_0^x μ((0, t]) dt ≤ ∫_0^x μ'((0, t]) dt` for every `x ≥ 0`.

## Proof

The left side is `∑_{n ≥ 1} ∑_m (x - q(m, n))_+`: `μ((0, t])` counts the `q(m, n) ≤ t`, and
`∫_0^x 1_{q ≤ t} dt = (x - q)_+`; both sums have finite support, so they are real sums. The right
side is `(π/2)(x - √d/2)_+ + (π/√d)(x - √d/2)_+²/2 = π (x² - d/4)_+/(2√d)`. The inequality between
the two is the summed bound `MetaMathlibExt.tsum_tsum_max_sub_reducedForm_le`.
-/

@[expose] public section

namespace MetaMathlibExt

open Real MeasureTheory Set

namespace ReducedFormMeasureComparison

-- `q(m, n) ≥ a |m| (|m| - n)` and `q(m, n) ≥ (3/4) a n²`.
private theorem q_ge {a b c : ℤ} (ha : 0 < a) (hba : |b| ≤ a) (hac : a ≤ c) (m : ℤ) (n : ℝ)
    (hn : 0 ≤ n) :
    (a : ℝ) * (|(m : ℝ)| * (|(m : ℝ)| - n)) ≤ a * m ^ 2 + b * m * n + c * n ^ 2 ∧
      3 / 4 * (a : ℝ) * n ^ 2 ≤ a * m ^ 2 + b * m * n + c * n ^ 2 := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : |(b : ℝ)| ≤ a := by rw [← Int.cast_abs]; exact_mod_cast hba
  have hc : (a : ℝ) ≤ c := by exact_mod_cast hac
  have hbm : -((a : ℝ) * |(m : ℝ)| * n) ≤ b * m * n := by
    have : |(b : ℝ) * m| ≤ a * |(m : ℝ)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    nlinarith [neg_abs_le ((b : ℝ) * m)]
  have hm2 : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
  constructor
  · nlinarith [sq_nonneg n]
  · nlinarith [sq_nonneg (|(m : ℝ)| - n / 2)]

-- `∫_0^x 1_{q ≤ t} dt = (x - q)_+` for `q > 0`.
private theorem lintegral_indicator_Ioc {q x : ℝ} (hq : 0 < q) :
    ∫⁻ t in Ioc 0 x, (Ioc 0 t).indicator 1 q = ENNReal.ofReal (x - q) := by
  have h : ∀ t, (Ioc 0 t).indicator (1 : ℝ → ENNReal) q = (Ici q).indicator 1 t := fun t => by
    by_cases ht : q ≤ t <;> simp [Set.indicator, hq, ht]
  simp_rw [h]
  rw [lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
    show Ici q ∩ Ioc 0 x = Icc q x by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, hq.trans_le h1, h3⟩,
    Real.volume_Icc]

end ReducedFormMeasureComparison

open ReducedFormMeasureComparison

/-- **Comparing the values of a reduced form with a continuous measure.** Let
`q(m, n) = a m² + b m n + c n²` with integers `|b| ≤ a ≤ c` (for instance a Gauss-reduced form) and
`a > 0`, so that `d = 4ac - b² > 0`. Let `μ = ∑_{(m, n) ∈ ℤ × ℤ_{≥1}} δ_{q(m, n)}`, and let `μ'` be
the sum of `(π/2) δ_{√d/2}` and of the measure of density `π/√d` with respect to Lebesgue measure
on `[√d/2, ∞)`. Then for every `x ≥ 0`
$$\int_0^x \mu((0, t]) \, dt \le \int_0^x \mu'((0, t]) \, dt.$$

Here `n ≥ 1` is written `k + 1` for `k : ℕ`, the integrals are lower Lebesgue integrals over
`Ioc 0 x`, and `μ((0, t])` is `μ([0, t])`, as `q > 0`. The proof evaluates the left side as
`∑_{n ≥ 1} ∑_m (x - q(m, n))_+` and the right side as `π (x² - d/4)_+/(2√d)`; these evaluations are
not part of this statement. For `Re s > 1` the
transforms are `μ̂(s) = ∑ q(m, n)^{-s}` and `μ̂'(s) = (π/2) (s/(s - 1)) (√d/2)^{-s}`; they are not
part of this statement.

Source: recomputed; Oesterlé states the inequality and refers to the announced article [Oe] for it:
J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312) and §3.3, Exemples 1) (p. 316). -/
theorem lintegral_reducedForm_values_le {a b c : ℤ} (ha : 0 < a) (hba : |b| ≤ a) (hac : a ≤ c)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ t in Ioc 0 x, (Measure.sum fun p : ℕ × ℤ =>
        Measure.dirac ((a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2))
          (Ioc 0 t) ≤
      ∫⁻ t in Ioc 0 x,
        (ENNReal.ofReal (π / 2) • Measure.dirac (√(4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 2) +
          ENNReal.ofReal (π / √(4 * (a : ℝ) * c - (b : ℝ) ^ 2)) •
            volume.restrict (Ici (√(4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 2))) (Ioc 0 t) := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hA1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set q : ℤ → ℝ → ℝ := fun m n => (a : ℝ) * m ^ 2 + b * m * n + c * n ^ 2 with hqdef
  set d : ℝ := 4 * (a : ℝ) * c - (b : ℝ) ^ 2 with hddef
  have hb : |(b : ℝ)| ≤ a := by rw [← Int.cast_abs]; exact_mod_cast hba
  have hc : (a : ℝ) ≤ c := by exact_mod_cast hac
  have hd : 0 < d := by
    rw [hddef]; nlinarith [sq_abs (b : ℝ), abs_nonneg (b : ℝ)]
  have hqpos : ∀ (m : ℤ) (k : ℕ), 0 < q m ((k : ℝ) + 1) := fun m k => by
    have := (q_ge ha hba hac m ((k : ℝ) + 1) (by positivity)).2
    nlinarith [(by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)]
  -- the left side
  have hL : ∫⁻ t in Ioc 0 x, (Measure.sum fun p : ℕ × ℤ =>
        Measure.dirac ((a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2))
          (Ioc 0 t) =
      ENNReal.ofReal (∑' k : ℕ, ∑' m : ℤ, max (x - q m ((k : ℝ) + 1)) 0) := by
    change ∫⁻ t in Ioc 0 x, (Measure.sum fun p : ℕ × ℤ =>
      Measure.dirac (q p.2 ((p.1 : ℝ) + 1))) (Ioc 0 t) = _
    simp_rw [Measure.sum_apply _ measurableSet_Ioc, Measure.dirac_apply' _ measurableSet_Ioc]
    have hind : ∀ (t : ℝ) (p : ℕ × ℤ),
        (Ioc 0 t).indicator (1 : ℝ → ENNReal) (q p.2 ((p.1 : ℝ) + 1)) =
        (Ici (q p.2 ((p.1 : ℝ) + 1))).indicator 1 t := fun t p => by
      by_cases ht : q p.2 ((p.1 : ℝ) + 1) ≤ t <;> simp [Set.indicator, hqpos p.2 p.1, ht]
    simp_rw [hind]
    rw [lintegral_tsum (f := fun (p : ℕ × ℤ) (t : ℝ) =>
      (Ici (q p.2 ((p.1 : ℝ) + 1))).indicator (1 : ℝ → ENNReal) t)
      fun p => (measurable_const.indicator measurableSet_Ici).aemeasurable]
    simp_rw [← hind, lintegral_indicator_Ioc (hqpos _ _)]
    rw [tsum_prod (f := fun (k : ℕ) (m : ℤ) => ENNReal.ofReal (x - q m ((k : ℝ) + 1)))]
    -- finite supports, for the conversion to real sums
    have hinner : ∀ k : ℕ, Summable fun m : ℤ => max (x - q m ((k : ℝ) + 1)) 0 := fun k => by
      set K : ℕ := k + 1 + ⌈x⌉₊ + 1
      refine summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K) fun m hm => ?_
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      have hmK : (K : ℝ) < |(m : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_natCast]
        have : (K : ℤ) < |m| := by
          rcases hm with h | h
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact_mod_cast this
      have hK : (K : ℝ) = (k : ℝ) + 1 + ⌈x⌉₊ + 1 := by simp only [K]; push_cast; ring
      have hxc := Nat.le_ceil x
      have h1 := (q_ge ha hba hac m ((k : ℝ) + 1) (by positivity)).1
      have h2 : 1 ≤ |(m : ℝ)| - ((k : ℝ) + 1) := by linarith
      have h4 : |(m : ℝ)| ≤ |(m : ℝ)| * (|(m : ℝ)| - ((k : ℝ) + 1)) :=
        le_mul_of_one_le_right (abs_nonneg _) h2
      have h5 : |(m : ℝ)| * (|(m : ℝ)| - ((k : ℝ) + 1)) ≤
          a * (|(m : ℝ)| * (|(m : ℝ)| - ((k : ℝ) + 1))) :=
        le_mul_of_one_le_left (by nlinarith [abs_nonneg (m : ℝ)]) hA1
      have hq : q m ((k : ℝ) + 1) = a * m ^ 2 + b * m * ((k : ℝ) + 1) + c * ((k : ℝ) + 1) ^ 2 := rfl
      refine max_eq_right ?_
      rw [hq]; linarith
    have hrow0 : ∀ k : ℕ, ⌈x⌉₊ + 2 ≤ k + 1 → ∀ m : ℤ, max (x - q m ((k : ℝ) + 1)) 0 = 0 := by
      intro k hk m
      have hk' : (⌈x⌉₊ : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast hk
      have hxc := Nat.le_ceil x
      have h2 := (q_ge ha hba hac m ((k : ℝ) + 1) (by positivity)).2
      refine max_eq_right ?_
      nlinarith
    have houter : Summable fun k : ℕ => ∑' m : ℤ, max (x - q m ((k : ℝ) + 1)) 0 := by
      refine summable_of_ne_finset_zero (s := Finset.range (⌈x⌉₊ + 2)) fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [tsum_congr (hrow0 k (by omega)), tsum_zero]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => tsum_nonneg fun m => le_max_right _ _) houter]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => le_max_right _ _) (hinner k)]
    refine tsum_congr fun m => ?_
    rcases le_total 0 (x - q m ((k : ℝ) + 1)) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  -- the right side
  set s₀ := √d / 2 with hs₀
  have hs₀pos : 0 < s₀ := by positivity
  have hsd : √d = 2 * s₀ := by rw [hs₀]; ring
  have hs₀sq : s₀ ^ 2 = d / 4 := by rw [hs₀, div_pow, Real.sq_sqrt hd.le]; ring
  have hμ' : ∀ t, (ENNReal.ofReal (π / 2) • Measure.dirac s₀ +
      ENNReal.ofReal (π / √d) • volume.restrict (Ici s₀)) (Ioc 0 t) =
      ENNReal.ofReal (π / 2) * (Ici s₀).indicator 1 t +
        ENNReal.ofReal (π / √d) * ENNReal.ofReal (t - s₀) := fun t => by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      show Ioc 0 t ∩ Ici s₀ = Icc s₀ t by
        ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h3, h2⟩; exact ⟨⟨hs₀pos.trans_le h3, h2⟩, h3⟩,
      Real.volume_Icc]
    congr 2
    by_cases ht : s₀ ≤ t <;> simp [Set.indicator, hs₀pos, ht]
  have hint : ∫⁻ t in Ioc 0 x, ENNReal.ofReal (t - s₀) =
      ENNReal.ofReal (max (x - s₀) 0 ^ 2 / 2) := by
    have hc : Continuous fun t : ℝ => max (t - s₀) 0 := by fun_prop
    have h1 : ∀ t, ENNReal.ofReal (t - s₀) = ENNReal.ofReal (max (t - s₀) 0) := fun t => by
      rcases le_total 0 (t - s₀) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)
      (Filter.Eventually.of_forall fun t => le_max_right _ _), ← intervalIntegral.integral_of_le hx]
    congr 1
    rcases le_total x s₀ with hxs | hxs
    · rw [max_eq_right (by linarith), intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
        fun t ht => by
          rw [uIcc_of_le hx] at ht; simp only; rw [max_eq_right (by linarith [ht.2])]]
      simp
    · rw [max_eq_left (by linarith), ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 s₀) (hc.intervalIntegrable s₀ x),
        intervalIntegral.integral_congr (a := 0) (b := s₀) (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [uIcc_of_le hs₀pos.le] at ht; simp only; rw [max_eq_right (by linarith [ht.2])],
        intervalIntegral.integral_congr (a := s₀) (b := x) (g := fun t => t - s₀) fun t ht => by
          rw [uIcc_of_le hxs] at ht; simp only; rw [max_eq_left (by linarith [ht.1])]]
      rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
        smul_eq_mul]
      ring
  simp_rw [hμ']
  rw [lintegral_add_left (f := fun t => ENNReal.ofReal (π / 2) * (Ici s₀).indicator 1 t)
      ((measurable_const.indicator measurableSet_Ici).const_mul _),
    lintegral_const_mul (f := (Ici s₀).indicator (1 : ℝ → ENNReal)) _
      (measurable_const.indicator measurableSet_Ici),
    lintegral_const_mul (f := fun t => ENNReal.ofReal (t - s₀)) _
      ((measurable_id.sub_const _).ennreal_ofReal), hint,
    lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
  rw [hL]
  -- compare the real numbers
  have hcore := tsum_tsum_max_sub_reducedForm_le ha hba hac hx
  rw [← hddef] at hcore
  have hvol : volume (Ici s₀ ∩ Ioc 0 x) = ENNReal.ofReal (max (x - s₀) 0) := by
    rw [show Ici s₀ ∩ Ioc 0 x = Icc s₀ x by
      ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, hs₀pos.trans_le h1, h3⟩, Real.volume_Icc]
    rcases le_total 0 (x - s₀) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  rw [hvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hcore.trans (le_of_eq ?_))
  rw [hsd]
  rcases le_total x s₀ with hxs | hxs
  · rw [max_eq_right (by nlinarith), max_eq_right (by linarith)]; simp
  · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]
    field_simp
    nlinarith [hs₀sq]

end MetaMathlibExt
