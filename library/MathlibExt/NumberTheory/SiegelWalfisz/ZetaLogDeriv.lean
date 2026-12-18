/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.SiegelWalfisz.PartialSummation
import MathlibExt.NumberTheory.SiegelWalfisz.LowerBound
import MathlibExt.NumberTheory.SiegelWalfisz.LogDerivative

/-!
# Derivatives of `-ζ'/ζ - ζ` right of `Re s = 1`

For $\operatorname{Re} s > 1$ the Dirichlet series $F(s) = \sum_n (\Lambda(n) - 1) n^{-s}$ equals
$-\zeta'(s)/\zeta(s) - \zeta(s)$. We show that every derivative $F^{(k)}$ is bounded by a power
of $\log(|\operatorname{Im} s| + 3)$ in the strip $1 < \operatorname{Re} s \le 2$.

* For $|\operatorname{Im} s| \ge 1$ we combine the bound for derivatives of a logarithmic
  derivative with upper bounds for $\zeta^{(j)}$ (partial summation) and the lower bound for
  $|\zeta(s)|$.
* For $|\operatorname{Im} s| \le 1$ we write $\zeta(s) = Z(s)/(s-1)$ with $Z$ entire and
  non-vanishing on $\operatorname{Re} s \ge 1$, so that
  $F(s) = -Z'(s)/Z(s) - (Z(s) - 1)/(s - 1)$ extends holomorphically to a neighbourhood of the
  compact rectangle $[1, 2] \times [-1, 1]$, where its derivatives are bounded.

## Main results

* `exists_norm_iteratedDeriv_LSeries_vonMangoldt_sub_one_le`: the bound
  $|F^{(k)}(s)| \le C \log(|\operatorname{Im} s| + 3)^K$ for $1 < \operatorname{Re} s \le 2$.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapter 13)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology

/-- `log (|t| + 3) ≥ 1`. -/
private lemma one_le_log_abs_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have := abs_nonneg t
  linarith

/-- On `Re s > 1`, the Dirichlet series of `Λ - 1` is `-ζ'/ζ - ζ`. -/
private lemma LSeries_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ) - 1) s =
      -(deriv riemannZeta s / riemannZeta s) - riemannZeta s := by
  have h : (fun n => (Λ n : ℂ) - 1) = (fun n => (Λ n : ℂ)) - 1 := rfl
  rw [h, LSeries_sub (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_one_iff.mpr hs),
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries_one_eq_riemannZeta hs, neg_div]

private lemma isOpen_one_lt_re : IsOpen {z : ℂ | 1 < z.re} :=
  isOpen_lt continuous_const continuous_re

/-- On `Re s > 1`, derivatives of the Dirichlet series of `Λ - 1` are those of `-ζ'/ζ - ζ`. -/
private lemma iteratedDeriv_LSeries_eq (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv k (LSeries (fun n => (Λ n : ℂ) - 1)) s =
      iteratedDeriv k (fun z => -(deriv riemannZeta z / riemannZeta z) - riemannZeta z) s :=
  EventuallyEq.iteratedDeriv_eq k <|
    eventually_of_mem (isOpen_one_lt_re.mem_nhds hs) fun _ hz => LSeries_eq_of_one_lt_re hz

private lemma differentiableOn_riemannZeta :
    DifferentiableOn ℂ riemannZeta {z : ℂ | 1 < z.re} := fun z hz =>
  (differentiableAt_riemannZeta fun h => by simp [h] at hz).differentiableWithinAt

private lemma differentiableOn_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

/-- Upper bound for `ζ^{(j)}` with `|Im s| ≥ 1`. -/
private lemma exists_norm_iteratedDeriv_riemannZeta_le (k : ℕ) : ∃ D : ℝ, 0 < D ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| → ∀ j ≤ k + 1,
      ‖iteratedDeriv j riemannZeta s‖ ≤ D * Real.log (|s.im| + 3) ^ (k + 2) := by
  choose Cz hCz hz using fun j => exists_norm_iteratedDeriv_LFunction_le j
  refine ⟨∑ j ∈ Finset.range (k + 2), ((j.factorial : ℝ) + Cz j), ?_, ?_⟩
  · exact Finset.sum_pos (fun j _ => by have := hCz j; positivity) (by simp)
  intro s hs1 hs2 him j hj
  set L := Real.log (|s.im| + 3)
  have hL : 1 ≤ L := one_le_log_abs_add_three _
  have h := (hz j 1 s hs1 hs2).2
  simp only [LFunction_modOne_eq, Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
  have hs1' : 1 ≤ ‖s - 1‖ := by
    refine him.trans (le_of_eq_of_le ?_ (abs_im_le_norm (s - 1)))
    simp
  have hpole : ‖(-1 : ℂ) ^ j * (j.factorial : ℂ) / (s - 1) ^ (j + 1)‖ ≤ j.factorial := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast]
    exact div_le_self (by positivity) (one_le_pow₀ hs1')
  have hj' : j ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  calc ‖iteratedDeriv j riemannZeta s‖
      ≤ ‖(-1 : ℂ) ^ j * (j.factorial : ℂ) / (s - 1) ^ (j + 1)‖ + Cz j * L ^ (j + 1) := by
        have := norm_le_insert' (iteratedDeriv j riemannZeta s)
          ((-1 : ℂ) ^ j * (j.factorial : ℂ) / (s - 1) ^ (j + 1))
        linarith
    _ ≤ ((j.factorial : ℝ) + Cz j) * L ^ (k + 2) := by
        have h1 : 1 ≤ L ^ (k + 2) := one_le_pow₀ hL
        have h2 : L ^ (j + 1) ≤ L ^ (k + 2) := pow_le_pow_right₀ hL (by omega)
        have := hCz j
        nlinarith
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun j => ((j.factorial : ℝ) + Cz j))
          (fun i _ => by have := hCz i; positivity) hj'

/-- Derivatives of `-ζ'/ζ - ζ` for `|Im s| ≥ 1`. -/
private lemma bound_large_im (k : ℕ) : ∃ C : ℝ, ∃ K : ℕ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖iteratedDeriv k (fun z => -(deriv riemannZeta z / riemannZeta z) - riemannZeta z) s‖ ≤
        C * Real.log (|s.im| + 3) ^ K := by
  obtain ⟨CL, hCL, hlog⟩ := exists_norm_iteratedDeriv_logDeriv_le k
  obtain ⟨D, hD, hzeta⟩ := exists_norm_iteratedDeriv_riemannZeta_le k
  obtain ⟨c, K₀, hc, hlow⟩ := exists_le_norm_riemannZeta
  set N₀ := ⌈|K₀|⌉₊
  refine ⟨CL * (D / c) ^ (k + 1) + D, (k + 2 + N₀) * (k + 1), by positivity, ?_⟩
  intro s hs1 hs2 him
  set L := Real.log (|s.im| + 3)
  have hL : 1 ≤ L := one_le_log_abs_add_three _
  have hU : s ∈ {z : ℂ | 1 < z.re} := hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs1.le
  have hζpos : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr hζ
  -- the lower bound, with a natural exponent
  have hlow' : c ≤ L ^ N₀ * ‖riemannZeta s‖ := by
    refine (hlow s hs1 hs2 him).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL ((le_abs_self _).trans (Nat.le_ceil _))
  have hinv : ‖riemannZeta s‖⁻¹ ≤ L ^ N₀ / c := by
    rw [inv_le_comm₀ hζpos (by positivity), inv_div, div_le_iff₀ (by positivity)]
    linarith
  -- the derivative of the logarithmic derivative
  have h1 := hlog riemannZeta _ s _ isOpen_one_lt_re differentiableOn_riemannZeta hU hζ
    (hzeta s hs1 hs2 him)
  -- splitting the derivative
  have hdiff : DifferentiableOn ℂ (fun z => deriv riemannZeta z / riemannZeta z)
      {z : ℂ | 1 < z.re} :=
    (differentiableOn_riemannZeta.deriv isOpen_one_lt_re).div differentiableOn_riemannZeta
      fun z hz => riemannZeta_ne_zero_of_one_le_re (le_of_lt hz)
  have hcd1 : ContDiffAt ℂ k (-fun z => deriv riemannZeta z / riemannZeta z) s :=
    ((hdiff.contDiffOn isOpen_one_lt_re).contDiffAt (isOpen_one_lt_re.mem_nhds hU)).neg
  have hcd2 : ContDiffAt ℂ k riemannZeta s :=
    (differentiableOn_riemannZeta.contDiffOn isOpen_one_lt_re).contDiffAt
      (isOpen_one_lt_re.mem_nhds hU)
  have hsplit : iteratedDeriv k
      (fun z => -(deriv riemannZeta z / riemannZeta z) - riemannZeta z) s =
      -iteratedDeriv k (fun z => deriv riemannZeta z / riemannZeta z) s -
        iteratedDeriv k riemannZeta s := by
    rw [show (fun z => -(deriv riemannZeta z / riemannZeta z) - riemannZeta z) =
      (-fun z => deriv riemannZeta z / riemannZeta z) - riemannZeta from rfl,
      iteratedDeriv_sub hcd1 hcd2, iteratedDeriv_neg]
  have hK1 : L ^ (k + 2) ≤ L ^ ((k + 2 + N₀) * (k + 1)) :=
    pow_le_pow_right₀ hL (by nlinarith)
  have h2 : D * L ^ (k + 2) / ‖riemannZeta s‖ ≤ D / c * L ^ (k + 2 + N₀) := by
    rw [div_eq_mul_inv]
    calc D * L ^ (k + 2) * ‖riemannZeta s‖⁻¹ ≤ D * L ^ (k + 2) * (L ^ N₀ / c) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = D / c * L ^ (k + 2 + N₀) := by rw [pow_add]; ring
  have h3 : (D * L ^ (k + 2) / ‖riemannZeta s‖) ^ (k + 1) ≤
      (D / c) ^ (k + 1) * L ^ ((k + 2 + N₀) * (k + 1)) := by
    calc _ ≤ (D / c * L ^ (k + 2 + N₀)) ^ (k + 1) := pow_le_pow_left₀ (by positivity) h2 _
      _ = _ := by rw [mul_pow, pow_mul]
  rw [hsplit]
  calc ‖-iteratedDeriv k (fun z => deriv riemannZeta z / riemannZeta z) s -
        iteratedDeriv k riemannZeta s‖
      ≤ ‖iteratedDeriv k (fun z => deriv riemannZeta z / riemannZeta z) s‖ +
          ‖iteratedDeriv k riemannZeta s‖ := by
        simpa using norm_sub_le
          (-iteratedDeriv k (fun z => deriv riemannZeta z / riemannZeta z) s)
          (iteratedDeriv k riemannZeta s)
    _ ≤ CL * ((D / c) ^ (k + 1) * L ^ ((k + 2 + N₀) * (k + 1))) + D * L ^ (k + 2) :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hCL.le))
          (hzeta s hs1 hs2 him k (by omega))
    _ ≤ _ := by nlinarith

/-- `Z(s) = (s - 1) ζ(s)`, extended by `Z(1) = 1`: its value at `1`. -/
private lemma LFunctionTrivChar₁_one_apply_one : LFunctionTrivChar₁ 1 1 = 1 := by
  simp [Function.update_self]

private lemma LFunctionTrivChar₁_one_apply_of_ne {z : ℂ} (hz : z ≠ 1) :
    LFunctionTrivChar₁ 1 z = (z - 1) * riemannZeta z := by
  simp [LFunctionTrivChar₁, hz]

private lemma LFunctionTrivChar₁_one_ne_zero {z : ℂ} (hz : 1 ≤ z.re) :
    LFunctionTrivChar₁ 1 z ≠ 0 := by
  rcases eq_or_ne z 1 with rfl | h
  · exact LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [LFunctionTrivChar₁_one_apply_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hz)

/-- The holomorphic continuation of `-ζ'/ζ - ζ` across `s = 1`. -/
private lemma eq_continuation {z : ℂ} (hz : 1 < z.re) :
    -(deriv riemannZeta z / riemannZeta z) - riemannZeta z =
      -(deriv (LFunctionTrivChar₁ 1) z / LFunctionTrivChar₁ 1 z) -
        dslope (LFunctionTrivChar₁ 1) 1 z := by
  have h1 : z ≠ 1 := fun h => by simp [h] at hz
  have h1' : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hζ := riemannZeta_ne_zero_of_one_le_re hz.le
  rw [dslope_of_ne _ h1, slope_def_field, deriv_LFunctionTrivChar₁_apply_of_ne_one 1 h1,
    LFunctionTrivChar₁_one_apply_of_ne h1, LFunctionTrivChar₁_one_apply_one]
  simp only [LFunctionTrivChar, LFunction_modOne_eq]
  field_simp
  ring

/-- Derivatives of `-ζ'/ζ - ζ` for `|Im s| ≤ 1`. -/
private lemma bound_small_im (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 1 →
      ‖iteratedDeriv k (fun z => -(deriv riemannZeta z / riemannZeta z) - riemannZeta z) s‖ ≤
        B := by
  set Z := LFunctionTrivChar₁ 1
  set Φ : ℂ → ℂ := fun z => -(deriv Z z / Z z) - dslope Z 1 z
  have hZ : Differentiable ℂ Z := differentiable_LFunctionTrivChar₁ 1
  set V := {z : ℂ | Z z ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun hZ.continuous continuous_const
  have hΦ : DifferentiableOn ℂ Φ V := by
    have hd : DifferentiableOn ℂ (deriv Z) V :=
      (hZ.differentiableOn.deriv isOpen_univ).mono (Set.subset_univ _)
    have hs : DifferentiableOn ℂ (dslope Z 1) V :=
      (((differentiableOn_dslope Filter.univ_mem).mpr hZ.differentiableOn).mono
        (Set.subset_univ _))
    exact ((hd.div hZ.differentiableOn fun z hz => hz).neg).sub hs
  set R := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1}
  have hRV : R ⊆ V := fun z hz => LFunctionTrivChar₁_one_ne_zero hz.1
  have hR : IsCompact R := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_re).inter
        ((isClosed_le continuous_re continuous_const).inter
          (isClosed_le (continuous_abs.comp continuous_im) continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h1, h2, h3⟩ := hz
      have h4 := Complex.norm_le_abs_re_add_abs_im z
      have h5 : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
      linarith
  obtain ⟨B, hB⟩ := hR.exists_bound_of_continuousOn
    ((differentiableOn_iteratedDeriv hV hΦ k).continuousOn.mono hRV)
  refine ⟨max B 0, le_max_right _ _, fun s hs1 hs2 him => ?_⟩
  have heq : iteratedDeriv k
      (fun z => -(deriv riemannZeta z / riemannZeta z) - riemannZeta z) s =
      iteratedDeriv k Φ s :=
    EventuallyEq.iteratedDeriv_eq k <|
      eventually_of_mem (isOpen_one_lt_re.mem_nhds hs1) fun _ hz => eq_continuation hz
  rw [heq]
  exact (hB s ⟨hs1.le, hs2, him⟩).trans (le_max_left _ _)

/-- **Derivatives of $-\zeta'/\zeta - \zeta$ right of `Re s = 1`.** For every $k \ge 0$ there are
$C > 0$ and $K$ such that the Dirichlet series $F(s) = \sum_n (\Lambda(n) - 1) n^{-s}$ satisfies
$|F^{(k)}(s)| \le C \log(|\operatorname{Im} s| + 3)^K$ for $1 < \operatorname{Re} s \le 2$.

Source: derived here, from `exists_norm_iteratedDeriv_logDeriv_le`, the partial-summation bounds
`exists_norm_iteratedDeriv_LFunction_le` and the lower bound `exists_le_norm_riemannZeta`, which
uses the inequality $3 + 4\cos\theta + \cos 2\theta \ge 0$ as in
[H. Davenport, *Multiplicative Number Theory* (Chapter 13)][davenport1980multiplicative], for
$|\operatorname{Im} s| \ge 1$; for $|\operatorname{Im} s| \le 1$, from the holomorphic continuation
of $F$ across $s = 1$. -/
theorem exists_norm_iteratedDeriv_LSeries_vonMangoldt_sub_one_le (k : ℕ) : ∃ C K : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖iteratedDeriv k (LSeries (fun n => (Λ n : ℂ) - 1)) s‖ ≤ C * Real.log (|s.im| + 3) ^ K := by
  obtain ⟨C, K, hC, ha⟩ := bound_large_im k
  obtain ⟨B, hB, hb⟩ := bound_small_im k
  refine ⟨C + B, K, by positivity, fun s hs1 hs2 => ?_⟩
  have hL : 1 ≤ Real.log (|s.im| + 3) ^ K := one_le_pow₀ (one_le_log_abs_add_three _)
  rw [Real.rpow_natCast, iteratedDeriv_LSeries_eq k hs1]
  rcases le_total 1 |s.im| with h | h
  · exact (ha s hs1 hs2 h).trans (by nlinarith)
  · exact (hb s hs1 hs2 h).trans (by nlinarith)

end MathlibExt.NumberTheory.SiegelWalfisz
