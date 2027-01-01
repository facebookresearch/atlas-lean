/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.UniformLaws
import MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Desymmetrization: the Rademacher complexity is at most twice the uniform deviation

`MathlibExt.Probability.UniformLaws` proves the symmetrization bound
`E[‖P_n - P‖_F] ≤ 2 R_n(F)` for a countable class `F` of measurable functions bounded by `b`.
This file proves the converse direction
(`rademacherComplexity_le_two_mul_integral_uniformDeviation_add`):

  `R_n(F) ≤ 2 E[‖P_n - P‖_F] + b / √n`.

The term `b / √n` comes from the uncentred definition of `R_n(F)`, which averages
`sup_f |(1/n) ∑ₖ εₖ f(xₖ)|` rather than `sup_f |(1/n) ∑ₖ εₖ (f(xₖ) - E_P[f])|`.

## Proof outline

* Centring: `|(1/n) ∑ₖ εₖ f(xₖ)| ≤ |(1/n) ∑ₖ εₖ (f(xₖ) - E_P[f])| + b |(1/n) ∑ₖ εₖ|`, and
  the average of `|(1/n) ∑ₖ εₖ|` over the `2ⁿ` sign vectors is at most `1/√n`
  (`RademacherTypeCotype.average_rademacher_norm_le` with unit coefficients).
* Ghost sample: `(1/n) ∑ₖ εₖ (f(xₖ) - E_P[f])` is the mean over an independent copy `x'` of
  `(1/n) ∑ₖ εₖ (f(xₖ) - f(x'ₖ))`.
* Sign swap (`UniformLawsWanted.measurePreserving_signSwap`): exchanging `xₖ` and `x'ₖ` for the `k`
  with `εₖ = -1` preserves the law of `(x, x')` and removes the signs.
* Triangle inequality: `sup_f |(1/n) ∑ₖ (f(xₖ) - f(x'ₖ))| ≤ ‖P_n - P‖_F (x) + ‖P_n - P‖_F (x')`.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019 (not read; unverified), as background.
-/

open MeasureTheory MathlibExt.Probability.UniformLawsWanted
  MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype

namespace MathlibExt.Probability.Desymmetrization

@[expose] public section

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {ι : Type*}

-- The mean of the signs has average absolute value at most `1/√n` over the sign vectors
-- (`average_rademacher_norm_le` with unit coefficients).
private lemma avg_abs_mean_sign_le {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ s : Fin n → Bool, |1 / (n : ℝ) * ∑ k, (if s k then (1 : ℝ) else -1)| ≤
      1 / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := average_rademacher_norm_le (𝕜 := ℝ) (E := ℝ) n fun _ => 1
  simp only [rademacherSign, smul_eq_mul, mul_one, norm_one, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.norm_eq_abs] at h
  have hsplit : ∀ s : Fin n → Bool, |1 / (n : ℝ) * ∑ k, (if s k then (1 : ℝ) else -1)| =
      1 / n * |∑ k, (if s k then (1 : ℝ) else -1)| := fun s => by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hn')]
  simp_rw [hsplit, ← Finset.mul_sum]
  calc ((2 : ℝ) ^ n)⁻¹ * (1 / n * ∑ s : Fin n → Bool, |∑ k, (if s k then (1 : ℝ) else -1)|)
      = 1 / n * (((2 : ℝ) ^ n)⁻¹ * ∑ s : Fin n → Bool, |∑ k, (if s k then (1 : ℝ) else -1)|) := by
        ring
    _ ≤ 1 / n * Real.sqrt n := by gcongr
    _ = 1 / Real.sqrt n := by
        have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
        field_simp
        rw [Real.sq_sqrt hn'.le]

/-- **Desymmetrization.** Let $P$ be a probability measure on $\mathcal{X}$, let $b \ge 0$, let
$F = \{F_i : i \in I\}$ be a countable class of measurable real functions with $|F_i| \le b$, and
let $n \ge 1$. Then the Rademacher complexity of $F$ for $n$ independent samples from $P$ is at
most twice the expected uniform deviation plus $b/\sqrt{n}$:
$$R_n(F) \le 2\, \mathbb{E}\big[\|P_n - P\|_F\big] + \frac{b}{\sqrt{n}}.$$

Source: derived here. Background: M. J. Wainwright, *High-Dimensional Statistics: A
Non-Asymptotic Viewpoint*, Cambridge University Press, 2019 (not read; unverified). -/
theorem rademacherComplexity_le_two_mul_integral_uniformDeviation_add
    (P : Measure 𝓧) [IsProbabilityMeasure P] [Countable ι] (F : ι → 𝓧 → ℝ)
    (hF : ∀ i, Measurable (F i)) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i y, |F i y| ≤ b) {n : ℕ}
    (hn : 1 ≤ n) :
    rademacherComplexity P F hn ≤
      2 * ∫ x, uniformDeviation P F hn x ∂(Measure.pi fun _ : Fin n => P) + b / Real.sqrt n := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [rademacherComplexity, uniformDeviation, Real.iSup_of_isEmpty, Finset.sum_const_zero,
      mul_zero, integral_zero, zero_add]
    positivity
  set μ := Measure.pi fun _ : Fin n => P
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hPF : ∀ i, |∫ y, F i y ∂P| ≤ b := fun i => abs_integral_le hb i
  -- `ε s k`, the signed sample suprema `S`, their centred version `C`, the ghost deviation `D`
  set ε : (Fin n → Bool) → Fin n → ℝ := fun s k => if s k then 1 else -1 with hε
  set S : (Fin n → Bool) → (Fin n → 𝓧) → ℝ :=
    fun s x => ⨆ i, |1 / (n : ℝ) * ∑ k, ε s k * F i (x k)| with hS
  set C : (Fin n → Bool) → (Fin n → 𝓧) → ℝ :=
    fun s x => ⨆ i, |1 / (n : ℝ) * ∑ k, ε s k * (F i (x k) - ∫ y, F i y ∂P)| with hC
  set D : (Fin n → 𝓧) × (Fin n → 𝓧) → ℝ :=
    fun p => ⨆ i, |1 / (n : ℝ) * ∑ k, (F i (p.1 k) - F i (p.2 k))| with hD
  set U := uniformDeviation P F hn
  have hCi : ∀ (s : Fin n → Bool) (x : Fin n → 𝓧) (i : ι),
      |1 / (n : ℝ) * ∑ k, ε s k * (F i (x k) - ∫ y, F i y ∂P)| ≤ b + b :=
    fun s x i => abs_one_div_mul_sum_le hn fun k =>
      (abs_sign_mul (s k) _).trans_le ((abs_sub _ _).trans (add_le_add (hb i _) (hPF i)))
  have hDi : ∀ (p : (Fin n → 𝓧) × (Fin n → 𝓧)) (i : ι),
      |1 / (n : ℝ) * ∑ k, (F i (p.1 k) - F i (p.2 k))| ≤ b + b := fun p i =>
    abs_one_div_mul_sum_le hn fun k => (abs_sub _ _).trans (add_le_add (hb i _) (hb i _))
  have hUi : ∀ (x : Fin n → 𝓧) (i : ι),
      |1 / (n : ℝ) * ∑ k, F i (x k) - ∫ y, F i y ∂P| ≤ b + b := fun x i =>
    abs_deviation_le hb hn x i
  -- the families `|g i|` below are bounded above, and so are their suprema
  have hbdd : ∀ {g : ι → ℝ} {B : ℝ}, (∀ i, |g i| ≤ B) → BddAbove (Set.range fun i => |g i|) :=
    fun h => bddAbove_range_of_abs_le fun i => (abs_abs _).trans_le (h i)
  have hsup : ∀ {g : ι → ℝ} {B : ℝ}, (∀ i, |g i| ≤ B) → |(⨆ i, |g i|)| ≤ B :=
    fun h => abs_ciSup_le fun i => (abs_abs _).trans_le (h i)
  have hDmeas : Measurable D := Measurable.iSup fun i => by fun_prop
  have hDint : Integrable D (μ.prod μ) := integrable_of_abs_le hDmeas fun p => hsup (hDi p)
  have hCint : ∀ s, Integrable (C s) μ := fun s =>
    integrable_of_abs_le (Measurable.iSup fun i => by fun_prop) fun x => hsup (hCi s x)
  have hUint : Integrable U μ :=
    integrable_of_abs_le (measurable_uniformDeviation hF hn) fun x => hsup (hUi x)
  -- step 1 (centring): `S s x ≤ C s x + b |(1/n) ∑ₖ εₖ|`
  have h1 : ∀ (s : Fin n → Bool) (x : Fin n → 𝓧),
      S s x ≤ C s x + b * |1 / (n : ℝ) * ∑ k, ε s k| := by
    intro s x
    refine ciSup_le fun i => ?_
    have hrw : 1 / (n : ℝ) * ∑ k, ε s k * F i (x k) =
        1 / (n : ℝ) * ∑ k, ε s k * (F i (x k) - ∫ y, F i y ∂P) +
          (∫ y, F i y ∂P) * (1 / (n : ℝ) * ∑ k, ε s k) := by
      have hsum : ∑ k, ε s k * F i (x k) =
          ∑ k, ε s k * (F i (x k) - ∫ y, F i y ∂P) + (∑ k, ε s k) * ∫ y, F i y ∂P := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      ring
    rw [hrw]
    refine (abs_add_le _ _).trans (add_le_add (le_ciSup (hbdd (hCi s x)) i) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hPF i) (abs_nonneg _)
  -- step 2 (ghost sample): `C s x ≤ E_{x'}[D (T_s (x, x'))]`
  let T : (Fin n → Bool) → (Fin n → 𝓧) × (Fin n → 𝓧) → (Fin n → 𝓧) × (Fin n → 𝓧) :=
    fun s p => ((fun k => if s k then p.1 k else p.2 k), fun k => if s k then p.2 k else p.1 k)
  have hT : ∀ s, MeasurePreserving (T s) (μ.prod μ) (μ.prod μ) := fun s =>
    measurePreserving_signSwap P s
  have hDT : ∀ (s : Fin n → Bool) (x x' : Fin n → 𝓧) (i : ι),
      1 / (n : ℝ) * ∑ k, (F i ((T s (x, x')).1 k) - F i ((T s (x, x')).2 k)) =
        1 / (n : ℝ) * ∑ k, ε s k * (F i (x k) - F i (x' k)) := by
    intro s x x' i
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : s k
    · simp [T, ε, hk]
    · simp [T, ε, hk]
  have h2 : ∀ (s : Fin n → Bool) (x : Fin n → 𝓧), C s x ≤ ∫ x', D (T s (x, x')) ∂μ := by
    intro s x
    refine ciSup_le fun i => ?_
    have hev : ∀ k, Integrable (fun x' : Fin n → 𝓧 => F i (x' k)) μ := fun k =>
      integrable_of_abs_le ((hF i).comp (measurable_pi_apply k)) fun x' => hb i (x' k)
    have hrepr : 1 / (n : ℝ) * ∑ k, ε s k * (F i (x k) - ∫ y, F i y ∂P) =
        ∫ x', 1 / (n : ℝ) * ∑ k, ε s k * (F i (x k) - F i (x' k)) ∂μ := by
      rw [integral_const_mul, integral_finsetSum (f := fun k (x' : Fin n → 𝓧) =>
        ε s k * (F i (x k) - F i (x' k))) _ fun k _ =>
        ((integrable_const _).sub (hev k)).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_sub (integrable_const _) (hev k), integral_const,
        probReal_univ, one_smul, integral_comp_eval (μ := fun _ : Fin n => P)
          (hF i).aestronglyMeasurable]
    rw [hrepr]
    refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ fun x' => ?_)
    · have hFi := hF i
      refine integrable_of_abs_le (B := b + b) (by fun_prop) fun x' => ?_
      rw [abs_abs, ← hDT s x x' i]
      exact hDi _ i
    · exact integrable_of_abs_le ((hDmeas.comp (hT s).measurable).comp measurable_prodMk_left)
        fun x' => hsup (hDi _)
    · rw [← hDT s x x' i]
      exact le_ciSup (hbdd (hDi _)) i
  -- step 3 (sign swap and Fubini): `E[C s] ≤ E[D]`
  have h3 : ∀ s, ∫ x, C s x ∂μ ≤ ∫ p, D p ∂(μ.prod μ) := by
    intro s
    have hDTint : Integrable (fun p => D (T s p)) (μ.prod μ) :=
      integrable_of_abs_le (hDmeas.comp (hT s).measurable) fun p => hsup (hDi _)
    calc ∫ x, C s x ∂μ ≤ ∫ x, ∫ x', D (T s (x, x')) ∂μ ∂μ :=
          integral_mono (hCint s) hDTint.integral_prod_left (h2 s)
      _ = ∫ p, D (T s p) ∂(μ.prod μ) := (integral_prod _ hDTint).symm
      _ = ∫ p, D p ∂(μ.prod μ) := by
          conv_rhs => rw [← (hT s).map_eq]
          exact (integral_map (hT s).measurable.aemeasurable
            (by rw [(hT s).map_eq]; exact hDmeas.aestronglyMeasurable)).symm
  -- step 4 (triangle inequality): `E[D] ≤ 2 E[U]`
  have h4 : ∫ p, D p ∂(μ.prod μ) ≤ 2 * ∫ x, U x ∂μ := by
    have hle : ∀ p : (Fin n → 𝓧) × (Fin n → 𝓧), D p ≤ U p.1 + U p.2 := by
      intro p
      refine ciSup_le fun i => ?_
      have hsplit : 1 / (n : ℝ) * ∑ k, (F i (p.1 k) - F i (p.2 k)) =
          (1 / (n : ℝ) * ∑ k, F i (p.1 k) - ∫ y, F i y ∂P) -
            (1 / (n : ℝ) * ∑ k, F i (p.2 k) - ∫ y, F i y ∂P) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsplit]
      exact (abs_sub _ _).trans (add_le_add (le_ciSup (hbdd (hUi p.1)) i)
        (le_ciSup (hbdd (hUi p.2)) i))
    calc ∫ p, D p ∂(μ.prod μ) ≤ ∫ p, (U p.1 + U p.2) ∂(μ.prod μ) :=
          integral_mono hDint ((hUint.comp_fst μ).add (hUint.comp_snd μ)) hle
      _ = 2 * ∫ x, U x ∂μ := by
          rw [integral_add (hUint.comp_fst μ) (hUint.comp_snd μ), integral_fun_fst,
            integral_fun_snd]
          simp only [probReal_univ, one_smul]
          ring
  -- assemble: average over the sign vectors
  have hSint : ∀ s, Integrable (S s) μ := fun s =>
    integrable_of_abs_le (Measurable.iSup fun i => by fun_prop) fun x => hsup fun i =>
      abs_one_div_mul_sum_le hn fun k => (abs_sign_mul (s k) _).trans_le (hb i (x k))
  have hR : rademacherComplexity P F hn = ((2 : ℝ) ^ n)⁻¹ * ∑ s, ∫ x, S s x ∂μ := by
    rw [rademacherComplexity, integral_const_mul, integral_finsetSum _ fun s _ => hSint s]
  have hcard : ((2 : ℝ) ^ n)⁻¹ * ∑ _s : Fin n → Bool, (2 * ∫ x, U x ∂μ) = 2 * ∫ x, U x ∂μ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hR]
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ s, ∫ x, S s x ∂μ
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ s : Fin n → Bool,
          (2 * ∫ x, U x ∂μ + b * |1 / (n : ℝ) * ∑ k, ε s k|) := by
        gcongr with s
        calc ∫ x, S s x ∂μ ≤ ∫ x, (C s x + b * |1 / (n : ℝ) * ∑ k, ε s k|) ∂μ :=
              integral_mono (hSint s) ((hCint s).add (integrable_const _)) (h1 s)
          _ = ∫ x, C s x ∂μ + b * |1 / (n : ℝ) * ∑ k, ε s k| := by
              rw [integral_add (hCint s) (integrable_const _), integral_const, probReal_univ,
                one_smul]
          _ ≤ 2 * ∫ x, U x ∂μ + b * |1 / (n : ℝ) * ∑ k, ε s k| := by
              linarith [h3 s, h4]
    _ = 2 * ∫ x, U x ∂μ +
          b * (((2 : ℝ) ^ n)⁻¹ * ∑ s : Fin n → Bool, |1 / (n : ℝ) * ∑ k, ε s k|) := by
        rw [Finset.sum_add_distrib, mul_add, hcard, ← Finset.mul_sum]
        ring
    _ ≤ 2 * ∫ x, U x ∂μ + b * (1 / Real.sqrt n) := by
        gcongr
        exact avg_abs_mean_sign_le hn
    _ = 2 * ∫ x, U x ∂μ + b / Real.sqrt n := by ring

end

end MathlibExt.Probability.Desymmetrization
