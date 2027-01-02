/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.Bernstein
public import MathlibExt.Probability.Concentration.NonnegativeLowerTail
public import MathlibExt.Probability.Martingale.ExpPartialSum

/-!
# Bernstein's inequality in the sub-gamma form, its maximal forms, and the deterministic step

The empirical Bernstein bound rests on three tail bounds that hold for all times up to $n$ at once.
For independent centered variables bounded by $M$ with total second moment at most $V$, some partial
sum reaches $\sqrt{2Vx} + Mx/3$ with probability at most $e^{-x}$. For independent nonnegative
variables, some partial sum falls $\sqrt{2Vx}$ below its mean with probability at most $e^{-x}$. A
deterministic step then turns the bounds into the empirical one.

* `subGamma_exponent`, `mgf_sum_le_of_bounded`: the Chernoff exponent and the moment-generating
  function.
* `measureReal_exists_sqrt_add_le_sum_le`, `measureReal_exists_sum_le_sub_le_of_nonneg`: the maximal
  forms.
* `abs_sub_le_of_bernstein_bounds`: the deterministic step that turns the three bounds into the
  empirical bound.

The bound for one variable is `mgf_le_of_bounded` of `Bernstein` and, for the lower tail,
`mgf_neg_le_of_nonneg` of `NonnegativeLowerTail`; the maximal forms apply
`Submartingale.measure_le_sup'_le` to the submartingale of `submartingale_exp_mul_sum_of_iIndepFun`.

## References

* J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using variance
  estimates in multi-armed bandits*, Theoretical Computer Science 410(19), 2009, Lemma 5 and Section
  A.3.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Bernstein's inequality in the sub-gamma form -/

/-- **For $V > 0$, $M \ge 0$ and $x \ge 0$, the rate $\lambda = a / (1 + M a / 3)$ with
$a = \sqrt{2x / V}$ makes the Chernoff exponent of the threshold $\sqrt{2Vx} + Mx/3$ equal to
$-x$:**
$$
-\lambda \bigl(\sqrt{2Vx} + Mx/3\bigr) + \frac{\lambda^2 V}{2 (1 - \lambda M / 3)} = -x.
$$

Source: derived here. -/
theorem subGamma_exponent {V M x : ℝ} (hV : 0 < V) (hM : 0 ≤ M) (hx : 0 ≤ x) :
    -(sqrt (2 * x / V) / (1 + M / 3 * sqrt (2 * x / V))) * (sqrt (2 * V * x) + M * x / 3) +
      (sqrt (2 * x / V) / (1 + M / 3 * sqrt (2 * x / V))) ^ 2 * V / 2 /
        (1 - sqrt (2 * x / V) / (1 + M / 3 * sqrt (2 * x / V)) * M / 3) = -x := by
  set a := sqrt (2 * x / V) with ha
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * x / V := sq_sqrt (by positivity)
  have hVa : sqrt (2 * V * x) = V * a := by
    have e : 2 * V * x = V ^ 2 * (2 * x / V) := by field_simp
    rw [e, sqrt_mul (sq_nonneg V), sqrt_sq hV.le]
  have hd : 0 < 1 + M / 3 * a := by positivity
  have hden : 1 - a / (1 + M / 3 * a) * M / 3 = 1 / (1 + M / 3 * a) := by
    field_simp
    ring
  rw [hVa, hden]
  field_simp
  have hx' : x = a ^ 2 * V / 2 := by rw [ha2]; field_simp
  rw [hx']
  ring

/-- **For independent measurable random variables $Y_i$ under a probability measure, centered, with
$|Y_i| \le M$ almost surely, $M > 0$, $0 \le \lambda$ with $\lambda M < 3$, and a finite set $s$ of
indices with $\sum_{i \in s} \mathbb E[Y_i^2] \le V$, the moment-generating function of the sum is
at most $\exp(\lambda^2 V / (2 (1 - \lambda M / 3)))$:**
$$
\mathbb E\bigl[e^{\lambda \sum_{i \in s} Y_i}\bigr] \le
\exp\Bigl(\frac{\lambda^2 V}{2 (1 - \lambda M / 3)}\Bigr).
$$

Source: derived here, from the bound for one variable. -/
theorem mgf_sum_le_of_bounded [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    (hYm : ∀ i, Measurable (Y i)) {M V l : ℝ} (hM : 0 < M) (hl : 0 ≤ l) (hlM : l * M < 3)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ M) (s : Finset ι)
    (hvar : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P ≤ V) :
    mgf (∑ i ∈ s, Y i) P l ≤ exp (l ^ 2 * V / 2 / (1 - l * M / 3)) := by
  rw [hind.mgf_sum hYm s]
  have hden : 0 < 1 - l * M / 3 := by linarith
  calc ∏ i ∈ s, mgf (Y i) P l
      ≤ ∏ i ∈ s, exp (l ^ 2 * (∫ ω, Y i ω ^ 2 ∂P) / 2 / (1 - l * M / 3)) :=
        Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ =>
          mgf_le_of_bounded hM hl hlM (hYm i) (hmean i) (hbdd i)
    _ = exp (l ^ 2 / 2 / (1 - l * M / 3) * ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P) := by
        rw [← exp_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        ring
    _ ≤ exp (l ^ 2 * V / 2 / (1 - l * M / 3)) := by
        rw [exp_le_exp]
        calc l ^ 2 / 2 / (1 - l * M / 3) * ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P
            ≤ l ^ 2 / 2 / (1 - l * M / 3) * V :=
              mul_le_mul_of_nonneg_left hvar (by positivity)
          _ = l ^ 2 * V / 2 / (1 - l * M / 3) := by ring

/-! ### Maximal forms -/

/-- **Maximal Bernstein inequality. For a sequence of independent measurable random variables $Y_i$
under a probability measure, centered, with $|Y_i| \le M$ almost surely, $M > 0$, $n \in \mathbb N$
with $\sum_{i < n} \mathbb E[Y_i^2] \le V$, $V > 0$, and $x \ge 0$, some partial sum
$\sum_{i < k} Y_i$ with $k \le n$ reaches $\sqrt{2Vx} + Mx/3$ with probability at most $e^{-x}$:**
$$
\Pr\Bigl(\exists k \le n,\ \sqrt{2Vx} + \frac{Mx}{3} \le \sum_{i < k} Y_i\Bigr) \le e^{-x}.
$$

Source: J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits*, Theoretical Computer Science 410(19), 2009, Lemma 5 and
Section A.3, in substance; derived here from Doob's maximal inequality for the exponential
submartingale of the partial sums. -/
theorem measureReal_exists_sqrt_add_le_sum_le [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y P) (hYm : ∀ i, Measurable (Y i)) {M V x : ℝ} (hM : 0 < M) (hV : 0 < V)
    (hx : 0 ≤ x) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ M) (n : ℕ)
    (hvar : ∑ i ∈ range n, ∫ ω, Y i ω ^ 2 ∂P ≤ V) :
    P.real {ω | ∃ k ≤ n, sqrt (2 * V * x) + M * x / 3 ≤ ∑ i ∈ range k, Y i ω} ≤ exp (-x) := by
  rcases hx.eq_or_lt with rfl | hx0
  · rw [neg_zero, exp_zero]
    exact measureReal_le_one
  set ε := sqrt (2 * V * x) + M * x / 3 with hε
  have hε0 : 0 < ε := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | ∃ k ≤ 0, ε ≤ ∑ i ∈ range k, Y i ω} = ∅ := by
      ext ω
      simp only [nonpos_iff_eq_zero, exists_eq_left, range_zero, sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hε0
    rw [hempty, measureReal_empty]
    exact (exp_pos _).le
  set a := sqrt (2 * x / V) with ha
  set l := a / (1 + M / 3 * a) with hl
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have hd : 0 < 1 + M / 3 * a := by positivity
  have hl0 : 0 ≤ l := div_nonneg ha0 hd.le
  have hlM : l * M < 3 := by
    rw [hl, div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith
  set Mt : ℕ → Ω → ℝ := fun i ω ↦ exp (l * ∑ j ∈ range (i + 1), Y j ω)
  have hexpi : ∀ j, Integrable (fun ω => exp (l * Y j ω)) P := fun j =>
    integrable_exp_mul_of_bounded hl0 (hYm j) (hbdd j)
  have hint : ∀ s : Finset ℕ, Integrable (fun ω => exp (l * ∑ j ∈ s, Y j ω)) P := fun s => by
    simpa [Finset.sum_apply] using hind.integrable_exp_mul_sum hYm fun j _ => hexpi j
  have hlower : ∀ j, 1 ≤ ∫ ω, exp (l * Y j ω) ∂P := fun j => by
    have hY1 : Integrable (Y j) P := Integrable.of_bound (hYm j).aestronglyMeasurable M
      ((hbdd j).mono fun ω h => by rwa [Real.norm_eq_abs])
    calc (1 : ℝ) = ∫ ω, (1 + l * Y j ω) ∂P := by
          rw [integral_add (integrable_const 1) (hY1.const_mul l), integral_const_mul, hmean j]
          simp
      _ ≤ ∫ ω, exp (l * Y j ω) ∂P :=
          integral_mono ((integrable_const 1).add (hY1.const_mul l)) (hexpi j) fun ω ↦ by
            simpa [add_comm] using add_one_le_exp (l * Y j ω)
  have hsub : Submartingale Mt (Filtration.natural Y fun j ↦ (hYm j).stronglyMeasurable) P :=
    submartingale_exp_mul_sum_of_iIndepFun (fun j ↦ (hYm j).stronglyMeasurable) hind
      (fun i ↦ hint _) hlower
  have hB : ∫ ω, Mt (n - 1) ω ∂P ≤ exp (l ^ 2 * V / 2 / (1 - l * M / 3)) := by
    have h := mgf_sum_le_of_bounded hind hYm hM hl0 hlM hmean hbdd (range n) hvar
    change ∫ ω, exp (l * ∑ j ∈ range (n - 1 + 1), Y j ω) ∂P ≤ _
    rw [Nat.sub_add_cancel hn]
    simpa [mgf, Finset.sum_apply] using h
  let e : ℝ≥0 := ⟨exp (l * ε), (exp_pos _).le⟩
  have he : e ≠ 0 := fun h0 ↦ (exp_pos (l * ε)).ne' (congrArg Subtype.val h0)
  have hmax := hsub.measure_le_sup'_le (fun i ω ↦ (exp_pos _).le) he (n - 1) hB
  have hsubset : {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ range k, Y i ω} ⊆
      {ω | (e : ℝ) ≤ (range (n - 1 + 1)).sup' nonempty_range_add_one fun k ↦ Mt k ω} := by
    rintro ω ⟨k, hk, hεk⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := by
      rcases k with _ | i
      · simp only [range_zero, sum_empty] at hεk
        linarith
      · exact ⟨i, rfl⟩
    have hi : i ∈ range (n - 1 + 1) := by
      rw [Nat.sub_add_cancel hn, mem_range]
      omega
    exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hεk hl0))
      (le_sup' (fun k ↦ Mt k ω) hi)
  calc P.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ range k, Y i ω}
      ≤ (ENNReal.ofReal (exp (l ^ 2 * V / 2 / (1 - l * M / 3))) / e).toReal := by
        refine ENNReal.toReal_mono ?_ ((measure_mono hsubset).trans hmax)
        exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by exact_mod_cast he)
    _ = exp (l ^ 2 * V / 2 / (1 - l * M / 3)) / exp (l * ε) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (exp_pos _).le]
        rfl
    _ = exp (-x) := by
        rw [← exp_sub]
        congr 1
        have := subGamma_exponent hV hM.le hx
        rw [← ha, ← hl, ← hε] at this
        linarith

/-- **Maximal lower tail of sums of nonnegative variables. For a sequence of independent measurable
random variables $Z_i \ge 0$ almost surely with finite second moments under a probability measure,
$n \in \mathbb N$ with $\sum_{i < n} \mathbb E[Z_i^2] \le V$, $V > 0$, and $x \ge 0$, some partial
sum $\sum_{i < k} Z_i$ with $k \le n$ is at most $\sum_{i < k} \mathbb E[Z_i] - \sqrt{2Vx}$ with
probability at most $e^{-x}$:**
$$
\Pr\Bigl(\exists k \le n,\ \sum_{i < k} Z_i \le \sum_{i < k} \mathbb E[Z_i] - \sqrt{2Vx}\Bigr)
\le e^{-x}.
$$
No upper bound on the variables is needed.

Source: J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits*, Theoretical Computer Science 410(19), 2009, Lemma 5 and
Section A.3, in substance, for the second-moment bound; derived here from Doob's maximal inequality.
-/
theorem measureReal_exists_sum_le_sub_le_of_nonneg [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i)) (hZ0 : ∀ i, 0 ≤ᵐ[P] Z i)
    (hZ2 : ∀ i, MemLp (Z i) 2 P) {V x : ℝ} (hV : 0 < V) (hx : 0 ≤ x) (n : ℕ)
    (hvar : ∑ i ∈ range n, ∫ ω, Z i ω ^ 2 ∂P ≤ V) :
    P.real {ω | ∃ k ≤ n, ∑ i ∈ range k, Z i ω ≤ ∑ i ∈ range k, ∫ ω', Z i ω' ∂P -
      sqrt (2 * V * x)} ≤ exp (-x) := by
  rcases hx.eq_or_lt with rfl | hx0
  · rw [neg_zero, exp_zero]
    exact measureReal_le_one
  set W : ℕ → Ω → ℝ := fun j ω => (∫ ω', Z j ω' ∂P) - Z j ω
  have hWm : ∀ j, Measurable (W j) := fun j => measurable_const.sub (hZm j)
  have hWind : iIndepFun W P :=
    hind.comp (fun j y => (∫ ω', Z j ω' ∂P) - y) fun j => measurable_const.sub measurable_id
  set τ := sqrt (2 * V * x)
  have hτ0 : 0 < τ := sqrt_pos.2 (by positivity)
  have hset : {ω | ∃ k ≤ n, ∑ i ∈ range k, Z i ω ≤ ∑ i ∈ range k, ∫ ω', Z i ω' ∂P - τ} =
      {ω | ∃ k ≤ n, τ ≤ ∑ i ∈ range k, W i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, W, sum_sub_distrib]
    constructor <;> rintro ⟨k, hk, h⟩ <;> exact ⟨k, hk, by linarith⟩
  rw [hset]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | ∃ k ≤ 0, τ ≤ ∑ i ∈ range k, W i ω} = ∅ := by
      ext ω
      simp only [nonpos_iff_eq_zero, exists_eq_left, range_zero, sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hτ0
    rw [hempty, measureReal_empty]
    exact (exp_pos _).le
  set l := sqrt (2 * x / V)
  have hl0 : 0 ≤ l := sqrt_nonneg _
  have hexpi : ∀ j, Integrable (fun ω => exp (l * W j ω)) P := fun j => by
    refine Integrable.of_bound (by fun_prop) (exp (l * ∫ ω', Z j ω' ∂P)) ?_
    filter_upwards [hZ0 j] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    have : (0 : ℝ) ≤ Z j ω := hω
    nlinarith
  have hint : ∀ s : Finset ℕ, Integrable (fun ω => exp (l * ∑ j ∈ s, W j ω)) P := fun s => by
    simpa [Finset.sum_apply] using hWind.integrable_exp_mul_sum hWm fun j _ => hexpi j
  have hmgf : ∀ j, mgf (W j) P l ≤ exp (l ^ 2 * (∫ ω, Z j ω ^ 2 ∂P) / 2) := fun j => by
    have h := mgf_neg_le_of_nonneg (hZ0 j) (hZ2 j) hl0
    have e : mgf (W j) P l = exp (l * ∫ ω', Z j ω' ∂P) * mgf (Z j) P (-l) := by
      rw [mgf, mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [W, ← exp_add]
      ring_nf
    rw [e]
    calc exp (l * ∫ ω', Z j ω' ∂P) * mgf (Z j) P (-l)
        ≤ exp (l * ∫ ω', Z j ω' ∂P) * exp (-l * P[Z j] + l ^ 2 * P[fun ω ↦ Z j ω ^ 2] / 2) :=
          mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = exp (l ^ 2 * (∫ ω, Z j ω ^ 2 ∂P) / 2) := by
          rw [← exp_add]
          congr 1
          ring
  have hlower : ∀ j, 1 ≤ ∫ ω, exp (l * W j ω) ∂P := fun j => by
    have hW1 : Integrable (W j) P := (integrable_const _).sub ((hZ2 j).integrable one_le_two)
    have hW0 : ∫ ω, W j ω ∂P = 0 := by
      rw [integral_sub (integrable_const _) ((hZ2 j).integrable one_le_two)]
      simp
    calc (1 : ℝ) = ∫ ω, (1 + l * W j ω) ∂P := by
          rw [integral_add (integrable_const 1) (hW1.const_mul l), integral_const_mul, hW0]
          simp
      _ ≤ ∫ ω, exp (l * W j ω) ∂P :=
          integral_mono ((integrable_const 1).add (hW1.const_mul l)) (hexpi j) fun ω ↦ by
            simpa [add_comm] using add_one_le_exp (l * W j ω)
  set Mt : ℕ → Ω → ℝ := fun i ω ↦ exp (l * ∑ j ∈ range (i + 1), W j ω)
  have hsub : Submartingale Mt (Filtration.natural W fun j ↦ (hWm j).stronglyMeasurable) P :=
    submartingale_exp_mul_sum_of_iIndepFun (fun j ↦ (hWm j).stronglyMeasurable) hWind
      (fun i ↦ hint _) hlower
  have hB : ∫ ω, Mt (n - 1) ω ∂P ≤ exp (l ^ 2 * V / 2) := by
    change ∫ ω, exp (l * ∑ j ∈ range (n - 1 + 1), W j ω) ∂P ≤ _
    rw [Nat.sub_add_cancel hn]
    have h := hWind.mgf_sum hWm (range n) (t := l)
    simp only [mgf, Finset.sum_apply] at h
    rw [h]
    calc ∏ j ∈ range n, mgf (W j) P l ≤ ∏ j ∈ range n, exp (l ^ 2 * (∫ ω, Z j ω ^ 2 ∂P) / 2) :=
          prod_le_prod₀ (fun j _ => mgf_nonneg) fun j _ => hmgf j
      _ = exp (l ^ 2 / 2 * ∑ j ∈ range n, ∫ ω, Z j ω ^ 2 ∂P) := by
          rw [← exp_sum, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          ring
      _ ≤ exp (l ^ 2 * V / 2) := by
          rw [exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ l ^ 2 / 2)]
  let e : ℝ≥0 := ⟨exp (l * τ), (exp_pos _).le⟩
  have he : e ≠ 0 := fun h0 ↦ (exp_pos (l * τ)).ne' (congrArg Subtype.val h0)
  have hmax := hsub.measure_le_sup'_le (fun i ω ↦ (exp_pos _).le) he (n - 1) hB
  have hsubset : {ω | ∃ k ≤ n, τ ≤ ∑ i ∈ range k, W i ω} ⊆
      {ω | (e : ℝ) ≤ (range (n - 1 + 1)).sup' nonempty_range_add_one fun k ↦ Mt k ω} := by
    rintro ω ⟨k, hk, hτk⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := by
      rcases k with _ | i
      · simp only [range_zero, sum_empty] at hτk
        linarith
      · exact ⟨i, rfl⟩
    have hi : i ∈ range (n - 1 + 1) := by
      rw [Nat.sub_add_cancel hn, mem_range]
      omega
    exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτk hl0))
      (le_sup' (fun k ↦ Mt k ω) hi)
  calc P.real {ω | ∃ k ≤ n, τ ≤ ∑ i ∈ range k, W i ω}
      ≤ (ENNReal.ofReal (exp (l ^ 2 * V / 2)) / e).toReal := by
        refine ENNReal.toReal_mono ?_ ((measure_mono hsubset).trans hmax)
        exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by exact_mod_cast he)
    _ = exp (l ^ 2 * V / 2) / exp (l * τ) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (exp_pos _).le]
        rfl
    _ = exp (-x) := by
        rw [← exp_sub]
        congr 1
        have hl2 : l ^ 2 = 2 * x / V := sq_sqrt (by positivity)
        have hlτ : l * τ = 2 * x := by
          rw [← sqrt_mul (by positivity)]
          rw [show 2 * x / V * (2 * V * x) = (2 * x) ^ 2 by field_simp]
          exact sqrt_sq (by positivity)
        rw [hl2, hlτ]
        field_simp
        ring

/-! ### The deterministic step -/

-- the deterministic step in the variable `w = √(2x/t)`
private theorem le_of_bernstein_core {b σ D V w : ℝ} (hb : 0 < b) (hσ : 0 ≤ σ) (hσb : σ ≤ b / 2)
    (hw : 0 ≤ w) (hD0 : 0 ≤ D) (hDb : D ≤ b) (h12 : D ≤ σ * w + b * w ^ 2 / 6)
    (h3 : σ ^ 2 ≤ V + D ^ 2 + b * σ * w) :
    D ≤ Real.sqrt V * w + 3 / 2 * b * w ^ 2 := by
  have hsV := Real.sqrt_nonneg V
  by_cases hw1 : 1 ≤ 3 / 2 * w ^ 2
  · nlinarith [mul_nonneg hsV hw]
  by_cases hDs : D ≤ 3 / 2 * b * w ^ 2
  · nlinarith [mul_nonneg hsV hw]
  rw [not_le] at hw1 hDs
  -- σ w > 4/3 b w², so w > 0 and σ > 4/3 b w
  have hk : 4 / 3 * b * w ^ 2 < σ * w := by linarith
  have hwpos : 0 < w := by
    rcases hw.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  have hσk : 4 / 3 * b * w < σ := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hw38 : w < 3 / 8 := by nlinarith
  -- V ≥ (σ - 4/3 b w)²
  have hQk : 0 ≤ 4 / 9 - 9 / 4 * w ^ 2 := by nlinarith
  have hQb : 0 ≤ 5 / 6 - 73 / 36 * w - w ^ 2 / 6 - w ^ 3 / 36 := by nlinarith
  have hVge : (σ - 4 / 3 * b * w) ^ 2 ≤ V := by
    have hD2 : D ^ 2 ≤ (σ * w + b * w ^ 2 / 6) ^ 2 := pow_le_pow_left₀ hD0 h12 2
    -- the gap is `w Q(σ)` with `Q` concave and nonnegative at `4/3 b w` and at `b/2`
    have hA : 0 ≤ σ - 4 / 3 * b * w := by linarith
    have hB : 0 ≤ b / 2 - σ := by linarith
    have hC : 0 < b / 2 - 4 / 3 * b * w := by nlinarith
    have hQ : 0 ≤ -w * σ ^ 2 + (5 / 3 - w ^ 2 / 3) * b * σ - 16 / 9 * b ^ 2 * w
        - b ^ 2 * w ^ 3 / 36 := by
      refine le_of_mul_le_mul_left ?_ hC
      rw [mul_zero, show (b / 2 - 4 / 3 * b * w) * (-w * σ ^ 2 + (5 / 3 - w ^ 2 / 3) * b * σ
          - 16 / 9 * b ^ 2 * w - b ^ 2 * w ^ 3 / 36) = (b / 2 - σ) * (b ^ 2 * w * (4 / 9
          - 9 / 4 * w ^ 2)) + (σ - 4 / 3 * b * w) * (b ^ 2 * (5 / 6 - 73 / 36 * w - w ^ 2 / 6
          - w ^ 3 / 36)) + w * (σ - 4 / 3 * b * w) * (b / 2 - σ) * (b / 2 - 4 / 3 * b * w) by
        ring]
      positivity
    nlinarith [mul_nonneg hw hQ]
  have hsq : σ - 4 / 3 * b * w ≤ Real.sqrt V :=
    Real.le_sqrt_of_sq_le hVge
  nlinarith [mul_le_mul_of_nonneg_right hsq hw]

/-- **The deterministic step of the empirical Bernstein bound: for $b > 0$, $0 \le \sigma \le b/2$,
$x \ge 0$, $t > 0$ and reals $m$, $\mu$, $V$ with $|m - \mu| \le b$, if
$|m - \mu| \le \sqrt{2 \sigma^2 x / t} + bx/(3t)$ and
$\sigma^2 \le V + (m - \mu)^2 + \sqrt{2 b^2 \sigma^2 x / t}$, then
$|m - \mu| \le \sqrt{2 V x / t} + 3 b x / t$ (a negative $V$ gives the square root $0$).**

Source: J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits*, Theoretical Computer Science 410(19), 2009, Section A.3,
in substance; the constants are derived here. -/
theorem abs_sub_le_of_bernstein_bounds {b σ m μ V x t : ℝ} (hb : 0 < b) (hσ : 0 ≤ σ)
    (hσb : σ ≤ b / 2) (hx : 0 ≤ x) (ht : 0 < t) (hDb : |m - μ| ≤ b)
    (h12 : |m - μ| ≤ sqrt (2 * σ ^ 2 * x / t) + b * x / (3 * t))
    (h3 : σ ^ 2 ≤ V + (m - μ) ^ 2 + sqrt (2 * b ^ 2 * σ ^ 2 * x / t)) :
    |m - μ| ≤ sqrt (2 * V * x / t) + 3 * b * x / t := by
  set w := sqrt (2 * x / t) with hw
  have hw0 : 0 ≤ w := sqrt_nonneg _
  have hw2 : w ^ 2 = 2 * x / t := sq_sqrt (by positivity)
  have e1 : sqrt (2 * σ ^ 2 * x / t) = σ * w := by
    rw [show 2 * σ ^ 2 * x / t = σ ^ 2 * (2 * x / t) by ring, sqrt_mul (sq_nonneg σ),
      sqrt_sq hσ]
  have e2 : sqrt (2 * b ^ 2 * σ ^ 2 * x / t) = b * σ * w := by
    rw [show 2 * b ^ 2 * σ ^ 2 * x / t = (b * σ) ^ 2 * (2 * x / t) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (mul_nonneg hb.le hσ)]
  have e3 : sqrt (2 * V * x / t) = sqrt V * w := by
    rw [show 2 * V * x / t = V * (2 * x / t) by ring, sqrt_mul' _ (by positivity)]
  have e4 : b * x / (3 * t) = b * w ^ 2 / 6 := by rw [hw2]; field_simp; ring
  have e5 : 3 * b * x / t = 3 / 2 * b * w ^ 2 := by rw [hw2]; field_simp
  rw [e1, e4] at h12
  rw [e2] at h3
  rw [e3, e5]
  exact le_of_bernstein_core hb hσ hσb hw0 (abs_nonneg _) hDb h12 (by rwa [sq_abs])

end ProbabilityTheory
