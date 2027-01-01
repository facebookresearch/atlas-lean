/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The von Bahr–Esseen inequality for symmetric summands

For independent real random variables `X i` with symmetric laws (`-X i` has the law of `X i`)
and `0 < p ≤ 2`, the `p`-th absolute moment of the sum is at most the sum of the `p`-th absolute
moments: `E|∑ i, X i|^p ≤ ∑ i, E|X i|^p`. With Markov's inequality this gives the tail bound
`P(|∑ i, X i| ≥ t) ≤ t^(-p) ∑ i, E|X i|^p` for `t > 0`, which needs no variance.

## Main results

* `ProbabilityTheory.integral_abs_sum_rpow_le_of_symmetric`: the moment inequality, with the
  integrability of `|∑ i, X i|^p`, and the tail bound.

## Implementation notes

The scalar inequality `|a + b|^p + |a - b|^p ≤ 2 (|a|^p + |b|^p)` for `0 ≤ p ≤ 2` follows from the
concavity of `x ↦ x^(p/2)` on `[0, ∞)` and its subadditivity. If `S` and `Y` are independent and
`Y` is symmetric, the pairs `(S, Y)` and `(S, -Y)` have the same law, the product of the two
laws, so `E|S + Y|^p = E|S - Y|^p`, and averaging the two with the scalar inequality gives
`E|S + Y|^p ≤ E|S|^p + E|Y|^p`. Induction over the summands, with the independence of a partial
sum and a new summand, gives the moment inequality.

## References

* B. von Bahr and C.-G. Esseen, *Inequalities for the rth absolute moment of a sum of random
  variables, 1 ≤ r ≤ 2*, Annals of Mathematical Statistics 36 (1965) (not read; unverified).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

-- Clarkson's inequality for real numbers: `|a + b|^p + |a - b|^p ≤ 2 (|a|^p + |b|^p)`.
private lemma abs_add_rpow_add_abs_sub_rpow_le {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p ≤ 2 * (|a| ^ p + |b| ^ p) := by
  have hq0 : 0 ≤ p / 2 := by positivity
  have hq1 : p / 2 ≤ 1 := by linarith
  have key : ∀ x : ℝ, |x| ^ p = (x ^ 2) ^ (p / 2) := by
    intro x
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
    congr 1
    push_cast
    ring
  rw [key, key, key, key]
  have h1 : (1 / 2 : ℝ) * ((a + b) ^ 2) ^ (p / 2) + (1 / 2) * ((a - b) ^ 2) ^ (p / 2) ≤
      ((1 / 2) * (a + b) ^ 2 + (1 / 2) * (a - b) ^ 2) ^ (p / 2) := by
    have := (Real.concaveOn_rpow hq0 hq1).2 (Set.mem_Ici.2 (sq_nonneg (a + b)))
      (Set.mem_Ici.2 (sq_nonneg (a - b))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [smul_eq_mul] using this
  have h2 : (1 / 2 : ℝ) * (a + b) ^ 2 + (1 / 2) * (a - b) ^ 2 = a ^ 2 + b ^ 2 := by ring
  have h3 : (a ^ 2 + b ^ 2) ^ (p / 2) ≤ (a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2) :=
    Real.rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg b) hq0 hq1
  rw [h2] at h1
  linarith

-- One step: `E|S + Y|^p ≤ E|S|^p + E|Y|^p` for independent `S`, `Y` with `Y` symmetric.
private lemma integral_abs_add_rpow_le [IsFiniteMeasure μ] {S Y : Ω → ℝ} (hS : Measurable S)
    (hY : Measurable Y) (hindep : IndepFun S Y μ)
    (hsymm : (μ.map Y).map (fun x ↦ -x) = μ.map Y) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hSi : Integrable (fun ω ↦ |S ω| ^ p) μ) (hYi : Integrable (fun ω ↦ |Y ω| ^ p) μ) :
    Integrable (fun ω ↦ |S ω + Y ω| ^ p) μ ∧
      ∫ ω, |S ω + Y ω| ^ p ∂μ ≤ ∫ ω, |S ω| ^ p ∂μ + ∫ ω, |Y ω| ^ p ∂μ := by
  have hg : Continuous fun x : ℝ ↦ |x| ^ p :=
    (Real.continuous_rpow_const hp0.le).comp continuous_abs
  have hbound : ∀ ω, |S ω + Y ω| ^ p + |S ω - Y ω| ^ p ≤ 2 * (|S ω| ^ p + |Y ω| ^ p) :=
    fun ω ↦ abs_add_rpow_add_abs_sub_rpow_le hp0.le hp2 _ _
  have hdom : Integrable (fun ω ↦ 2 * (|S ω| ^ p + |Y ω| ^ p)) μ := (hSi.add hYi).const_mul 2
  have hplus : Integrable (fun ω ↦ |S ω + Y ω| ^ p) μ := by
    refine hdom.mono' (hg.measurable.comp (hS.add hY)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 0 ≤ |S ω - Y ω| ^ p := by positivity
    linarith [hbound ω]
  have hminus : Integrable (fun ω ↦ |S ω - Y ω| ^ p) μ := by
    refine hdom.mono' (hg.measurable.comp (hS.sub hY)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 0 ≤ |S ω + Y ω| ^ p := by positivity
    linarith [hbound ω]
  -- The pairs `(S, Y)` and `(S, -Y)` have the same law.
  have hneg : μ.map (fun ω ↦ -Y ω) = μ.map Y := by
    rw [← hsymm, Measure.map_map measurable_neg hY]
    rfl
  have hYn : Measurable fun ω ↦ -Y ω := hY.neg
  have hindep' : IndepFun S (fun ω ↦ -Y ω) μ := hindep.comp measurable_id measurable_neg
  have hmap : μ.map (fun ω ↦ (S ω, Y ω)) = μ.map (fun ω ↦ (S ω, -Y ω)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hY.aemeasurable).1 hindep,
      (indepFun_iff_map_prod_eq_prod_map_map (g := fun ω ↦ -Y ω) hS.aemeasurable
        hYn.aemeasurable).1 hindep',
      hneg]
  have hh : Continuous fun z : ℝ × ℝ ↦ |z.1 + z.2| ^ p :=
    hg.comp (continuous_fst.add continuous_snd)
  have hswap : ∫ ω, |S ω + Y ω| ^ p ∂μ = ∫ ω, |S ω - Y ω| ^ p ∂μ := by
    have h1 := integral_map (μ := μ) (hS.prodMk hY).aemeasurable hh.aestronglyMeasurable
    have h2 := integral_map (μ := μ) (φ := fun ω ↦ (S ω, -Y ω)) (hS.prodMk hYn).aemeasurable
      hh.aestronglyMeasurable
    rw [hmap] at h1
    rw [← h1, h2]
    simp only [sub_eq_add_neg]
  refine ⟨hplus, ?_⟩
  have hsum : ∫ ω, (|S ω + Y ω| ^ p + |S ω - Y ω| ^ p) ∂μ ≤
      ∫ ω, 2 * (|S ω| ^ p + |Y ω| ^ p) ∂μ := integral_mono (hplus.add hminus) hdom hbound
  rw [integral_add hplus hminus, integral_const_mul, integral_add hSi hYi, ← hswap] at hsum
  linarith

/-- **von Bahr–Esseen inequality for symmetric summands.** Let $X_i$, for $i$ in a finite set
$I$, be independent real random variables on a probability space, each with a symmetric law
($-X_i$ has the law of $X_i$), and let $0 < p \le 2$ with $\mathbb E|X_i|^p < \infty$ for every
$i$. Then $\mathbb E|\sum_i X_i|^p < \infty$,
$$\mathbb E\Big|\sum_{i \in I} X_i\Big|^p \le \sum_{i \in I} \mathbb E|X_i|^p,$$
and for every $t > 0$,
$$\mathbb P\Big(\Big|\sum_{i \in I} X_i\Big| \ge t\Big) \le
\frac{1}{t^p}\sum_{i \in I} \mathbb E|X_i|^p.$$

Source: derived here. Background: B. von Bahr and C.-G. Esseen, *Inequalities for the rth
absolute moment of a sum of random variables, 1 ≤ r ≤ 2*, Annals of Mathematical Statistics 36
(1965) (not read; unverified). -/
theorem integral_abs_sum_rpow_le_of_symmetric {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsymm : ∀ i, (μ.map (X i)).map (fun x ↦ -x) = μ.map (X i)) {p : ℝ} (hp0 : 0 < p)
    (hp2 : p ≤ 2) (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ) :
    Integrable (fun ω ↦ |∑ i, X i ω| ^ p) μ ∧
      ∫ ω, |∑ i, X i ω| ^ p ∂μ ≤ ∑ i, ∫ ω, |X i ω| ^ p ∂μ ∧
      ∀ t, 0 < t → μ.real {ω | t ≤ |∑ i, X i ω|} ≤ (∑ i, ∫ ω, |X i ω| ^ p ∂μ) / t ^ p := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  classical
  have key : ∀ s : Finset ι, Integrable (fun ω ↦ |∑ i ∈ s, X i ω| ^ p) μ ∧
      ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂μ ≤ ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hp0.ne']
    | insert j s hj ih =>
      have hindep : IndepFun (fun ω ↦ ∑ i ∈ s, X i ω) (X j) μ := by
        have h := hind.indepFun_finsetSum_of_notMem hX hj
        convert h using 1
        funext ω
        simp only [Finset.sum_apply]
      have hSm : Measurable fun ω ↦ ∑ i ∈ s, X i ω := Finset.measurable_sum s fun i _ ↦ hX i
      obtain ⟨h1, h2⟩ := integral_abs_add_rpow_le hSm (hX j) hindep (hsymm j) hp0 hp2 ih.1
        (hint j)
      have e : ∀ ω, ∑ i ∈ insert j s, X i ω = (∑ i ∈ s, X i ω) + X j ω := fun ω ↦ by
        rw [Finset.sum_insert hj, add_comm]
      simp only [e, Finset.sum_insert hj]
      exact ⟨h1, by linarith [ih.2]⟩
  obtain ⟨hI, hle⟩ := key Finset.univ
  refine ⟨hI, hle, fun t ht ↦ ?_⟩
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω ↦ by positivity) hI (t ^ p)
  have hsub : {ω | t ≤ |∑ i, X i ω|} ⊆ {ω | t ^ p ≤ |∑ i, X i ω| ^ p} := fun ω hω ↦
    Real.rpow_le_rpow ht.le hω hp0.le
  have hmono := measureReal_mono (μ := μ) hsub
  rw [le_div_iff₀ htp]
  calc μ.real {ω | t ≤ |∑ i, X i ω|} * t ^ p ≤ t ^ p * μ.real {ω | t ^ p ≤ |∑ i, X i ω| ^ p} := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hmono htp.le
    _ ≤ ∫ ω, |∑ i, X i ω| ^ p ∂μ := hm
    _ ≤ ∑ i, ∫ ω, |X i ω| ^ p ∂μ := hle

end ProbabilityTheory
