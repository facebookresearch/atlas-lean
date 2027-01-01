/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of continuously differentiable functions in the C¹ norm

A sequence that is Cauchy for the sum of the uniform norms of the function and of its derivative
converges uniformly, and so do the derivatives. The limit of the derivatives is continuous, the
fundamental theorem of calculus passes to the limit, and the limit function is continuously
differentiable with derivative the limit of the derivatives.
-/

public section

open Filter Set Topology MeasureTheory intervalIntegral

namespace Real

private theorem hasDerivAt_of_contDiffOn {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt f (derivWithin f (Icc a b) t) t :=
  ((hf.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- **Cauchy sequences in the C¹ norm converge to a continuously differentiable function.** Let
$a, b$ be real and let $f_n:[a,b]\to\mathbb R$ be continuously differentiable, with one-sided
derivatives at the endpoints. Suppose that for every $\varepsilon>0$ there is $M$ such that
$|f_n(a)-f_k(a)|<\varepsilon$, and $|f_n'(x)-f_k'(x)|<\varepsilon$ for all $x\in[a,b]$, whenever
$n,k\ge M$. Then there is a continuously differentiable $f:[a,b]\to\mathbb R$ such that
$f_n\to f$ and $f_n'\to f'$ uniformly on $[a,b]$.

The values need to be Cauchy only at the left endpoint, and no order of $a$ and $b$ is assumed
(for $b\le a$ the interval is empty or a single point).

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/realanal.pdf), Exercise
6.2.7, p. 243, asks for uniform convergence to a continuously differentiable limit when $a<b$
under the Cauchy condition for the norm $\|g\|_{[a,b]}+\|g'\|_{[a,b]}$. That condition implies
the one here, so the exercise is a special case; the uniform convergence of $f_n'$ to $f'$ is
proved here. -/
theorem exists_contDiffOn_tendstoUniformlyOn_of_cauchy {a b : ℝ}
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, ContDiffOn ℝ 1 (f n) (Icc a b))
    (hc : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ k ≥ M, |f n a - f k a| < ε ∧ ∀ x ∈ Icc a b,
      |derivWithin (f n) (Icc a b) x - derivWithin (f k) (Icc a b) x| < ε) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc a b) ∧ TendstoUniformlyOn f F atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n ↦ derivWithin (f n) (Icc a b)) (derivWithin F (Icc a b)) atTop
        (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · -- degenerate intervals: `Icc a b` is the point `a` or empty
    rcases hba.eq_or_lt with hba | hba
    · have hs : Icc a b = {a} := by rw [hba, Icc_self]
      obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun n ↦ f n a) atTop (𝓝 L) := by
        refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
        obtain ⟨M, hM⟩ := hc ε hε
        exact ⟨M, fun n hn k hk ↦ by rw [Real.dist_eq]; exact (hM n hn k hk).1⟩
      have hna : ¬AccPt a (𝓟 {a}) := by
        rw [accPt_iff_nhds]
        intro h
        obtain ⟨y, ⟨-, hy⟩, hne⟩ := h univ univ_mem
        exact hne hy
      refine ⟨fun _ ↦ L, contDiffOn_const, ?_, ?_⟩ <;>
        rw [hs, tendstoUniformlyOn_singleton_iff_tendsto]
      · exact hL
      · simp only [derivWithin_zero_of_not_accPt hna]
        exact tendsto_const_nhds
    · have hs : Icc a b = ∅ := Icc_eq_empty_of_lt hba
      refine ⟨0, ?_, ?_, ?_⟩ <;> rw [hs]
      · exact contDiffOn_empty
      · exact tendstoUniformlyOn_empty
      · exact tendstoUniformlyOn_empty
  -- the mean value theorem recovers the uniform Cauchy bound on the values
  have hc' : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ k ≥ M, ∀ x ∈ Icc a b, |f n x - f k x| < ε ∧
      |derivWithin (f n) (Icc a b) x - derivWithin (f k) (Icc a b) x| < ε := by
    intro ε hε
    have hD : 0 < b - a + 1 := by linarith
    set δ : ℝ := min (ε / 2) (ε / (2 * (b - a + 1)))
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos hε (by linarith))
    obtain ⟨M, hM⟩ := hc δ hδpos
    refine ⟨M, fun n hn k hk x hx ↦ ?_⟩
    obtain ⟨hMa, hMd⟩ := hM n hn k hk
    have hdiff : DifferentiableOn ℝ (f n - f k) (Icc a b) :=
      ((hf n).differentiableOn one_ne_zero).sub ((hf k).differentiableOn one_ne_zero)
    have hbound : ∀ y ∈ Icc a b, ‖derivWithin (f n - f k) (Icc a b) y‖ ≤ δ := by
      intro y hy
      rw [derivWithin_sub ((hf n).differentiableOn one_ne_zero y hy)
        ((hf k).differentiableOn one_ne_zero y hy), Real.norm_eq_abs]
      exact (hMd y hy).le
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hbound (convex_Icc a b)
      (left_mem_Icc.mpr hab.le) hx
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hmvt
    have hxa : |x - a| ≤ b - a + 1 := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have h1 : δ * |x - a| ≤ ε / 2 :=
      calc δ * |x - a| ≤ (ε / (2 * (b - a + 1))) * (b - a + 1) :=
            mul_le_mul (min_le_right _ _) hxa (abs_nonneg _) (div_pos hε (by linarith)).le
        _ = ε / 2 := by field_simp
    have h2 : δ ≤ ε / 2 := min_le_left _ _
    refine ⟨?_, by linarith [hMd x hx]⟩
    calc |f n x - f k x| = |(f n x - f k x - (f n a - f k a)) + (f n a - f k a)| := by ring_nf
      _ ≤ |f n x - f k x - (f n a - f k a)| + |f n a - f k a| := abs_add_le _ _
      _ < ε := by linarith
  set s := Icc a b with hs
  set g : ℕ → ℝ → ℝ := fun n ↦ derivWithin (f n) s
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hgc : ∀ n, ContinuousOn (g n) s := fun n ↦ (hf n).continuousOn_derivWithin hu le_rfl
  have hfc : ∀ n, ContinuousOn (f n) s := fun n ↦ (hf n).continuousOn
  -- uniform Cauchy properties
  have hcf : UniformCauchySeqOn f atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hc' ε hε
    exact ⟨M, fun n hn k hk x hx ↦ by rw [Real.dist_eq]; exact (hM n hn k hk x hx).1⟩
  have hcg : UniformCauchySeqOn g atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hc' ε hε
    exact ⟨M, fun n hn k hk x hx ↦ by rw [Real.dist_eq]; exact (hM n hn k hk x hx).2⟩
  -- pointwise limits
  choose! F₀ hF₀ using fun x (hx : x ∈ s) ↦ cauchySeq_tendsto_of_complete (hcf.cauchySeq hx)
  choose! G hG using fun x (hx : x ∈ s) ↦ cauchySeq_tendsto_of_complete (hcg.cauchySeq hx)
  have hFu : TendstoUniformlyOn f F₀ atTop s := hcf.tendstoUniformlyOn_of_tendsto hF₀
  have hGu : TendstoUniformlyOn g G atTop s := hcg.tendstoUniformlyOn_of_tendsto hG
  have hGc : ContinuousOn G s :=
    hGu.continuousOn (Frequently.of_forall hgc)
  have ha : a ∈ s := left_mem_Icc.mpr hab.le
  -- the fundamental theorem of calculus for each `f n`
  have hftc : ∀ n, ∀ x ∈ s, f n x = f n a + ∫ t in a..x, g n t := by
    intro n x hx
    have hsub : Icc a x ⊆ s := Icc_subset_Icc le_rfl hx.2
    rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hfc n).mono hsub)
      (fun t ht ↦ hasDerivAt_of_contDiffOn (hf n) ⟨ht.1, ht.2.trans_le hx.2⟩)
      (((hgc n).mono hsub).intervalIntegrable_of_Icc hx.1)]
    ring
  -- passing to the limit in the integrals
  have hint : ∀ x ∈ s, Tendsto (fun n ↦ ∫ t in a..x, g n t) atTop (𝓝 (∫ t in a..x, G t)) := by
    intro x hx
    have hsub : uIcc a x ⊆ s := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
    exact (hGu.mono hsub).tendsto_intervalIntegral_of_continuousOn
      (.of_forall fun n ↦ (hgc n).mono hsub)
  have hFeq : ∀ x ∈ s, F₀ x = F₀ a + ∫ t in a..x, G t := by
    intro x hx
    have h1 : Tendsto (fun n ↦ f n a + ∫ t in a..x, g n t) atTop
        (𝓝 (F₀ a + ∫ t in a..x, G t)) := (hF₀ a ha).add (hint x hx)
    exact tendsto_nhds_unique (hF₀ x hx) (h1.congr fun n ↦ (hftc n x hx).symm)
  -- the derivative of the limit
  have hder : ∀ x ∈ s, HasDerivWithinAt F₀ (G x) s x := by
    intro x hx
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    have hsub : uIcc a x ⊆ s := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
    have h := integral_hasDerivWithinAt_right (a := a) (b := x) (s := s) (t := s)
      ((hGc.mono hsub).intervalIntegrable)
      (hGc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hGc x hx)
    exact (h.const_add (F₀ a)).congr (fun y hy ↦ hFeq y hy) (hFeq x hx)
  have hdw : ∀ x ∈ s, derivWithin F₀ s x = G x := fun x hx ↦ (hder x hx).derivWithin (hu x hx)
  refine ⟨F₀, ?_, hFu, ?_⟩
  · rw [contDiffOn_one_iff_derivWithin hu]
    exact ⟨fun x hx ↦ (hder x hx).differentiableWithinAt, hGc.congr hdw⟩
  · exact hGu.congr_right fun x hx ↦ (hdw x hx).symm

end Real
