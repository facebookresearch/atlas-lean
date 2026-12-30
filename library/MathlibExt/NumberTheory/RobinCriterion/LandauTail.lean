/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.TaylorTail

/-!
# The real boundary of convergence for nonnegative tail integrals

Let `f` be measurable on ℝ and nonnegative on `(1,∞)` with absolutely convergent tail
integrals at all real exponents above `b`. For each `c ∈ (a,b]` with convergence at every
exponent above `c`, assume there is a holomorphic continuation to a disk of positive radius
centered at `c` agreeing with the transform to its right in that disk. Taylor expansion then
gives convergence at every real exponent above `a`.
-/

namespace MetaMathlibExt.Robin

/-- Suppose `f` is measurable on ℝ and nonnegative on `(1,∞)`, with convergent tail
integrals for real exponents above `b`. Suppose that at each real `c ∈ (a,b]`
with convergence at all exponents above `c`, its tail transform admits a
holomorphic continuation to a disk centered at `c`, agreeing on the right
part of that disk. Then the integral converges at every real exponent above `a`. -/
public theorem landau_tail {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ x, 1 < x → 0 ≤ f x)
    {a b : ℝ}
    (hi : ∀ y, b < y → MeasureTheory.IntegrableOn (fun x => f x * x ^ (-y)) (Set.Ioi 1))
    (hd : ∀ c ∈ Set.Ioc a b,
      (∀ y, c < y → MeasureTheory.IntegrableOn (fun x => f x * x ^ (-y)) (Set.Ioi 1)) →
      ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧ DifferentiableOn ℂ F (Metric.ball (c : ℂ) r) ∧
        Set.EqOn F (tailMellin f) (Metric.ball (c : ℂ) r ∩ {s : ℂ | c < s.re}))
    {y : ℝ} (hy : a < y) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-y)) (Set.Ioi 1) := by
  by_cases hb : b < y
  · exact hi _ hb
  let S := {t : ℝ | a < t ∧ MeasureTheory.IntegrableOn
    (fun x => f x * x ^ (-t)) (Set.Ioi 1)}
  have hn : S.Nonempty := ⟨b + 1, by linarith, hi _ (by linarith)⟩
  have hl : BddBelow S := ⟨a, fun _ h => h.1.le⟩
  let c := sInf S
  have hc : ∀ t, c < t → MeasureTheory.IntegrableOn (fun x => f x * x ^ (-t)) (Set.Ioi 1) := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := exists_lt_of_csInf_lt hn ht
    exact integrable_tail_mono hf hz.2 hzt.le
  by_cases h : c < y
  · exact hc _ h
  have ha : a < c := by linarith
  have hb' : c ≤ b := by
    by_contra! hcb
    obtain ⟨z, hz, hz'⟩ := exists_between hcb
    exact hz'.not_ge (csInf_le hl (show z ∈ S from ⟨by linarith, hi _ hz⟩))
  obtain ⟨r, F, hr, hF, he⟩ := hd c ⟨ha, hb'⟩ hc
  let d := min (r / 4) ((c - a) / 2)
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hdr : d ≤ r / 4 := min_le_left _ _
  have hda : d ≤ (c - a) / 2 := min_le_right _ _
  have hdist : dist ((c + d : ℝ) : ℂ) (c : ℂ) = d := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd0]
  have hsub : Metric.ball ((c + d : ℝ) : ℂ) (3 * d) ⊆ Metric.ball (c : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    exact (dist_triangle z _ _).trans_lt (by linarith)
  have he' : F =ᶠ[nhds ((c + d : ℝ) : ℂ)] tailMellin f := by
    have hw : ((c + d : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) r := Metric.mem_ball.mpr (by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hw, Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show c < ((c + d : ℝ) : ℂ).re by simp [hd0]))] with z hz hrz
    exact he ⟨hz, hrz⟩
  have hi' := left_of_taylor hf hp (hc (c + d / 2) (by linarith))
    (by linarith : c + d / 2 < c + d) (hF.mono hsub) he'
    (show 0 < 2 * d by positivity) (by linarith)
  have : c ≤ c + d - 2 * d := csInf_le hl (show c + d - 2 * d ∈ S from ⟨by linarith, hi'⟩)
  linarith

end MetaMathlibExt.Robin
