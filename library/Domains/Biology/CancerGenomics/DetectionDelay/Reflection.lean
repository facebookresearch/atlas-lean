/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth spatial reflection on a finite interval

Periodize functions vanishing near both ends of `[-n,n]`. The odd part of a smooth
cutoff supported in `(-n,0)` supplies the source multiplier. For the spatial argument
of the potential, start with a smooth even step taking the endpoint values and add
the even part of the correction to the identity on the inner interval.
-/

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {n δ : ℝ} {f : ℝ → ℝ}

private def wrap (hn : 0 < n) (f : ℝ → ℝ) (x : ℝ) :=
  f (toIcoMod (by positivity : 0 < 2 * n) (-n) x)

private theorem wrap_periodic (hn : 0 < n) (f : ℝ → ℝ) : Function.Periodic (wrap hn f) (2 * n) := by
  intro x
  rw [wrap, toIcoMod_add_right]
  rfl

private theorem wrap_eq (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    (hz : ∀ x, n - d ≤ |x| → f x = 0) {x : ℝ} (hx : x ∈ Icc (-n) n) : wrap hn f x = f x := by
  unfold wrap
  rcases hx.2.eq_or_lt with e|e
  · have he : toIcoMod (by positivity : 0 < 2 * n) (-n) x = -n := by
      rw [show x = -n + 2 * n by linarith, toIcoMod_apply_right]
    rw [he, hz (-n) (by linarith [neg_le_abs (-n)]), hz x (by linarith [le_abs_self x])]
  · rw [(toIcoMod_eq_self _).mpr ⟨hx.1, by linarith⟩]

private theorem wrap_smooth (hn : 0 < n) {d : ℝ} (hd : 0 < d) (hdn : d < n)
    (hz : ∀ x, n - d ≤ |x| → f x = 0) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (wrap hn f) := by
  have hp := wrap_periodic hn f
  have hloc (x : ℝ) (hx : x ∈ Ico (-n) n) : ContDiffAt ℝ 2 (wrap hn f) x := by
    rcases hx.1.eq_or_lt with e|e
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (sub_lt_self (-n) hd) (lt_add_of_pos_right (-n) hd)] with y hy
      rcases le_total (-n) y with h|h
      · rw [wrap_eq hn hd hz ⟨h, by linarith [hy.2]⟩]
        exact hz y (by linarith [hy.2, neg_le_abs y])
      · rw [← hp y, wrap_eq hn hd hz ⟨by linarith [hy.1], by linarith⟩]
        exact hz _ (by linarith [hy.1, le_abs_self (y + 2 * n)])
    · apply hf.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds e hx.2] with y hy
      exact wrap_eq hn hd hz hy
  rw [contDiff_iff_contDiffAt]
  intro x
  let k := toIcoDiv (by positivity : 0 < 2 * n) (-n) x
  have h : x - k • (2 * n) ∈ Ico (-n) n := by
    unfold k
    rw [self_sub_toIcoDiv_zsmul]
    simpa only [show -n + 2 * n = n by ring] using
      toIcoMod_mem_Ico (by positivity : 0 < 2 * n) (-n) x
  have H := (hloc _ h).comp x (show ContDiffAt ℝ 2 (fun y => y - k • (2 * n)) x by fun_prop)
  exact H.congr_of_eventuallyEq (Eventually.of_forall fun y => (hp.sub_zsmul_eq k).symm)

/-- Folded coordinates for the box `[-n,0]`: `z` is even, `χ` odd, and both have
period `2n`. The folded coordinate stays in the box there and moves a point by at
most `δ`. The multiplier takes values in `[0,1]` there. At distance at least `δ` from
both endpoints, `z` is the identity and `χ` is one. Within half that distance of
either endpoint, `χ` is zero on the box. -/
structure Fold (n δ : ℝ) (z χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 z
  smooth' : ContDiff ℝ 2 χ
  periodic : Function.Periodic z (2 * n)
  periodic' : Function.Periodic χ (2 * n)
  even : ∀ y, z (-y) = z y
  odd : ∀ y, χ (-y) = -χ y
  inside : ∀ y ∈ Icc (-n) 0, z y ∈ Icc (-n) 0 ∧ |z y - y| ≤ δ ∧ χ y ∈ Icc (0 : ℝ) 1
  core : ∀ y ∈ Icc (-n + δ) (-δ), z y = y ∧ χ y = 1
  support : ∀ y ∈ Icc (-n) 0, χ y ≠ 0 → y ∈ Icc (-n + δ / 2) (-(δ / 2))

private theorem even_odd (hn : 0 < n) {d : ℝ} (hd : 0 < d) (hdn : d < n)
    (hf : ContDiff ℝ 2 f) (hz : ∀ x, n - d ≤ |x| → f x = 0) (c : ℝ) :
    ContDiff ℝ 2 (fun x => wrap hn f x + c * wrap hn f (-x)) ∧
    Function.Periodic (fun x => wrap hn f x + c * wrap hn f (-x)) (2 * n) := by
  have h := wrap_smooth hn hd hdn hz hf
  have hp := wrap_periodic hn f
  refine ⟨h.add (contDiff_const.mul (h.comp contDiff_id.neg)), fun x => ?_⟩
  dsimp only
  rw [hp x, show -(x + 2 * n) = -x - 2 * n by ring, hp.sub_eq]

private theorem middle_bump (hd : 0 < δ) (hδ : δ < n / 4) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Icc (-n + δ) (-δ), χ y = 1) ∧
      (∀ y, y ≤ -n + δ / 2 ∨ -(δ / 2) ≤ y → χ y = 0) := by
  let χ : ContDiffBump (-n / 2) := ⟨n / 2 - δ, n / 2 - δ / 2, by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff (n := 2), fun _ => ⟨χ.nonneg, χ.le_one⟩, ?_, ?_⟩
  · intro y hy
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |y - -n / 2| ≤ n / 2 - δ
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro y hy
    apply χ.zero_of_le_dist
    rw [Real.dist_eq]
    change n / 2 - δ / 2 ≤ |y - -n / 2|
    rcases hy with h|h
    · linarith [neg_le_abs (y - -n / 2)]
    · linarith [le_abs_self (y - -n / 2)]

private theorem step_bump (hn : 0 < n) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Function.Periodic g (2 * n) ∧ (∀ y, g (-y) = g y) ∧
      (∀ y ∈ Icc (-n) (-n + n / 4), g y = -n) ∧ (∀ y ∈ Icc (-(n / 4)) 0, g y = 0) := by
  let w : ContDiffBump (0 : ℝ) := ⟨n / 4, n / 2, by linarith, by linarith⟩
  have hw (y : ℝ) (h : n - n / 2 ≤ |y|) : w y = 0 := by
    apply w.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    change n / 2 ≤ |y|
    linarith
  obtain ⟨hc, hp⟩ := even_odd hn (show 0 < n / 2 by linarith) (by linarith)
    (w.contDiff (n := 2)) hw 1
  let g := fun y => -n + n / 2 * (wrap hn w y + 1 * wrap hn w (-y))
  have he (y) (hy : y ∈ Icc (-n) n) : g y = -n + n * w y := by
    unfold g
    rw [wrap_eq hn (half_pos hn) hw hy,
      wrap_eq hn (half_pos hn) hw (show -y ∈ Icc (-n) n by
        constructor <;> linarith [hy.1, hy.2]), w.neg]
    ring
  refine ⟨g, contDiff_const.add (contDiff_const.mul hc), ?_, ?_, ?_, ?_⟩
  · exact fun y => congrArg (fun x => -n + n / 2 * x) (hp y)
  · intro y
    simp only [g, neg_neg]
    ring
  · intro y hy
    rw [he y ⟨hy.1, by linarith [hy.2]⟩, hw y (by linarith [hy.2, neg_le_abs y])]
    ring
  · intro y hy
    have hm : y ∈ Metric.closedBall (0 : ℝ) w.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change |y| ≤ n / 4
      exact abs_le.mpr ⟨hy.1, by linarith [hy.2]⟩
    rw [he y ⟨by linarith [hy.1], by linarith [hy.2]⟩, w.one_of_mem_closedBall hm]
    ring

private theorem interpolation_bound {n δ y g h : ℝ} (hd : δ < n / 4)
    (hy : y ∈ Icc (-n) 0) (hh : h ∈ Icc (0 : ℝ) 1)
    (h₀ : y ∈ Icc (-n + δ) (-δ) → h = 1)
    (hl : y ∈ Icc (-n) (-n + n / 4) → g = -n)
    (hr : y ∈ Icc (-(n / 4)) 0 → g = 0) (hp : 0 < δ) :
    g + h * (y - g) ∈ Icc (-n) 0 ∧ |g + h * (y - g) - y| ≤ δ := by
  by_cases hmem : y ∈ Icc (-n + δ) (-δ)
  · rw [h₀ hmem, one_mul, add_sub_cancel]
    simpa using And.intro hy hp.le
  rcases lt_or_ge y (-n + δ) with hleft|hright
  · rw [hl ⟨hy.1, by linarith⟩]
    have he : 0 ≤ h * (y - -n) := mul_nonneg hh.1 (sub_nonneg.mpr hy.1)
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr hy.1) hh.2
    exact ⟨⟨by linarith, by linarith [hy.2]⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hy' : -δ < y := lt_of_not_ge fun h' => hmem ⟨hright, h'⟩
    rw [hr ⟨by linarith, hy.2⟩, zero_add, sub_zero]
    have he := mul_nonpos_of_nonneg_of_nonpos hh.1 hy.2
    have hu := mul_le_mul_of_nonpos_right hh.2 hy.2
    exact ⟨⟨by linarith [hy.1], he⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A twice continuously differentiable fold with positive width `δ < n / 4`.
The folded coordinate maps `[-n,0]` to itself, moves points by at most `δ`,
and agrees with the identity on `[-n+δ,-δ]`. The odd multiplier is one there. -/
theorem exists_fold (hn : 0 < n) (hd : 0 < δ) (hδ : δ < n / 4) :
    ∃ z χ, Fold n δ z χ := by
  obtain ⟨g, hg, hpg, heg, hl, hr⟩ := step_bump hn
  obtain ⟨f, hf, hm, h₁, h₀⟩ := middle_bump hd hδ
  let v := fun y => f y * (y - g y)
  have hf₀ (x) (hx : n - δ / 2 ≤ |x|) : f x = 0 := by
    apply h₀
    rcases le_total 0 x with h|h
    · exact Or.inr (by linarith)
    · rw [abs_of_nonpos h] at hx
      exact Or.inl (by linarith)
  have hv₀ (x) (hx : n - δ / 2 ≤ |x|) : v x = 0 := by simp [v, hf₀ x hx]
  have hv : ContDiff ℝ 2 v := hf.mul (contDiff_id.sub hg)
  obtain ⟨hu, hpu⟩ := even_odd hn (half_pos hd) (by linarith) hv hv₀ 1
  obtain ⟨hc, hpc⟩ := even_odd hn (half_pos hd) (by linarith) hf hf₀ (-1)
  let z := fun y => g y + (wrap hn v y + 1 * wrap hn v (-y))
  let χ := fun y => wrap hn f y + -1 * wrap hn f (-y)
  have he (y) (hy : y ∈ Icc (-n) 0) : z y = g y + f y * (y - g y) ∧ χ y = f y := by
    have hy' : y ∈ Icc (-n) n := ⟨hy.1, hy.2.trans hn.le⟩
    have hy'' : -y ∈ Icc (-n) n := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hneg : f (-y) = 0 := h₀ _ (Or.inr (by linarith [hy.2]))
    unfold z χ
    rw [wrap_eq hn (half_pos hd) hv₀ hy', wrap_eq hn (half_pos hd) hv₀ hy'',
      wrap_eq hn (half_pos hd) hf₀ hy', wrap_eq hn (half_pos hd) hf₀ hy'']
    simp [v, hneg]
  refine ⟨z, χ, hg.add hu, hc, ?_, hpc, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact congrArg₂ (· + ·) (hpg y) (hpu y)
  · intro y
    simp only [z, heg, neg_neg]
    ring
  · intro y
    simp only [χ, neg_neg]
    ring
  · intro y hy
    rw [(he y hy).1, (he y hy).2]
    obtain ⟨hi, he'⟩ := interpolation_bound hδ hy (hm y) (h₁ y) (hl y) (hr y) hd
    exact ⟨hi, he', hm y⟩
  · intro y hy
    have hyy : y ∈ Icc (-n) 0 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [(he y hyy).1, (he y hyy).2, h₁ y hy, one_mul, add_sub_cancel]
    exact ⟨rfl, rfl⟩
  · intro y hy hne
    rw [(he y hy).2] at hne
    exact ⟨le_of_not_gt fun h => hne (h₀ _ (Or.inl h.le)),
      le_of_not_gt fun h => hne (h₀ _ (Or.inr h.le))⟩

end

end Domains.Biology.CancerGenomics.DetectionDelay
