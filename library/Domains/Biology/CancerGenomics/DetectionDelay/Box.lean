/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.BoxCoefficients
public import Domains.Biology.CancerGenomics.DetectionDelay.StoppedBox
public import Domains.Biology.CancerGenomics.DetectionDelay.HeatWindow
import Domains.Biology.CancerGenomics.DetectionDelay.HeatSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite boxes for the log-coordinate equation

Reverse time in the heat evolution. The forward derivatives determine a continuous
candidate for the backward time derivative, giving the right derivative also at zero.
The spatial reflections supply both absorbing sides. On the inner strip the original
potential and source are exact, while on the full box the generator error is controlled
by the chosen tolerance times the absolute value of the solution.
-/

open Real Set Filter Topology

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {f : ℝ → ℝ} {η σ n ε : ℝ} {χ : ℝ → ℝ} {V H w wt wx wxx : ℝ → ℝ → ℝ}

/-- A backward field on the box `[0,n] × [-n,0]`, with continuous partials, zero
terminal and side values, and the equation with reversed coefficients `V,H`. The
time derivative is taken from the right at zero and is not required at `n`. -/
structure BackwardBox (σ n : ℝ) (V H w wt wx wxx : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn (Function.uncurry w) (Icc 0 n ×ˢ Icc (-n) 0)
  time : ContinuousOn (Function.uncurry wt) (Icc 0 n ×ˢ Icc (-n) 0)
  space : ContinuousOn (Function.uncurry wx) (Icc 0 n ×ˢ Icc (-n) 0)
  second : ContinuousOn (Function.uncurry wxx) (Icc 0 n ×ˢ Icc (-n) 0)
  dt : ∀ t ∈ Ico 0 n, ∀ x ∈ Icc (-n) 0, HasDerivWithinAt (fun s => w s x) (wt t x) (Ici 0) t
  dx : ∀ t ∈ Icc 0 n, ∀ x, HasDerivAt (w t) (wx t x) x ∧ HasDerivAt (wx t) (wxx t x) x
  eq : ∀ t ∈ Icc 0 n, ∀ x, wt t x + σ ^ 2 / 2 * wxx t x + V (n - t) x * w t x = -H (n - t) x
  zero : ∀ t x, t = n ∨ x = -n ∨ x = 0 → w t x = 0

private theorem reverse_time {u g : ℝ → ℝ} (hn : 0 < n) (hu : ContinuousOn u (Icc 0 n))
    (hg : ContinuousOn g (Icc 0 n)) (hd : ∀ t ∈ Ioo 0 n, HasDerivAt u (g t) t)
    {t : ℝ} (ht : t ∈ Ico 0 n) : HasDerivWithinAt u (g t) (Ici 0) t := by
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      ((hu 0 (left_mem_Icc.mpr hn.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hn) ?_
    apply ((hg 0 (left_mem_Icc.mpr hn.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hn))).congr'
    filter_upwards [Ioo_mem_nhdsGT hn] with s hs using (hd s hs).deriv.symm
  exact (hd t ⟨hp, ht.2⟩).hasDerivWithinAt

/-- For positive `n,σ`, the reflected coefficients of `BoxData` yield a backward
field with zero terminal and side values and the reversed heat equation. -/
theorem BoxData.solve (h : BoxData f η σ n ε χ V H) (hn : 0 < n) (hσ : 0 < σ) :
    ∃ w wt wx wxx, BackwardBox σ n V H w wt wx wxx := by
  obtain ⟨M, hM, hb⟩ := h.bounded
  obtain ⟨u, hu, hu₀, hdt, hsym⟩ := exists_evolution (show 0 < σ ^ 2 / 2 by positivity)
    hn hM h.regular.1 h.regular.2 hb
  let w := fun t => u (n - t)
  let wx := fun t => deriv (w t)
  let wxx := fun t => deriv (wx t)
  let wt := fun t x => -(H (n - t) x + V (n - t) x * w t x + σ ^ 2 / 2 * wxx t x)
  let R := Icc 0 n ×ˢ Icc (-n) 0
  let A := fun p : ℝ × ℝ => (n - p.1, p.2)
  have ha : Continuous A := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hs (t) (ht : t ∈ Icc 0 n) : n - t ∈ Icc 0 n :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hm : MapsTo A R (Icc 0 n ×ˢ univ) := fun _ hp => ⟨hs _ hp.1, trivial⟩
  have hc : ContinuousOn (Function.uncurry w) R := hu.value.comp ha.continuousOn hm
  have hz : ContinuousOn (Function.uncurry wxx) R := hu.second.comp ha.continuousOn hm
  have ht : ContinuousOn (Function.uncurry wt) R :=
    (((h.regular.2.value.comp ha.continuousOn hm).add
      ((h.regular.1.value.comp ha.continuousOn hm).mul hc)).add (hz.const_mul (σ ^ 2 / 2))).neg
  refine ⟨w, wt, wx, wxx, hc, ht, hu.first.comp ha.continuousOn hm, hz, ?_, ?_, ?_, ?_⟩
  · intro t ht' x hx
    apply reverse_time hn (hc.uncurry_right x hx) (ht.uncurry_right x hx) _ ht'
    intro s hs'
    have hd := (hdt (n - s) ⟨sub_pos.mpr hs'.2, sub_lt_self _ hs'.1⟩ x).comp s
      ((hasDerivAt_id' s).const_sub n)
    rw [mul_neg, mul_one] at hd
    exact hd
  · exact fun t ht' x => ⟨(hu.diff _ (hs _ ht') x).hasDerivAt,
      (hu.diff' _ (hs _ ht') x).hasDerivAt⟩
  · intro t _ x
    unfold wt
    ring
  · intro t x he
    rcases he with rfl | rfl | rfl
    · simp [w, hu₀]
    · exact hsym (-2 * n) (fun s y => (h.symmetry s y).2) _ _ (by ring)
    · exact hsym 0 (fun s y => by simpa only [zero_sub] using (h.symmetry s y).1) _ _
        (by ring)

/-- The generator on the log box obtained after removing the exponential weight. -/
def boxGenerator (f : ℝ → ℝ) (η σ n : ℝ) (χ : ℝ → ℝ) (V w : ℝ → ℝ → ℝ) (t x : ℝ) :=
  -χ x + (potential f η σ t x - V (n - t) x) * ungauge f η σ w t x

/-- For a continuously differentiable input and positive noise, removing the weight
from a backward box with the indicated coefficients gives a stopped test on every
remaining box starting at a nonnegative time. -/
theorem BackwardBox.test (h : BackwardBox σ n V H w wt wx wxx) (b : BoxData f η σ n ε χ V H)
    (hf : ContDiff ℝ 1 f) (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) :
    BoxTest a n (-n) 0 σ (logDrift f η σ) (ungauge f η σ w) (boxGenerator f η σ n χ V w) := by
  obtain ⟨hu, ht, hx, hz⟩ := ungauge_continuity hf η σ h.value h.time h.space h.second
  have sub : Icc a n ×ˢ Icc (-n) 0 ⊆ Icc 0 n ×ˢ Icc (-n) 0 :=
    prod_mono (Icc_subset_Icc ha le_rfl) Subset.rfl
  refine ⟨hu.mono sub, ?_, ?_⟩
  · have hc := (gauge_continuity hf η σ).2.2.2.2.1
    have hv : ContinuousOn (fun p : ℝ × ℝ => V (n - p.1) p.2) (Icc a n ×ˢ Icc (-n) 0) :=
      b.regular.1.value.comp (f := fun p : ℝ × ℝ => (n - p.1, p.2))
        (s := Icc a n ×ˢ Icc (-n) 0)
        ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        fun _ hp => ⟨⟨sub_nonneg.mpr hp.1.2, sub_le_self _ (ha.trans hp.1.1)⟩, trivial⟩
    exact (b.cutoff.1.comp continuous_snd).neg.continuousOn.add
      ((hc.continuousOn.sub hv).mul (hu.mono sub))
  intro S hS p q hp _ hq
  have hs : Icc a S ⊆ Icc 0 n := Icc_subset_Icc ha hS.2.le
  have hy : Icc p q ⊆ Icc (-n) 0 := Icc_subset_Icc hp.le hq.le
  have hr := prod_mono hs hy
  refine ⟨_, _, _, ⟨hu.mono hr, ht.mono hr, hx.mono hr, hz.mono hr, ?_⟩, ?_⟩
  · intro t hti y hyi
    exact ungauge_derivatives hf η σ ((h.dt t ⟨(hs hti).1, hti.2.trans_lt hS.2⟩ y
      (hy hyi)).mono fun _ hi => (hs hi).1) (h.dx t (hs hti) y).1 (h.dx t (hs hti) y).2
  · intro t hti y hyi
    have he := h.eq t (hs hti) y
    rw [b.source _ (hs hti) _ (hy hyi), ← neg_mul] at he
    exact ungauge_perturbed hσ he wx

/-- For `C¹` input and reflected `BoxData`, on any `[0,T] × [a,b]` inside the box
with `T < n` and spatial interval inside the core, the backward field satisfies the
exact heat equation with potential and weight. Its second spatial derivative is
jointly continuous there. -/
theorem BackwardBox.restrict (h : BackwardBox σ n V H w wt wx wxx)
    (d : BoxData f η σ n ε χ V H) (hf : ContDiff ℝ 1 f) {T a b : ℝ} (hT : T < n)
    (hi : Icc a b ⊆ Icc (-n) 0) (hc : Icc a b ⊆ Icc (-n + 1 / n) (-(1 / n))) :
    HeatField (σ ^ 2 / 2) T a b w wt wx wxx
      (fun t x => potential f η σ t x * w t x + weight f η σ t x) ∧
    ContinuousOn (Function.uncurry wxx) (Icc 0 T ×ˢ Icc a b) := by
  have sub := prod_mono (Icc_subset_Icc (le_refl (0 : ℝ)) hT.le) hi
  obtain ⟨hp, hg⟩ := (gauge_continuity hf η σ).2.2.2.2
  refine ⟨⟨h.value.mono sub, h.time.mono sub, h.space.mono sub,
    (hp.continuousOn.mul (h.value.mono sub)).add hg.continuousOn, ?_, ?_, ?_⟩,
    h.second.mono sub⟩
  · intro s hs y hy
    exact (h.dt s ⟨hs.1.le, hs.2.trans hT⟩ y (hi hy)).hasDerivAt (Ici_mem_nhds hs.1)
  · exact fun s hs y _ => h.dx s ⟨hs.1, hs.2.trans hT.le⟩ y
  · intro s hs y hy
    have ht : s ∈ Icc 0 n := ⟨hs.1.le, hs.2.le.trans hT.le⟩
    have he := h.eq s ht y
    obtain ⟨hχ, hv⟩ := d.core s ht y (hc hy)
    rw [hv, d.source _ ht _ (hi hy), hχ, mul_one] at he
    linarith

end

end Domains.Biology.CancerGenomics.DetectionDelay
