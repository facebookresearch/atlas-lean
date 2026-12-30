/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.LocalDegree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Three periods of a crossing count

Integrating first along the periodic coordinate reduces the three-period
identity to the interval integral of a periodic function.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {n : ℕ}

private lemma put_cont : Continuous (fun z : ℝ × Coord n => put z.1 z.2) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (smooth_put (k := 1) contDiffAt_fst contDiffAt_snd).continuousAt

private lemma box_fubini {a b : Coord n} {t : ℝ} (ht : 0 ≤ t)
    {u : Coord (n + 1) → ℝ} (hu : ContinuousOn u (Icc (put 0 a) (put t b))) :
    (∫ z in Icc (put 0 a) (put t b), u z) =
      ∫ x in Icc a b, ∫ s in (0 : ℝ)..t, u (put s x) := by
  let e : ℝ × Coord n ≃ᵐ Coord (n + 1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
  have he : ⇑e = (fun z => put z.1 z.2) := by
    ext z i
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, put]
  have hpre : e ⁻¹' Icc (put 0 a) (put t b) = Icc 0 t ×ˢ Icc a b := by
    ext z
    rw [mem_preimage, he]
    exact put_mem
  have hc : ContinuousOn (fun z => u (e z)) (Icc 0 t ×ˢ Icc a b) :=
    hu.comp (show Continuous e by rw [he]; exact put_cont).continuousOn
      (show MapsTo e _ _ from fun z hz => (show z ∈ e ⁻¹' Icc (put 0 a) (put t b)
        from hpre.symm ▸ hz))
  have hi := hc.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  rw [← hem.setIntegral_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [integral_prod_symm _ hi, he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  dsimp only
  rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

private lemma three_intervals {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 3))
    (hp : Function.Periodic v 1) :
    (∫ s in (0 : ℝ)..3, v s) = 3 * ∫ s in (0 : ℝ)..1, v s := by
  have hi (a b : ℝ) (h : a ≤ b) (hl : 0 ≤ a) (hr : b ≤ 3) :
      IntervalIntegrable v volume a b :=
    (hv.mono (Icc_subset_Icc hl hr)).intervalIntegrable_of_Icc h
  have h₁ := hp.intervalIntegral_add_eq 1 0
  have h₂ := hp.intervalIntegral_add_eq 2 0
  norm_num at h₁ h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 2 (by norm_num) le_rfl (by norm_num))
      (hi 2 3 (by norm_num) (by norm_num) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1 zero_le_one le_rfl (by norm_num))
      (hi 1 2 (by norm_num) zero_le_one (by norm_num)), h₁, h₂]
  ring

private lemma triple {a b : Coord n} {u : Coord (n + 1) → ℝ}
    (hu : ContinuousOn u (Icc (put 0 a) (put 3 b)))
    (hp : ∀ s x, u (put (s + 1) x) = u (put s x)) :
    (∫ z in Icc (put 0 a) (put 3 b), u z) =
      3 * ∫ z in Icc (put 0 a) (put 1 b), u z := by
  have hsub : Icc (put 0 a) (put 1 b) ⊆ Icc (put 0 a) (put 3 b) :=
    Icc_subset_Icc le_rfl (Fin.cons_le_cons.mpr ⟨by norm_num, le_rfl⟩)
  rw [box_fubini (by norm_num) hu, box_fubini zero_le_one (hu.mono hsub), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hcont : Continuous (fun s => put s x) :=
    put_cont.comp (continuous_id.prodMk continuous_const)
  exact three_intervals (v := fun s => u (put s x))
    (hu.comp hcont.continuousOn fun _ hs => put_mem.mpr ⟨hs, hx⟩) (fun s => hp s x)


private lemma period_deriv {f : Coord (n + 1) → Coord (n + 1)}
    (hp : ∀ s x, f (put (s + 1) x) = f (put s x)) (s : ℝ) (x : Coord n) :
    fderiv ℝ f (put (s + 1) x) = fderiv ℝ f (put s x) := by
  let v := put 1 (0 : Coord n)
  have he (s : ℝ) (x : Coord n) : put (s + 1) x = put s x + v := by
    ext i
    cases i using Fin.cases <;> simp [v]
  have hf : (fun z => f (z + v)) = f := by
    ext z
    have H := hp (z 0) (rest z)
    rw [he, put, Fin.cons_self_tail] at H
    exact congrFun H _
  rw [he, ← fderiv_comp_add_right, hf]

/-- Suppose a map and scalar cut are periodic of period one in the first
coordinate. On the box with first interval `[0,3]` and other endpoints
`a ≤ b`, assume pointwise smoothness of the map, continuity of the cut,
and no map zeros on the cut or other boundary faces. The mass for weights
localized at zero is eventually three times a fixed integer. -/
public theorem multiple_three {a b : Coord n} (hab : a ≤ b)
    {f : Coord (n + 1) → Coord (n + 1)} {g : Coord (n + 1) → ℝ}
    (hf : ∀ z ∈ Icc (put 0 a) (put 3 b), ContDiffAt ℝ ∞ f z)
    (hg : ∀ z ∈ Icc (put 0 a) (put 3 b), ContinuousAt g z)
    (hp : ∀ s x, f (put (s + 1) x) = f (put s x) ∧ g (put (s + 1) x) = g (put s x))
    (h : ∀ z ∈ Icc (put 0 a) (put 3 b), g z = 0 ∨ EndCoord a b (rest z) → f z ≠ 0) :
    ∃ k : ℤ, ∀ᶠ ρ in localized (0 : Coord (n + 1)),
      mass (put 0 a) (put 3 b) ρ f g = 3 * (k : ℝ) := by
  have hsub : Icc (put 0 a) (put 1 b) ⊆ Icc (put 0 a) (put 3 b) :=
    Icc_subset_Icc le_rfl (Fin.cons_le_cons.mpr ⟨by norm_num, le_rfl⟩)
  obtain ⟨k, hk⟩ := periodic_integer hab zero_le_one (f := f) (g := g)
    (fun z hz => hf z (hsub hz)) (fun z hz => hg z (hsub hz))
    (fun x => by simpa using hp 0 x) (fun z hz => h z (hsub hz))
  have hc : ContinuousOn g (Icc (put 0 a) (put 3 b)) :=
    fun z hz => (hg z hz).continuousWithinAt
  have hK := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0))) inter_subset_left
  refine ⟨k, ?_⟩
  filter_upwards [hk, localized_spec (0 : Coord (n + 1)), vanishes (f := f) hK
    (fun z hz => (hf z hz.1).continuousAt.continuousWithinAt)
    (fun z hz => h z hz.1 (.inl hz.2))] with ρ hkρ hρ hz
  rw [← hkρ]
  apply triple
  · intro z hZ
    have hD := hf z hZ
    apply ContinuousAt.continuousWithinAt
    by_cases h0 : 0 < g z
    · refine ((hρ.1.continuous.continuousAt.comp hD.continuousAt).mul
        (ContinuousLinearMap.continuous_det.continuousAt.comp
          (hD.fderiv_right (m := 1) (by simp)).continuousAt)).congr ?_
      filter_upwards [(hg z hZ).eventually (lt_mem_nhds h0)] with w hw
      simp [show 0 < g w from hw]
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    rcases lt_or_eq_of_le (not_lt.mp h0) with hneg | he
    · filter_upwards [(hg z hZ).eventually (gt_mem_nhds hneg)] with w hw
      simp [not_lt.mpr (le_of_lt (show g w < 0 from hw))]
    filter_upwards [hD.continuousAt.eventually (hz z ⟨hZ, he⟩)] with w hw
    simp [hw]
  · intro s x
    simp only [(hp s x).1, (hp s x).2, period_deriv (fun u y => (hp u y).1)]

end MathlibExt.Geometry.OctahedralWinding
