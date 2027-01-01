/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SpatialMutationSlow

/-!
# Tests of the slow-mutation waiting-time limit

At level zero the empty sum is zero. At level two a divergent second-to-first rate ratio
leaves only the unit exponential clock, realized here on a product probability space.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open Domains.Biology.CancerGenomics.SpatialMutationModel
open WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationSlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ} (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ}
  (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
  (hM : IsSpatialMutationModel P d μ η) (hinc : AsympIncreasing μ)
  (hslow : MuchLess (fun N => μ N 1) (fillingThreshold d α))

include hd hα hμ hM hinc hslow

example : TendstoInDistribution
    (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N 0 ω) atTop
    (fun _ : Ω => (0 : ℝ)) (fun _ => P) P := by
  have : Subsingleton (Finset.Icc 1 0 : Finset ℕ) := by simp; infer_instance
  simpa using tendstoInDistribution_waitingTime_slow hd hα hμ hM hinc hslow
    (k := 0) (c := fun _ => 1) (W := fun _ _ => 0) (P' := P) (by simp)
    iIndepFun.of_subsingleton (by simp) (by simp)

example (hfast : Tendsto (fun N => ENNReal.ofReal (μ N 2 / μ N 1)) atTop (𝓝 ⊤)) :
    letI := isProbabilityMeasure_expMeasure one_pos
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N 2 ω) atTop
      (fun x : (Finset.Icc 1 2 : Finset ℕ) → ℝ => x ⟨1, by simp⟩)
      (fun _ => P) (Measure.pi fun _ => expMeasure 1) := by
  let I := (Finset.Icc 1 2 : Finset ℕ)
  let i₁ : I := ⟨1, by simp [I]⟩
  let W := fun (i : ℕ) (x : I → ℝ) => if i = 1 then x i₁ else 0
  let c := fun i : ℕ => if i = 1 then (1 : ℝ≥0∞) else ⊤
  have hE := isProbabilityMeasure_expMeasure one_pos
  have hi : iIndepFun (fun i : I => W i) (Measure.pi fun _ => expMeasure 1) := by
    have he : (fun i : I => W i) = fun (i : I) (x : I → ℝ) => if i.val = 1 then x i else 0 := by
      funext i x
      by_cases h : i.val = 1
      · rw [show i = i₁ from Subtype.ext h]
      · simp [W, h]
    rw [he]
    refine iIndepFun_pi (X := fun (i : I) (y : ℝ) => if i.val = 1 then y else 0) ?_
    intro i
    split_ifs <;> fun_prop
  have hc : ∀ i ∈ I, 0 < c i ∧
      Tendsto (fun N => ENNReal.ofReal (μ N i / μ N 1)) atTop (𝓝 (c i)) := by
    intro i h
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp h
    rcases show i = 1 ∨ i = 2 by omega with rfl | rfl
    · simp [c, div_self (hμ _ 1 le_rfl).ne']
    · exact ⟨by simp [c], by simpa [c] using hfast⟩
  have hh := tendstoInDistribution_waitingTime_slow hd hα hμ hM hinc hslow
    (k := 2) (c := c) (W := W) hc hi (by
      intro i _ h
      by_cases he : i = 1
      · subst i
        simpa [c, W] using (measurePreserving_eval (fun _ : I => expMeasure 1) i₁).hasLaw
      · simp [c, he] at h) (by
      intro i _ h
      have he : i ≠ 1 := by rintro rfl; simp [c] at h
      simp [W, he, Pi.zero_def])
  simpa [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, W, i₁] using hh

end DomainsTest.Biology.CancerGenomics.SpatialMutationSlow
