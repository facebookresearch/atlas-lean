/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.ActinTurnover.Model
import Mathlib.Tactic.Ring

/-!
# One step on a finite sample of labels

A parent inside the sample merges two coefficients. An outside parent moves one sampled
label but leaves the coefficients alone. The identities hold before any limiting argument.
-/

@[expose] public section

open MeasureTheory Finset

namespace Domains.Biology.PatternFormation.ActinTurnover

noncomputable section

variable {N : ℕ} {ι : Type*} [DecidableEq ι]

/-- On erasing `i`, add its coefficient to the surviving label `j`. -/
def merge (a : ι → ℝ) (i j k : ι) : ℝ := a k + if j = k then a i else 0

/-- Erasing a label and transferring its coefficient preserves the total weight. -/
theorem sum_merge {s : Finset ι} (a : ι → ℝ) {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) :
    ∑ k ∈ s.erase i, merge a i j k = ∑ k ∈ s, a k := by
  simp only [merge, sum_add_distrib, sum_ite_eq_of_mem _ _ _ hj]
  exact sum_erase_add _ _ hi

variable {s : Finset ι} {e : ι → Fin N} (a : ι → ℝ)

/-- Moving a sampled label outside the sample leaves the labels distinct. -/
theorem injOn_update (he : Set.InjOn e s) (i : ι) {p : Fin N} (hp : p ∈ (s.image e)ᶜ) :
    Set.InjOn (Function.update e i p) s := by
  have hn : ∀ k ∈ s, e k ≠ p := fun k hk h =>
    (mem_compl.mp hp) (mem_image.mpr ⟨k, hk, h⟩)
  intro k hk l hl h
  by_cases hki : k = i <;> by_cases hli : l = i
  · exact hki.trans hli.symm
  · rw [hki, Function.update_self, Function.update_of_ne hli] at h
    exact (hn l hl h.symm).elim
  · rw [hli, Function.update_self, Function.update_of_ne hki] at h
    exact (hn k hk h).elim
  · rw [Function.update_of_ne hki, Function.update_of_ne hli] at h
    exact he hk hl h

private theorem update_sum (x : Fin N → ℝ) {i : ι} (hi : i ∈ s) (p : Fin N) :
    ∑ k ∈ s, a k * x (Function.update e i p k) =
      (∑ k ∈ s.erase i, a k * x (e k)) + a i * x p := by
  rw [← sum_erase_add _ _ hi, Function.update_self]
  refine congrArg (· + a i * x p) (sum_congr rfl fun k hk => ?_)
  rw [Function.update_of_ne (mem_erase.mp hk).1]

private theorem merge_contrast (x : Fin N → ℝ) {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) :
    contrast s a (Function.update e i (e j)) x = contrast (s.erase i) (merge a i j) e x := by
  unfold contrast
  rw [update_sum a x hi]
  simp only [merge, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq_of_mem _ _ _ hj]

private theorem copy_contrast (he : Set.InjOn e s) (z : (Fin N → ℝ) × ℝ) {i : ι}
    (hi : i ∈ s) (p : Fin N) :
    contrast s a e (replace (e i) p z) =
      contrast s a (Function.update e i p) z.1 + a i / Real.sqrt N * z.2 := by
  have h : ∑ k ∈ s.erase i, a k * replace (e i) p z (e k) =
      ∑ k ∈ s.erase i, a k * z.1 (e k) := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hne, hk⟩ := mem_erase.mp hk
    rw [replace, ite_eq_right (fun hki => hne (he hk hi hki))]
  unfold contrast
  rw [update_sum a z.1 hi, ← sum_erase_add _ (fun k => a k * replace (e i) p z (e k)) hi,
    h, replace, ite_eq_left rfl]
  ring

variable (η : ProbabilityMeasure ℝ) (q : ProbabilityMeasure (Fin N → ℝ))

omit [DecidableEq ι] in
private theorem transform_inactive {r : Fin N} (hr : r ∈ (s.image e)ᶜ) (p : Fin N) :
    (∫ x, phase s a e x ∂pairLaw η q r p) = transform q s a e := by
  rw [pairLaw, integral_map (measurable_replace r p).aemeasurable
    (continuous_phase s a e).aestronglyMeasurable]
  have h (z : (Fin N → ℝ) × ℝ) : phase s a e (replace r p z) = phase s a e z.1 * 1 := by
    have hs : ∑ i ∈ s, a i * replace r p z (e i) = ∑ i ∈ s, a i * z.1 (e i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [replace, ite_eq_right (fun he => mem_compl.mp hr (mem_image.mpr ⟨i, hi, he⟩))]
    simp only [phase, contrast, hs, mul_one]
  simp_rw [h]
  rw [integral_prod_mul (phase s a e) (fun _ : ℝ => (1 : ℂ))]
  simp [transform]

private theorem transform_active (he : Set.InjOn e s) {i : ι} (hi : i ∈ s) (p : Fin N) :
    (∫ x, phase s a e x ∂pairLaw η q (e i) p) =
      charFun (η : Measure ℝ) (a i / Real.sqrt N) * transform q s a (Function.update e i p) := by
  rw [pairLaw, integral_map (measurable_replace (e i) p).aemeasurable
    (continuous_phase s a e).aestronglyMeasurable, mul_comm, charFun_apply_real]
  have h (z : (Fin N → ℝ) × ℝ) : phase s a e (replace (e i) p z) =
      phase s a (Function.update e i p) z.1 *
        Complex.exp (↑(a i / Real.sqrt N) * (z.2 : ℂ) * Complex.I) := by
    rw [phase, phase, copy_contrast a he z hi, Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.ofReal_mul]
  simp_rw [h]
  exact integral_prod_mul (μ := (q : Measure _)) (ν := (η : Measure ℝ))
    (phase s a (Function.update e i p))
    (fun y : ℝ => Complex.exp (↑(a i / Real.sqrt N) * (y : ℂ) * Complex.I))

private theorem sum_parents (he : Set.InjOn e s) {i : ι} (hi : i ∈ s) (f : Fin N → ℂ) :
    ∑ p ∈ univ.erase (e i), f p = (∑ p ∈ (s.image e)ᶜ, f p) + ∑ j ∈ s.erase i, f (e j) := by
  rw [sum_erase_eq_sub (mem_univ _), ← sum_compl_add_sum (s.image e) f,
    sum_image he, sum_erase_eq_sub hi, add_sub_assoc]

/-- One turnover step on the characteristic function of a sample of distinct labels.
The first term counts replacements outside the sample. In the two inner sums the parent is
outside the sample or a second sampled label, respectively. -/
theorem step_transform (hN : 2 ≤ N) (he : Set.InjOn e s) :
    (N : ℂ) * (N - 1 : ℂ) * transform (step hN η q) s a e =
      (N - (s.card : ℂ)) * (N - 1 : ℂ) * transform q s a e +
        ∑ i ∈ s, charFun (η : Measure ℝ) (a i / Real.sqrt N) *
          ((∑ p ∈ (s.image e)ᶜ, transform q s a (Function.update e i p)) +
            ∑ j ∈ s.erase i, transform q (s.erase i) (merge a i j) e) := by
  have hcard : s.card ≤ N := by
    rw [← card_image_of_injOn he]
    simpa using card_le_univ (s.image e)
  unfold transform
  rw [step_integral hN η q _ (continuous_phase s a e).measurable (by simp [phase]),
    ← sum_compl_add_sum (s.image e), sum_image he]
  congr 1
  · calc
      _ = ∑ _ ∈ (s.image e)ᶜ, (N - 1 : ℂ) * transform q s a e := by
        refine sum_congr rfl fun r hr => ?_
        simp_rw [transform_inactive a η q hr]
        rw [sum_const, nsmul_eq_mul, cast_card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_compl, card_image_of_injOn he, Fintype.card_fin,
          Nat.cast_sub hcard, ← mul_assoc]
        rfl
  · refine sum_congr rfl fun i hi => ?_
    simp_rw [transform_active a η q he hi]
    rw [← mul_sum, sum_parents he hi]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    simp only [transform, phase, merge_contrast a _ hi hj]

end

end Domains.Biology.PatternFormation.ActinTurnover
