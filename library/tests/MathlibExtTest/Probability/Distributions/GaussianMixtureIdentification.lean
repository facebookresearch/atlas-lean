/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GaussianMixtureIdentification
import Mathlib.Tactic

/-! # Tests of finite Gaussian mixture identification -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.GaussianMixture Finset
open scoped NNReal Topology
namespace MathlibExtTest.Probability.GaussianMixtureIdentification

private abbrev N := gaussianReal 0 1
private abbrev I₁ := ContinuousLinearMap.id ℝ ℝ
private abbrev up := N.map (I₁.prod I₁)
private abbrev down := N.map (I₁.prod (-I₁))

-- Both coordinates are standard normal, for both laws. Either fixed coordinate is a bad probe.
example : up.map Prod.fst = down.map Prod.fst ∧ up.map Prod.snd = down.map Prod.snd := by
  constructor <;> rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  · rfl
  · change N.map id = N.map (fun x ↦ -x); simp [gaussianReal_map_neg]

-- The difference coordinate is an explicit good direction on the two pure components:
-- it gives a point mass on the diagonal and variance four on the antidiagonal.
private lemma difference_laws :
    up.map (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal 0 0 ∧
    down.map (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal 0 4 := by
  constructor <;> rw [Measure.map_map (by fun_prop) (by fun_prop)]
  · change N.map (fun x ↦ x - x) = _; simp [gaussianReal_zero_var]
  · change N.map (fun x ↦ x - -x) = _
    have e : (fun x : ℝ ↦ x - -x) = (2 * ·) := by ext; ring
    rw [e, gaussianReal_map_const_mul]; congr 1
    · simp
    · apply NNReal.eq; norm_num

private lemma diff : up ≠ down := by
  intro h
  have e := congrArg (Measure.map (fun p : ℝ × ℝ ↦ p.1 - p.2)) h
  rw [difference_laws.1, difference_laws.2, gaussianReal_ext_iff] at e
  norm_num at e

-- Nevertheless arbitrarily close to the first-coordinate projection there is one measurement
-- identifying every weight on these two singular laws, not merely the two pure components.
example (ε : ℝ) (hε : 0 < ε) : ∃ L : StrongDual ℝ (ℝ × ℝ),
    dist L (ContinuousLinearMap.fst ℝ ℝ ℝ) < ε ∧ ∀ a b c d : ℝ≥0,
      (a • up + b • down).map L = (c • up + d • down).map L ↔ a = c ∧ b = d := by
  classical
  let G : Bool → Measure (ℝ × ℝ) := fun x ↦ if x then down else up
  have hg (x : Bool) : IsGaussian (G x) := by cases x <;> dsimp [G] <;> infer_instance
  have hd : Function.Injective G := by
    intro i j e
    cases i <;> cases j <;> first | rfl | exact (diff e).elim | exact (diff e.symm).elim
  obtain ⟨L, hl, H⟩ := (dense_iff_inter_open.1
    (dense_identifying_projections univ G (fun i _ ↦ hg i) hd.injOn))
    _ Metric.isOpen_ball (Metric.nonempty_ball.2 hε :
      (Metric.ball (ContinuousLinearMap.fst ℝ ℝ ℝ) ε).Nonempty)
  refine ⟨L, hl, fun a b c d ↦ ?_⟩
  specialize H (fun i ↦ if i then b else a) (fun i ↦ if i then d else c)
  simpa [Bool.forall_bool, G, add_comm] using H

-- Splitting one atom of the mixing law into two labels preserves exactly their combined weight.
-- The other component is a point mass (zero Gaussian variance).
example (a b c d e : ℝ≥0) : a • N + b • N + c • gaussianReal 0 0 =
    d • N + e • gaussianReal 0 0 ↔ a + b = d ∧ c = e := by
  classical
  let G : Bool → Measure ℝ := fun x ↦ if x then gaussianReal 0 0 else N
  have neq : N ≠ gaussianReal 0 0 := fun h ↦ one_ne_zero ((gaussianReal_ext_iff.1 h).2)
  have inj : Function.Injective G := by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact (neq h).elim | exact (neq h.symm).elim
  obtain ⟨L,H⟩ := (dense_identifying_projections univ G (by
    intro i _; cases i <;> dsimp [G] <;> infer_instance) inj.injOn).nonempty
  rw [← add_smul]
  constructor
  · intro h; have hh := (H (fun i ↦ if i then c else a + b) (fun i ↦ if i then e else d)).1
    have he := hh (by simpa [G, add_comm] using congrArg (Measure.map L) h)
    exact ⟨he false (mem_univ _), he true (mem_univ _)⟩
  · rintro ⟨h, rfl⟩; rw [h]

-- Equal variances: only the means distinguish these two components. No nontrivial
-- real signed combination can vanish, even when its coefficients have opposite signs.
example (a b : ℝ) (h : a • N.toSignedMeasure + b • (gaussianReal 1 1).toSignedMeasure = 0) :
    a = 0 ∧ b = 0 := by
  let law (i : Bool) := gaussianReal (if i then 1 else 0) 1
  have inj : Function.Injective law := by
    intro i j eq; have hm := (gaussianReal_ext_iff.1 eq).1
    cases i <;> cases j <;> first | rfl | norm_num at hm
  have li := linearIndependent_toSignedMeasure law inj
  let c (i : Bool) : ℝ := if i then b else a
  have zero : ∑ i : Bool, c i • (law i).toSignedMeasure = 0 := by
    simpa [law, c, add_comm] using h
  have all := (linearIndependent_iff'.1 li) univ c zero
  exact ⟨all false (mem_univ _), all true (mem_univ _)⟩

-- Two different centred components cannot disguise themselves as a single centred normal,
-- even at the average variance. A relabeling here would have to biject Bool with Unit.
example : (1 / 2 : ℝ≥0) • N + (1 / 2 : ℝ≥0) • gaussianReal 0 3 ≠ gaussianReal 0 2 := by
  let G (i : Bool) := gaussianReal 0 (if i then 3 else 1)
  have inj : Function.Injective G := by
    intro i j h
    have hv := (gaussianReal_ext_iff.1 h).2
    cases i <;> cases j <;> first | rfl | norm_num at hv
  intro he
  have h := (sum_eq_iff_unique_relabel G (fun _ : Unit ↦ gaussianReal 0 2) inj
    (fun _ _ _ ↦ Subsingleton.elim ..) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one)).1 (by simpa [G, add_comm] using he)
  obtain ⟨e, _, _⟩ := h; have card := Fintype.card_congr e; norm_num at card

end MathlibExtTest.Probability.GaussianMixtureIdentification
