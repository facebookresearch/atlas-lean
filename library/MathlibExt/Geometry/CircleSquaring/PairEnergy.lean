/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Second moment of torus box averages

Sample the base point and the ten generators together. A translation of this product space
can hold one sample fixed and move any other by an arbitrary amount. Averaging over that
amount kills the mixed terms for a centered observable. The resulting estimate controls
the integral over base points as a function of the generators.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace MathlibExt.Geometry.CircleSquaring

/-- The two-dimensional torus with periods one. -/
abbrev Torus := UnitAddTorus (Fin 2)

/-- An ordered family of ten translations of the torus, given by their vectors. -/
abbrev Axes := Fin 10 → Torus

/-- Integer coefficients for a sum of generators. -/
abbrev Word := Fin 10 → ℤ

/-- The displacement associated to an integer word. -/
def shift (g : Axes) (u : Word) : Torus := ∑ i, u i • g i

/-- Integer word with the prescribed nonnegative digits. -/
def word {L : ℕ} (u : Fin 10 → Fin L) : Word := fun i => (u i).val

/-- Average over words in the box of side `L` starting at zero, counting repeated
displacements with multiplicity. At side zero the average is zero. -/
def avg (L : ℕ) (g : Axes) (f : Torus → ℝ) (x : Torus) : ℝ :=
  ((L : ℝ) ^ 10)⁻¹ * ∑ u : Fin 10 → Fin L, f (x + shift g (word u))

/-- Real indicator of a subset of the torus. -/
def hit (A : Set Torus) : Torus → ℝ := A.indicator 1

/-- Integral over the base point of the squared deviation of the box average of
`hit A` from `volume.real A`. -/
def energy (L : ℕ) (A : Set Torus) (g : Axes) : ℝ :=
  ∫ x, (avg L g (hit A) x - volume.real A) ^ 2

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- Box averaging is a finite expectation by `Finset.expect_eq_sum_div_card` and
`Fintype.card_fun`. The formula also holds for an empty box. -/
lemma avg_eq_expect (L : ℕ) (g : Axes) (f : Torus → ℝ) (x : Torus) :
    avg L g f x = 𝔼 u : Fin 10 → Fin L, f (x + shift g (word u)) := by
  simp only [avg, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, div_eq_inv_mul]

/-- For a positive side length, `Finset.expect_sub_distrib` and `Finset.expect_const`
give commutation of averaging with subtraction of a constant. -/
lemma avg_sub_const {L : ℕ} (hL : 0 < L) (g : Axes) (f : Torus → ℝ) (a : ℝ) (x : Torus) :
    avg L g (fun y => f y - a) x = avg L g f x - a := by
  have hn : (Finset.univ : Finset (Fin 10 → Fin L)).Nonempty :=
    ⟨fun _ => ⟨0, hL⟩, Finset.mem_univ _⟩
  rw [avg_eq_expect, avg_eq_expect, Finset.expect_sub_distrib, Finset.expect_const hn]

private abbrev Sample := Torus × Axes

private def visit (u : Word) (p : Sample) : Torus := p.1 + shift p.2 u

private lemma visit_add (u : Word) (p q : Sample) :
    visit u (p + q) = visit u p + visit u q := by
  simp only [visit, shift, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]
  abel

private lemma separate {u v : Word} (hne : u ≠ v) (y : Torus) :
    ∃ p : Sample, visit u p = 0 ∧ visit v p = y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  let x := DivisibleBy.div y (v j - u j)
  have hx : (v j - u j) • x = y := DivisibleBy.div_cancel y (sub_ne_zero.mpr hj.symm)
  let a : Axes := fun i => if i = j then x else 0
  have h (w : Word) : shift a w = w j • x := by
    unfold shift
    rw [Finset.sum_eq_single j]
    · simp [a]
    · intro i _ hij
      simp [a, hij]
    · simp
  refine ⟨(- (u j • x), a), ?_, ?_⟩
  · simp only [visit, h, neg_add_cancel]
  · simp only [visit, h]
    rw [← hx, sub_smul]
    abel

private lemma visit_measurable (u : Word) : Measurable (visit u) := by
  apply Continuous.measurable
  unfold visit shift
  fun_prop

private lemma cancellation {u v : Word} (hne : u ≠ v) {f : Torus → ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (hzero : ∫ x, f x = 0) :
    (∫ p : Sample, f (visit u p) * f (visit v p)) = 0 := by
  let F : Torus → Sample → ℝ := fun y p => f (visit u p) * f (y + visit v p)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply Integrable.of_bound (C := 1)
    · apply Measurable.aestronglyMeasurable
      exact (hf.comp ((visit_measurable u).comp measurable_snd)).mul
        (hf.comp (measurable_fst.add ((visit_measurable v).comp measurable_snd)))
    · filter_upwards with p
      simp only [Function.uncurry, F, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans (by rw [one_mul]; apply hb)
  have hinv (y : Torus) : (∫ p, F y p) = ∫ p : Sample, f (visit u p) * f (visit v p) := by
    obtain ⟨a, h1, h2⟩ := separate hne y
    have ha : MeasurePreserving (fun p : Sample => a + p) volume volume :=
      (measurePreserving_add_left volume a.1).prod
        (measurePreserving_pi (fun _ : Fin 10 => (volume : Measure Torus))
          (fun _ : Fin 10 => (volume : Measure Torus))
          (fun i => measurePreserving_add_left volume (a.2 i)))
    have hm : Measurable (fun p : Sample => f (visit u p) * f (visit v p)) :=
      (hf.comp (visit_measurable u)).mul (hf.comp (visit_measurable v))
    have eq := integral_map (μ := (volume : Measure Sample)) ha.measurable.aemeasurable
      hm.aestronglyMeasurable
    rw [ha.map_eq] at eq
    simpa only [visit_add, h1, h2, zero_add, F] using eq.symm
  have hinner (p : Sample) : (∫ y, F y p) = 0 := by
    simp only [F, integral_const_mul, integral_add_right_eq_self f, hzero, mul_zero]
  simpa only [hinv, hinner, integral_const, probReal_univ, one_smul, smul_zero]
    using integral_integral_swap hi

private lemma second_moment (L : ℕ) {f : Torus → ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hzero : ∫ x, f x = 0) :
    let F := fun p : Sample => avg L p.2 f p.1 ^ 2
    Integrable F ∧ (∫ p, F p) ≤ ((L : ℝ) ^ 10)⁻¹ := by
  classical
  let term (u v : Fin 10 → Fin L) (p : Sample) := f (visit (word u) p) * f (visit (word v) p)
  have bound (u v : Fin 10 → Fin L) (p : Sample) : ‖term u v p‖ ≤ 1 := by
    simp only [term, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans (by rw [one_mul]; apply hb)
  have ht (u v) : Integrable (term u v) := by
    apply Integrable.of_bound _ 1 (Filter.Eventually.of_forall (bound u v))
    exact ((hf.comp (visit_measurable _)).mul (hf.comp (visit_measurable _))).aestronglyMeasurable
  have row (u) : Integrable (fun p => ∑ v, term u v p) :=
    integrable_finsetSum _ fun v _ => ht u v
  have row_le (u) : (∫ p, ∑ v, term u v p) ≤ 1 := by
    rw [integral_finsetSum _ (fun v _ => ht u v), Finset.sum_eq_single u]
    · simpa using integral_mono (ht u u) (integrable_const (1 : ℝ))
        (fun p => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using bound u u p))
    · intro v _ hv
      apply cancellation _ hf hb hzero
      intro h
      apply hv
      funext i
      apply Fin.ext
      exact_mod_cast (show ((v i).val : ℤ) = (u i).val from congrFun h.symm i)
    · simp
  dsimp only
  simp only [avg, mul_pow, sq (∑ _ : Fin 10 → Fin L, _), Finset.sum_mul_sum]
  change Integrable (fun p => (((L : ℝ) ^ 10)⁻¹) ^ 2 * ∑ u, ∑ v, term u v p) ∧
    (∫ p, (((L : ℝ) ^ 10)⁻¹) ^ 2 * ∑ u, ∑ v, term u v p) ≤ _
  refine ⟨(integrable_finsetSum _ (fun u _ => row u)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun u _ => row u)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => row_le u))
    (sq_nonneg _)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_one]
  by_cases h : L = 0
  · simp [h]
  rw [sq, inv_mul_cancel_right₀ (by positivity)]

/-- For a measurable target and a positive side length, the squared discrepancy integrated
over base points is integrable in the ten generators. Its expectation is at most the
reciprocal of the number of words. -/
theorem energy_estimate {L : ℕ} (hL : 0 < L) {A : Set Torus} (hA : MeasurableSet A) :
    Integrable (energy L A) ∧ (∫ g, energy L A g) ≤ ((L : ℝ) ^ 10)⁻¹ := by
  let f := fun x => hit A x - volume.real A
  have hf : Measurable f :=
    (measurable_one.indicator hA).sub measurable_const
  have hb (x) : ‖f x‖ ≤ 1 := by
    have hm : volume.real A ≤ 1 := measureReal_le_one
    have hn : 0 ≤ volume.real A := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_le]
    by_cases h : x ∈ A <;> simp [f, hit, h] <;> linarith
  have hz : ∫ x, f x = 0 := by
    unfold f hit
    have hI : Integrable (A.indicator (1 : Torus → ℝ)) :=
      (integrable_const (1 : ℝ)).indicator hA
    rw [integral_sub hI (integrable_const _),
      integral_indicator_one hA, integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨hi, he⟩ := second_moment L hf hb hz
  let F := fun p : Sample => avg L p.2 f p.1 ^ 2
  have eq : energy L A = fun g => ∫ x, F (x, g) := by
    funext g
    simp only [energy, F, f, avg_sub_const hL]
  rw [eq]
  exact ⟨hi.integral_prod_right, (integral_prod_symm F hi).symm.trans_le he⟩

end MathlibExt.Geometry.CircleSquaring
