/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KacSpitzer
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-! # Cyclic prefixes and discrete Gaussian and atomic bridges -/

open MeasureTheory ProbabilityTheory Set Finset Real Filter Topology
open scoped ProbabilityTheory ENNReal NNReal Fin.NatCast
namespace MathlibExtTest.Probability.KacSpitzer

private noncomputable abbrev G := gaussianReal 0 1
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ G)

-- In a two-step standard Gaussian bridge the only interior height has variance one half.
example : (∫ ω : ℕ → ℝ, partialSups (fun j : ℕ ↦ (∑ i ∈ range j, ω i) -
    j / 2 * (ω 0 + ω 1)) 2 ∂P) = 1 / (2 * √π) := by
  have hl (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) i).hasLaw
  have hi : iIndepFun (fun i : ℕ ↦ (Function.eval i : (ℕ → ℝ) → ℝ)) P :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have h := gaussian_tied_down_mean_maximum _ hi hl 2 (by decide)
  simp only [MathlibExt.Probability.RandomWalkTailMeasurability.randomWalkPartialSum,
    Nat.cast_ofNat, sum_range_succ, sum_range_zero, zero_add] at h
  rw [h]; norm_num; field_simp

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev μ := bernoulliMeasure (1 : ℝ) (-1) half
private noncomputable abbrev Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
private abbrev T (k : ℕ) (ω : ℕ → ℝ) := ∑ i ∈ range k, ω i
private noncomputable abbrev ν (k : ℕ) := Q.map (T k)
private abbrev B := T 2 ⁻¹' ({0} : Set ℝ)
private lemma ib (f : ℝ → ℝ) : (∫ x, f x ∂μ) = (f 1 + f (-1)) / 2 := by
  rw [integral_bernoulliMeasure]; simp [smul_eq_mul]; ring
private lemma int_step : Integrable id μ := by
  unfold μ; rw [bernoulliMeasure_def]
  apply Integrable.add_measure <;>
    exact (integrable_dirac (by norm_num)).smul_measure (by finiteness)
private lemma massp : μ.real {1} = 1 / 2 := by
  rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem half
    (measurableSet_singleton _) (by simp) (by norm_num)]
  norm_num [half, unitInterval.coe_toNNReal]
private lemma massn : μ.real {-1} = 1 / 2 := by
  rw [measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem half
    (measurableSet_singleton _) (by norm_num) (by simp)]
  norm_num [half, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

-- At the zero endpoint the positive maximum is one on (+1,-1) and zero on (-1,+1).
example : (∫ ω, partialSups (fun j ↦ T j ω) 2 ∂Q[|B]) = 1 / 2 := by
  have hi : iIndepFun (fun i : ℕ ↦ (Function.eval i : (ℕ → ℝ) → ℝ)) Q :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hl (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).hasLaw
  have hpair := (hi.indepFun (show (0 : ℕ) ≠ 1 by decide)).hasLaw_prod (hl 0) (hl 1)
  let E := {p : ℝ × ℝ | p.1 + p.2=0}
  have hE : MeasurableSet E := (measurable_fst.add measurable_snd) (measurableSet_singleton 0)
  have hb : Q.real B = 1 / 2 := by
    have he := hpair.measureReal_eq (p := (· ∈ E)) hE
    change Q.real {ω : ℕ → ℝ | ω 0 + ω 1 = 0} = (μ.prod μ).real E at he
    have heq : B = {ω : ℕ → ℝ | ω 0 + ω 1 = 0} := by ext ω; simp [B, T, sum_range_succ]
    rw [heq, he, ← integral_indicator_one hE]
    have hI : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).indicator hE
    rw [integral_prod _ hI]
    rw [ib]; have hv (x : ℝ) : (∫ y, E.indicator 1 (x, y) ∂μ) = μ.real {-x} := by
      have hx : (fun y ↦ E.indicator (1 : ℝ × ℝ → ℝ) (x, y)) = ({-x}:Set ℝ).indicator 1 := by
        funext y; by_cases hy : y = -x <;>
          simp_all [E, Set.indicator_apply, add_eq_zero_iff_eq_neg, eq_comm]
        intro h; apply hy; linarith
      rw [hx, integral_indicator_one (measurableSet_singleton _)]
    rw [hv, hv, neg_neg, massp, massn]; norm_num
  have hp : Q B ≠ 0 := (measureReal_ne_zero_iff).1 (hb ▸ (by norm_num : (1 / 2 : ℝ) ≠ 0))
  have h := iid_endpoint_mean_maximum _ measurable_pi_apply μ hl hi
    ((hl 0).integrable int_step) 2 {0} (measurableSet_singleton _) hp
  have h₀ : ν 0 = Measure.dirac 0 := by
    have he : T 0 = fun _ ↦ 0 := by funext ω; simp [T]
    rw [ν, he, Measure.map_const, measure_univ, one_smul]
  have h₁ : ν 1 = μ := by
    have he : T 1 = Function.eval 0 := by funext ω; simp [T, Function.eval]
    rw [ν, he]; exact (hl 0).map_eq
  have hpimg (x : ℝ) : (fun y ↦ x + y) ⁻¹' ({0} : Set ℝ) = {-x} := by
    ext y; change x + y = 0 ↔ y = -x
    constructor <;> intro <;> linarith
  have hn (x : ℝ) : max x 0 * (Measure.dirac (0 : ℝ)).real {-x} = 0 := by
    by_cases hx : x=0 <;> simp [hx, measureReal_def]
  change (∫ ω, partialSups (fun j ↦ T j ω) 2 ∂Q[|B]) =
    (∑ k ∈ range 2, (∫ x, max x 0 * (ν (2 - (k + 1))).real
      ((fun y ↦ x + y) ⁻¹' {0}) ∂ν (k + 1)) / (k + 1)) / Q.real B at h
  simp only [hpimg] at h; rw [h, hb]; simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, zero_add, div_one]
  simp_rw [h₀, h₁, hn, integral_zero, ib]; norm_num [massp, massn]

private noncomputable abbrev U := uniformOn (Set.univ : Set (Fin 3))
private def word : Fin 3 → ℝ := ![3,-2,-1]
private def C (i : ℕ) (a : Fin 3) := word (a + i)
private lemma avg (f : Fin 3 → ℝ) : (∫ a, f a ∂U) = (f 0 + f 1 + f 2) / 3 := by
  rw [integral_fintype (Integrable.of_finite)]; simp only [Fin.sum_univ_three,
    measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, smul_eq_mul]; ring

-- Uniformly rotate (3,-2,-1). The complete triple is cyclically invariant, but that
-- does not suffice for Kac's identity: the two-term prefix fails cyclic invariance.
example : (∀ r : Fin 3, IdentDistrib (fun a (i : Fin 3) ↦ C (i + r).val a)
    (fun a (i : Fin 3) ↦ C i.val a) U U) ∧
    (∫ a, partialSups (fun j : ℕ ↦ ∑ i ∈ range j, C i a) 3 ∂U) = 5 / 3 ∧
    (∑ k ∈ range 3, (∫ a, max (∑ i ∈ range (k + 1), C i a) 0 ∂U) / (k + 1)) = 3 / 2 := by
  constructor
  · intro r; let f (a : Fin 3) := a + r
    have hf : HasLaw f U U := by
      refine ⟨(measurable_of_countable _).aemeasurable, Measure.ext_of_singleton fun a ↦ ?_⟩
      have he : f ⁻¹' {a} = {a - r} := by
        ext b; change b + r = a ↔ b = a - r; exact eq_sub_iff_add_eq.symm
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), he]
      simp [U, uniformOn_univ]
    let g (a : Fin 3) (i : Fin 3) := C i.val a
    have hh := (hf.identDistrib HasLaw.id).comp (measurable_of_countable g)
    have he : g ∘ f = fun a (i : Fin 3) ↦ C (i + r).val a := by
      funext a i; simp [g, f, C, add_assoc, add_comm r i]
    rw [he] at hh; exact hh
  · have hs (f : ℕ → ℝ) (n : ℕ) : partialSups f (n + 1) = max (partialSups f n) (f (n + 1)) :=
      partialSups_succ _ _
    norm_num [avg, Finset.sum_range_succ, hs, partialSups_zero, C, word,
      Fin.add_def, Fin.val_natCast]

end MathlibExtTest.Probability.KacSpitzer
