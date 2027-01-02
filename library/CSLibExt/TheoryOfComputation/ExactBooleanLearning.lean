/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.UniformBooleanExamples
public import MathlibExt.Analysis.Fourier.BooleanCube
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Probability.HoeffdingBounded

/-!
# Exact learning of Boolean functions of bounded Fourier degree

`Cslib.MachineLearning.ExactBooleanLearningWanted.lowDegreeIndices` selects Fourier indices.
`Cslib.MachineLearning.ExactBooleanLearningWanted.empiricalCoeff` estimates their coefficients,
and `Cslib.MachineLearning.ExactBooleanLearningWanted.roundedCoeff` rounds the estimates.
`Cslib.MachineLearning.ExactBooleanLearningWanted.reconstruction` forms the Fourier polynomial,
and `Cslib.MachineLearning.ExactBooleanLearningWanted.fourierLearner` predicts its sign.

## Main results

* `Cslib.MachineLearning.ExactBooleanLearningWanted.exact_learning_of_fourier_degree_le`
  states the exact recovery probability and the sample bounds for degree at most `k ≥ 1`.

## References

Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
§3.4, Theorem 3.36 and Exercises 1.11(b), 3.36, for exact learning and coefficient rounding.
The explicit sample and ceiling bounds are the quantitative formulation here, not bounds
stated in Theorem 3.36.
-/

@[expose] public section

namespace Cslib.MachineLearning.ExactBooleanLearningWanted

open BooleanCube MeasureTheory
open Cslib.MachineLearning.PACLearning
open scoped BigOperators NNReal ENNReal

/-- For natural numbers `n, k`, the family of subsets `S ⊆ {0, …, n-1}` with `|S| ≤ k`, including
the empty set. -/
def lowDegreeIndices (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k)

/-- For `m` labelled Boolean vectors `(x_j, y_j)` and a coordinate set `S`, the coefficient is
`m⁻¹ ∑_{j=1}^m σ(y_j) ∏_{i ∈ S} σ(x_{j,i})`, where `σ(true) = 1` and `σ(false) = -1`. It is zero
when `m = 0`. -/
noncomputable def empiricalCoeff (n m : ℕ) (data : LabeledSample (BoolCube n) Bool m)
    (S : Finset (Fin n)) : ℝ :=
  (∑ j : Fin m, cubeVal (data j).2 * cubeChi n S (data j).1) / (m : ℝ)

/-- Round low-degree estimates to the lattice of spacing `2 / 2^k = 2^(1-k)`;
assign zero to higher-degree coefficients. Mathlib's `round` breaks ties upward. -/
noncomputable def roundedCoeff (n k m : ℕ) (data : LabeledSample (BoolCube n) Bool m)
    (S : Finset (Fin n)) : ℝ :=
  if S.card ≤ k then
    (2 / (2 : ℝ) ^ k) * (round (empiricalCoeff n m data S / (2 / (2 : ℝ) ^ k)) : ℝ)
  else 0

/-- The Fourier polynomial reconstructed from the rounded coefficients. -/
noncomputable def reconstruction (n k m : ℕ) (data : LabeledSample (BoolCube n) Bool m)
    (x : BoolCube n) : ℝ :=
  ∑ S ∈ lowDegreeIndices n k, roundedCoeff n k m data S * cubeChi n S x

/-- Predict the sign of the reconstructed polynomial, choosing true at zero. -/
noncomputable def fourierLearner (n k m : ℕ) : Learner (BoolCube n) Bool m :=
  fun data x => by
    classical
    exact decide (0 ≤ reconstruction n k m data x)

private theorem lowDegreeIndices_card_le (n k : ℕ) :
    (lowDegreeIndices n k).card ≤ (n + 1) ^ k := by
  classical
  let decode (a : Fin k → Option (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∃ j, a j = some i)
  have hsurj : Set.SurjOn decode Set.univ (lowDegreeIndices n k) := by
    intro S hS
    have hcard : S.card ≤ k := (Finset.mem_filter.mp hS).2
    let a : Fin k → Option (Fin n) := fun j =>
      if h : j.val < S.card then some ((Finset.equivFin S).symm ⟨j.val, h⟩).val
      else none
    refine ⟨a, Set.mem_univ _, ?_⟩
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      dsimp [a] at hj
      split_ifs at hj with h
      · have he := Option.some.inj hj
        exact he ▸ ((Finset.equivFin S).symm ⟨j.val, h⟩).property
    · intro hi
      let t := Finset.equivFin S ⟨i, hi⟩
      refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hcard⟩, ?_⟩
      dsimp [a]
      simp [t.isLt, t]
  have h := Finset.card_le_card_of_surjOn (s := Finset.univ)
    (t := lowDegreeIndices n k) decode (by simpa only [Finset.coe_univ] using hsurj)
  simpa using h

private theorem scaled_round_eq (d x : ℝ) (z : ℤ) (hd : 0 < d)
    (hx : |x - d * (z : ℝ)| < d / 2) : d * (round (x / d) : ℝ) = d * z := by
  have hb := abs_lt.mp hx
  have hr : round (x / d) = z := by
    apply round_eq_iff.mpr
    constructor
    · rw [le_div_iff₀ hd]
      nlinarith [hb.1]
    · rw [div_lt_iff₀ hd]
      nlinarith [hb.2]
  rw [hr]

private theorem roundedCoeff_eq_of_close (n k m : ℕ)
    (f : BoolCube n → Bool) (s : Fin m → BoolCube n)
    (hf : MultilinearDegreeLE n (cubeVal ∘ f) k)
    (hg : ∀ S : Finset (Fin n), S.card ≤ k →
      ∃ z : ℤ, boolFourierCoeff n (cubeVal ∘ f) S = (2 / (2 : ℝ) ^ k) * z)
    (hc : ∀ S : Finset (Fin n), S.card ≤ k →
      |empiricalCoeff n m (fun j => (s j, f (s j))) S -
        boolFourierCoeff n (cubeVal ∘ f) S| < 1 / (2 : ℝ) ^ k) :
    ∀ S : Finset (Fin n), roundedCoeff n k m (fun j => (s j, f (s j))) S =
      boolFourierCoeff n (cubeVal ∘ f) S := by
  intro S
  by_cases hS : S.card ≤ k
  · obtain ⟨z, hz⟩ := hg S hS
    rw [roundedCoeff, ite_eq_left hS, hz]
    apply scaled_round_eq _ _ z (by positivity)
    have h := hc S hS
    rw [hz] at h
    convert h using 1; ring
  · rw [roundedCoeff, ite_eq_right hS, hf S (Nat.lt_of_not_ge hS)]

private theorem fourierLearner_eq_of_reconstruction (n k m : ℕ)
    (f : BoolCube n → Bool) (s : Fin m → BoolCube n)
    (hr : reconstruction n k m (fun j => (s j, f (s j))) = cubeVal ∘ f) :
    fourierLearner n k m (fun j => (s j, f (s j))) = f := by
  funext x
  simp only [fourierLearner, hr, Function.comp_apply]
  cases f x <;> norm_num [cubeVal]

private theorem isProbabilityMeasure_uniform_cube (n : ℕ) :
    IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n))) := by
  classical
  exact ⟨by
    simpa [Measure.uniformOfFinset_apply] using
      (ENNReal.div_self (a := (2 : ℝ≥0∞) ^ n) (by positivity) (by finiteness))⟩

private theorem coefficient_tail_bound (n m k : ℕ) (hm : 0 < m)
    (f : BoolCube n → Bool) (S : Finset (Fin n)) :
    (Measure.pi (fun _ : Fin m =>
      Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n)))).real
      {s : Fin m → BoolCube n | 1 / (2 : ℝ) ^ k ≤
        |empiricalCoeff n m (fun j => (s j, f (s j))) S -
          boolFourierCoeff n (cubeVal ∘ f) S|} ≤
      2 * Real.exp (-(m : ℝ) / (2 * (4 : ℝ) ^ k)) := by
  classical
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_cube n
  let P := Measure.pi (fun _ : Fin m => μ)
  let g : BoolCube n → ℝ := fun x => cubeVal (f x) * cubeChi n S x
  let Z : Fin m → (Fin m → BoolCube n) → ℝ := fun j s => g (s j)
  have hi : ProbabilityTheory.iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_pi (fun _ => Measurable.of_discrete.aemeasurable)
  have hg : ∀ x, g x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x
    have h1 := cubeVal_mul_self (f x)
    have h2 := cubeChi_mul_self n S x
    have h3 : g x * g x = 1 := by dsimp [g]; nlinarith
    exact ⟨by nlinarith [sq_nonneg (g x + 1)], by nlinarith [sq_nonneg (g x - 1)]⟩
  have hexp : ∀ j : Fin m, (∫ s, Z j s ∂P) = boolFourierCoeff n (cubeVal ∘ f) S := by
    intro j
    change (∫ s, g (s j) ∂P) = _
    rw [← integral_map (measurable_pi_apply j).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable),
      (measurePreserving_eval (fun _ : Fin m => μ) j).map_eq]
    rw [integral_fintype Integrable.of_finite]
    simp [μ, measureReal_def, boolFourierCoeff, g, div_eq_mul_inv,
      Finset.mul_sum, mul_comm]
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hi
    (fun _ => Measurable.of_discrete.aemeasurable)
    (fun j => Filter.Eventually.of_forall (fun s => hg (s j)))
    (t := 1 / (2 : ℝ) ^ k) (by positivity)
  have hmean : (1 / m : ℝ) * ∑ j : Fin m, ∫ s, Z j s ∂P =
      boolFourierCoeff n (cubeVal ∘ f) S := by
    simp only [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have he : -2 * (m : ℝ) * (1 / (2 : ℝ) ^ k) ^ 2 / (1 - -1 : ℝ) ^ 2 =
      -(m : ℝ) / (2 * (4 : ℝ) ^ k) := by
    have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    field_simp
    nlinarith [hpow]
  rw [hmean, he] at h
  simpa [P, μ, empiricalCoeff, Z, g, div_eq_mul_inv, mul_comm] using h

private theorem simultaneous_estimation (n k m : ℕ) (δ : ℝ≥0) (f : BoolCube n → Bool)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 2 * (4 : ℝ) ^ k * Real.log
      (2 * ((lowDegreeIndices n k).card : ℝ) / (δ : ℝ)) ≤ (m : ℝ)) :
    ENNReal.ofReal (1 - (δ : ℝ)) ≤
      Measure.pi (fun _ : Fin m =>
        Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n)))
        {s : Fin m → BoolCube n | ∀ S : Finset (Fin n), S.card ≤ k →
          |empiricalCoeff n m (fun j => (s j, f (s j))) S -
            boolFourierCoeff n (cubeVal ∘ f) S| < 1 / (2 : ℝ) ^ k} := by
  classical
  let N := (lowDegreeIndices n k).card
  have hN : 1 ≤ N := Finset.one_le_card.mpr ⟨∅, by simp [lowDegreeIndices]⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (0 : ℝ) < δ := hδ0
  have hd1 : (δ : ℝ) < 1 := hδ1
  have harg : 1 < 2 * (N : ℝ) / (δ : ℝ) := by
    rw [lt_div_iff₀ hd]
    nlinarith
  have hlog := Real.log_pos harg
  have hm0 : 0 < m := by
    have hp : (0 : ℝ) < 2 * (4 : ℝ) ^ k * Real.log (2 * (N : ℝ) / (δ : ℝ)) :=
      mul_pos (by positivity) hlog
    exact_mod_cast lt_of_lt_of_le hp hm
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_cube n
  let P := Measure.pi (fun _ : Fin m => μ)
  let bad (S : Finset (Fin n)) : Set (Fin m → BoolCube n) :=
    {s | 1 / (2 : ℝ) ^ k ≤ |empiricalCoeff n m (fun j => (s j, f (s j))) S -
      boolFourierCoeff n (cubeVal ∘ f) S|}
  let badAll := ⋃ S ∈ lowDegreeIndices n k, bad S
  have hb : P.real badAll ≤ (N : ℝ) *
      (2 * Real.exp (-(m : ℝ) / (2 * (4 : ℝ) ^ k))) := by
    calc P.real badAll ≤ ∑ S ∈ lowDegreeIndices n k, P.real (bad S) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ lowDegreeIndices n k,
          2 * Real.exp (-(m : ℝ) / (2 * (4 : ℝ) ^ k)) :=
        Finset.sum_le_sum (fun S _ => coefficient_tail_bound n m k hm0 f S)
      _ = _ := by simp [N, nsmul_eq_mul]
  have he : Real.exp (-(m : ℝ) / (2 * (4 : ℝ) ^ k)) ≤
      (2 * (N : ℝ) / (δ : ℝ))⁻¹ := by
    calc
      Real.exp (-(m : ℝ) / (2 * (4 : ℝ) ^ k)) ≤
          Real.exp (-Real.log (2 * (N : ℝ) / (δ : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        simpa [mul_assoc, mul_comm, mul_left_comm] using hm
      _ = _ := by rw [Real.exp_neg, Real.exp_log (lt_trans zero_lt_one harg)]
  have hbδ : P.real badAll ≤ (δ : ℝ) := by
    calc P.real badAll ≤ (N : ℝ) *
          (2 * Real.exp (-(m : ℝ) / (2 * (4 : ℝ) ^ k))) := hb
      _ ≤ (N : ℝ) * (2 * (2 * (N : ℝ) / (δ : ℝ))⁻¹) := by gcongr
      _ = (δ : ℝ) := by field_simp
  have hset : {s : Fin m → BoolCube n | ∀ S : Finset (Fin n), S.card ≤ k →
      |empiricalCoeff n m (fun j => (s j, f (s j))) S -
        boolFourierCoeff n (cubeVal ∘ f) S| < 1 / (2 : ℝ) ^ k} = badAllᶜ := by
    ext s
    simp [badAll, bad, lowDegreeIndices, not_le]
  change _ ≤ P _
  rw [← ofReal_measureReal (μ := P)]
  apply ENNReal.ofReal_le_ofReal
  rw [hset, measureReal_compl MeasurableSet.of_discrete]
  have hP : P.real Set.univ = 1 := by simp [measureReal_def]
  rw [hP]
  linarith

private theorem reconstruction_eq_of_coefficients (n k m : ℕ)
    (f : BoolCube n → Bool) (s : Fin m → BoolCube n)
    (hf : MultilinearDegreeLE n (cubeVal ∘ f) k)
    (hc : ∀ S : Finset (Fin n), roundedCoeff n k m (fun j => (s j, f (s j))) S =
      boolFourierCoeff n (cubeVal ∘ f) S) :
    reconstruction n k m (fun j => (s j, f (s j))) = cubeVal ∘ f := by
  classical
  funext x
  rw [reconstruction]
  have hE : (Finset.univ : Finset (Fin n)).powerset =
      (Finset.univ : Finset (Finset (Fin n))) := by ext S; simp
  calc
    (∑ S ∈ lowDegreeIndices n k,
      roundedCoeff n k m (fun j => (s j, f (s j))) S * cubeChi n S x) =
        ∑ S ∈ lowDegreeIndices n k, boolFourierCoeff n (cubeVal ∘ f) S * cubeChi n S x := by
      simp only [hc]
    _ = ∑ S : Finset (Fin n), boolFourierCoeff n (cubeVal ∘ f) S * cubeChi n S x := by
      rw [lowDegreeIndices, hE, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S.card ≤ k
      · simp [hS]
      · simp [hS, hf S (Nat.lt_of_not_ge hS)]
    _ = (cubeVal ∘ f) x := sum_boolFourierCoeff_mul_cubeChi (cubeVal ∘ f) x

/-- For an integer-valued function `b` on the cube and a coordinate set `S`, the sum of the Fourier
coefficients of `b` over the sets containing `S`, multiplied by `2^|S|`, is an integer. -/
private theorem two_pow_mul_sum_superset_mem (n : ℕ) (b : BoolCube n → ℝ)
    (hb : ∀ x, b x ∈ (Int.castRingHom ℝ).range) (S : Finset (Fin n)) :
    2 ^ S.card * ∑ T with S ⊆ T, boolFourierCoeff n b T ∈ (Int.castRingHom ℝ).range := by
  induction S using Finset.induction_on generalizing b with
  | empty => simpa [← sum_boolFourierCoeff_mul_cubeChi b, cubeChi] using hb fun _ => true
  | insert i S hi ih =>
    convert ih (fun x => b x - b (flipCoord x i)) (fun x => sub_mem (hb x) (hb _)) using 1
    simp only [boolFourierCoeff_sub b (fun x => b (flipCoord x i)), boolFourierCoeff_comp_flipCoord,
      Finset.card_insert_of_notMem hi, Finset.sum_filter, Finset.mul_sum, Finset.insert_subset_iff]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : i ∈ T <;> by_cases hS : S ⊆ T <;> simp [hT, hS]
    ring

/-- If `k ≥ 1` and the sign representation of a Boolean function `f` has Fourier degree at most
`k`, then each of its Fourier coefficients is an integer multiple of `2 / 2^k`. -/
private theorem coefficient_granularity (n k : ℕ) (hk : 1 ≤ k)
    (f : BoolCube n → Bool) (hf : MultilinearDegreeLE n (cubeVal ∘ f) k) (S : Finset (Fin n)) :
    ∃ z : ℤ, boolFourierCoeff n (cubeVal ∘ f) S = (2 / (2 : ℝ) ^ k) * z := by
  let b : BoolCube n → ℝ := fun x => if f x then 0 else 1
  have hco (T) : boolFourierCoeff n (cubeVal ∘ f) T =
      (if T = ∅ then 1 else 0) - 2 * boolFourierCoeff n b T := by
    rw [← boolFourierCoeff_const, ← boolFourierCoeff_const_mul, ← boolFourierCoeff_sub]
    congr 1; funext x
    cases h : f x <;> norm_num [b, h]
  have hint (T) : (2 : ℝ) ^ k * boolFourierCoeff n b T ∈ (Int.castRingHom ℝ).range := by
    induction T using WellFoundedGT.induction with
    | ind T ih =>
      by_cases hT : k < T.card
      · have h := hco T
        rw [hf T hT, ite_eq_right (Finset.card_pos.mp (by omega)).ne_empty] at h
        simp [show boolFourierCoeff n b T = 0 by linarith]
      · have h := mul_mem (pow_mem (ofNat_mem _ 2) (k - T.card)) (two_pow_mul_sum_superset_mem n b
          (fun x => by cases h : f x <;> simp [b, h]) T)
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (not_lt.mp hT), Finset.mul_sum,
          ← Finset.add_sum_erase _ _ (by simp : T ∈ _)] at h
        refine (add_mem_cancel_right (sum_mem fun U hU => ih U ?_)).mp h
        simp only [Finset.mem_erase, Finset.mem_filter] at hU
        exact hU.2.2.ssubset_of_ne hU.1.symm
  obtain ⟨z, hz⟩ := hint S
  refine ⟨(if S = ∅ then 2 ^ (k - 1) else 0) - z, ?_⟩
  have hp : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [eq_intCast] at hz
  push_cast
  rw [hco, hz, mul_sub]
  split_ifs <;> field_simp <;> linarith

private theorem recovery_of_close (n k m : ℕ) (hk : 1 ≤ k)
    (f : BoolCube n → Bool) (s : Fin m → BoolCube n)
    (hf : MultilinearDegreeLE n (cubeVal ∘ f) k)
    (hc : ∀ S : Finset (Fin n), S.card ≤ k →
      |empiricalCoeff n m (fun j => (s j, f (s j))) S -
        boolFourierCoeff n (cubeVal ∘ f) S| < 1 / (2 : ℝ) ^ k) :
    (∀ S : Finset (Fin n), roundedCoeff n k m (fun j => (s j, f (s j))) S =
      boolFourierCoeff n (cubeVal ∘ f) S) ∧
    reconstruction n k m (fun j => (s j, f (s j))) = cubeVal ∘ f ∧
    fourierLearner n k m (fun j => (s j, f (s j))) = f := by
  have hcoeff := roundedCoeff_eq_of_close n k m f s hf
    (fun S _ => coefficient_granularity n k hk f hf S) hc
  have hr := reconstruction_eq_of_coefficients n k m f s hf hcoeff
  exact ⟨hcoeff, hr, fourierLearner_eq_of_reconstruction n k m f s hr⟩

private theorem zero_dimension_learns (k : ℕ) (hk : 1 ≤ k) (δ : ℝ≥0) :
    LearnsUniformExamples (fourierLearner 0 k 1)
      {f | MultilinearDegreeLE 0 (cubeVal ∘ f) k} 0 δ := by
  classical
  intro f hf
  have hs (s : Fin 1 → BoolCube 0) :
      fourierLearner 0 k 1 (fun j => (s j, f (s j))) = f := by
    apply (recovery_of_close 0 k 1 hk f s hf ?_).2.2
    intro S _
    have hS : S = ∅ := by ext i; exact Fin.elim0 i
    subst S
    have hconst (x : BoolCube 0) : f x = f (s 0) := congrArg f (Subsingleton.elim _ _)
    simp [empiricalCoeff, boolFourierCoeff, hconst]
  simp [hs, trueError]

private theorem learns_of_exact_probability (n m : ℕ) (δ : ℝ≥0) (hδ1 : δ < 1)
    (A : Learner (BoolCube n) Bool m) (C : ConceptClass (BoolCube n) Bool)
    (hA : ∀ f ∈ C, ENNReal.ofReal (1 - (δ : ℝ)) ≤
      Measure.pi (fun _ : Fin m =>
        Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n)))
        {s : Fin m → BoolCube n | A (fun j => (s j, f (s j))) = f}) :
    LearnsUniformExamples A C 0 δ := by
  classical
  intro f hf
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_cube n
  let P := Measure.pi (fun _ : Fin m => μ)
  let good := {s : Fin m → BoolCube n | A (fun j => (s j, f (s j))) = f}
  let bad := {s : Fin m → BoolCube n | (0 : ℝ≥0∞) <
    trueError μ f (A (fun j => (s j, f (s j))))}
  have hp : 1 - (δ : ℝ) ≤ P.real good := by
    have ha : ENNReal.ofReal (1 - (δ : ℝ)) ≤ P good := hA f hf
    have h := ENNReal.toReal_mono (by finiteness) ha
    have hd : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr hδ1.le
    simpa only [measureReal_def, ENNReal.toReal_ofReal hd] using h
  have hsub : bad ⊆ goodᶜ := by
    intro s hs hgood
    change A (fun j => (s j, f (s j))) = f at hgood
    change (0 : ℝ≥0∞) < trueError μ f (A (fun j => (s j, f (s j)))) at hs
    rw [hgood] at hs
    simp [trueError] at hs
  have hb : P.real bad ≤ (δ : ℝ) := by
    calc P.real bad ≤ P.real goodᶜ := measureReal_mono hsub
      _ = 1 - P.real good := by rw [measureReal_compl MeasurableSet.of_discrete]; simp
      _ ≤ (δ : ℝ) := by linarith
  change P bad ≤ (δ : ℝ≥0∞)
  calc P bad = ENNReal.ofReal (P.real bad) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hb
    _ = (δ : ℝ≥0∞) := by simp

/-- **Exact learning of Boolean functions of Fourier degree at most `k`.** For `k ≥ 1`
and `0 < δ < 1`, let `N` count the Fourier indices of size at most `k`. First, `N ≤ (n+1)^k`.
With at least `2 * 4^k * log (2N/δ)` independent uniform examples labeled by any target whose sign
representation has Fourier degree at most `k`, all empirical low-degree coefficients
are strictly within `2^(-k)` of their true values with probability at least `1 - δ`.
On the same event, lattice rounding recovers every Fourier coefficient, reconstruction
equals the target's sign representation, and the learner returns the target exactly.
Thus the class is learned with error zero and failure probability at most `δ`.

The final conjunct gives a sample size `m` with
`m ≤ ⌈4 * 4^k * (k * log (n+1) + log (1/δ))⌉` and `m ≤ 4 * 4^k * (k * log (n+1) + log (1/δ)) + 1`
for which the learner learns the class with error zero and failure probability at most `δ`,
that is `O(1 + 4^k * (k * log (n+1) + log (1/δ)))` examples. No condition `k ≤ n` is imposed.

Source: Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
§3.4, Theorem 3.36 and Exercises 1.11(b), 3.36, for exact learning and coefficient rounding.
The explicit sample and ceiling bounds are the quantitative formulation here, not bounds
stated in Theorem 3.36.
-/
public theorem exact_learning_of_fourier_degree_le (n k : ℕ) (hk : 1 ≤ k)
    (δ : ℝ≥0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let N := (lowDegreeIndices n k).card
    N ≤ (n + 1) ^ k ∧
    (∀ m : ℕ, 2 * (4 : ℝ) ^ k * Real.log (2 * (N : ℝ) / (δ : ℝ)) ≤ (m : ℝ) →
      (∀ f : BoolCube n → Bool, MultilinearDegreeLE n (cubeVal ∘ f) k →
        ENNReal.ofReal (1 - (δ : ℝ)) ≤
          Measure.pi (fun _ : Fin m =>
            Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n)))
            {s : Fin m → BoolCube n |
              (∀ S : Finset (Fin n), S.card ≤ k →
                |empiricalCoeff n m (fun j => (s j, f (s j))) S -
                  boolFourierCoeff n (cubeVal ∘ f) S| < 1 / (2 : ℝ) ^ k) ∧
              (∀ S : Finset (Fin n),
                roundedCoeff n k m (fun j => (s j, f (s j))) S =
                  boolFourierCoeff n (cubeVal ∘ f) S) ∧
              reconstruction n k m (fun j => (s j, f (s j))) = cubeVal ∘ f ∧
              fourierLearner n k m (fun j => (s j, f (s j))) = f}) ∧
      LearnsUniformExamples (fourierLearner n k m)
        {f | MultilinearDegreeLE n (cubeVal ∘ f) k} 0 δ) ∧
    (∃ m : ℕ,
      m ≤ ⌈4 * (4 : ℝ) ^ k *
        ((k : ℝ) * Real.log (n + 1) + Real.log (1 / (δ : ℝ)))⌉₊ ∧
      (m : ℝ) ≤ 4 * (4 : ℝ) ^ k *
        ((k : ℝ) * Real.log (n + 1) + Real.log (1 / (δ : ℝ))) + 1 ∧
      LearnsUniformExamples (fourierLearner n k m)
        {f | MultilinearDegreeLE n (cubeVal ∘ f) k} 0 δ)
    := by
  have hprob (m : ℕ) (hm : 2 * (4 : ℝ) ^ k * Real.log
      (2 * ((lowDegreeIndices n k).card : ℝ) / (δ : ℝ)) ≤ (m : ℝ))
      (f : BoolCube n → Bool) (hf : MultilinearDegreeLE n (cubeVal ∘ f) k) :
      ENNReal.ofReal (1 - (δ : ℝ)) ≤
        Measure.pi (fun _ : Fin m =>
          Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n)))
          {s : Fin m → BoolCube n |
            (∀ S : Finset (Fin n), S.card ≤ k →
              |empiricalCoeff n m (fun j => (s j, f (s j))) S -
                boolFourierCoeff n (cubeVal ∘ f) S| < 1 / (2 : ℝ) ^ k) ∧
            (∀ S : Finset (Fin n), roundedCoeff n k m (fun j => (s j, f (s j))) S =
              boolFourierCoeff n (cubeVal ∘ f) S) ∧
            reconstruction n k m (fun j => (s j, f (s j))) = cubeVal ∘ f ∧
            fourierLearner n k m (fun j => (s j, f (s j))) = f} := by
    apply (simultaneous_estimation n k m δ f hδ0 hδ1 hm).trans
    apply measure_mono
    intro s hs
    exact ⟨hs, recovery_of_close n k m hk f s hf hs⟩
  have hlearn (m : ℕ) (hm : 2 * (4 : ℝ) ^ k * Real.log
      (2 * ((lowDegreeIndices n k).card : ℝ) / (δ : ℝ)) ≤ (m : ℝ)) :
      LearnsUniformExamples (fourierLearner n k m)
        {f | MultilinearDegreeLE n (cubeVal ∘ f) k} 0 δ := by
    apply learns_of_exact_probability n m δ hδ1
    intro f hf
    apply (hprob m hm f hf).trans
    exact measure_mono (fun _ hs => hs.2.2.2)
  refine ⟨lowDegreeIndices_card_le n k, fun m hm => ⟨hprob m hm, hlearn m hm⟩, ?_⟩
  have hd : (0 : ℝ) < δ := hδ0
  have hd1 : (δ : ℝ) < 1 := hδ1
  have hlogδ : 0 < Real.log (1 / (δ : ℝ)) :=
    Real.log_pos ((lt_div_iff₀ hd).mpr (by simpa using hd1))
  let B := 4 * (4 : ℝ) ^ k * ((k : ℝ) * Real.log (n + 1) + Real.log (1 / (δ : ℝ)))
  have hB : 0 < B := by
    have hnlog : 0 ≤ Real.log (n + 1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos (by positivity) hlogδ)
  by_cases hn : n = 0
  · subst n
    refine ⟨1, ?_, ?_, zero_dimension_learns k hk δ⟩
    · exact Nat.ceil_pos.mpr hB
    · simpa only [Nat.cast_one] using (show (1 : ℝ) ≤ B + 1 by linarith)
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let N := (lowDegreeIndices n k).card
    have hN : 1 ≤ N := Finset.one_le_card.mpr ⟨∅, by simp [lowDegreeIndices]⟩
    have hNr : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
    have hcard : (N : ℝ) ≤ (n + 1 : ℝ) ^ k := by
      exact_mod_cast lowDegreeIndices_card_le n k
    have hlogN : Real.log (N : ℝ) ≤ (k : ℝ) * Real.log (n + 1) := by
      have h := Real.log_le_log hNr hcard
      simpa [Real.log_pow] using h
    have hlog2 : Real.log 2 ≤ (k : ℝ) * Real.log (n + 1) := by
      calc Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log (by norm_num) (by
          exact_mod_cast Nat.add_le_add_right hn1 1)
        _ ≤ (k : ℝ) * Real.log (n + 1) :=
          le_mul_of_one_le_left
            (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)))
            (by exact_mod_cast hk)
    rw [Real.log_div one_ne_zero hd.ne', Real.log_one] at hlogδ
    have hlog : Real.log (2 * (N : ℝ) / (δ : ℝ)) ≤
        2 * ((k : ℝ) * Real.log (n + 1) + Real.log (1 / (δ : ℝ))) := by
      rw [Real.log_div (by positivity) hd.ne', Real.log_mul (by norm_num) hNr.ne',
        Real.log_div one_ne_zero hd.ne', Real.log_one]
      linarith
    have hbound : 2 * (4 : ℝ) ^ k * Real.log (2 * (N : ℝ) / (δ : ℝ)) ≤ B := by
      convert mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (4 : ℝ) ^ k by positivity)
        using 1; dsimp [B]; ring
    refine ⟨⌈B⌉₊, le_rfl, (Nat.ceil_lt_add_one hB.le).le, ?_⟩
    exact hlearn ⌈B⌉₊ (hbound.trans (Nat.le_ceil B))

end Cslib.MachineLearning.ExactBooleanLearningWanted
