/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.StrongLumpability

/-! # Tests for strong lumpability: the number of ones among two bits -/

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.FiniteMarkovChain

private def ones (x : Bool × Bool) : Fin 3 := (if x.1 then 1 else 0) + if x.2 then 1 else 0

private lemma ones_surjective : Function.Surjective ones := by decide

private abbrev V : Matrix (Bool × Bool) (Fin 3) ℝ :=
  Matrix.of fun x a => if ones x = a then 1 else 0

-- One of the two bits, chosen at random, changes.
private noncomputable def P : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.of fun x y => if (x.1 = y.1 ↔ x.2 = y.2) then 0 else 1 / 2

private noncomputable def P' : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1/2, 0, 1/2; 0, 1, 0]

private lemma stochastic : P ∈ rowStochastic ℝ (Bool × Bool) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun x y => ?_, fun x => ?_⟩
  · dsimp [P]; split_ifs <;> norm_num
  · obtain ⟨_ | _, _ | _⟩ := x <;> norm_num [P, Fintype.sum_prod_type]

private lemma lumped : P * V = V * P' := by
  ext x a
  obtain ⟨_ | _, _ | _⟩ := x <;> fin_cases a <;>
    norm_num [P, P', Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, ones]

-- The Markov property is written out for the pairs of bits, which are numbered in the proof.
example {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {X : ℕ → Ω → Bool × Bool} (hX : ∀ n, Measurable[ℱ n] (X n))
    (hP : ∀ n y, μ[fun ω => if X (n + 1) ω = y then (1 : ℝ) else 0 | ℱ n] =ᵐ[μ]
      fun ω => P (X n ω) y) (n : ℕ) :
    μ[fun ω => if ones (X (n + 1) ω) = 2 then (1 : ℝ) else 0 | ℱ n] =ᵐ[μ]
      fun ω => P' (ones (X n ω)) 2 := by
  let e : Bool × Bool ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  let R : StochasticMatrix 3 := ⟨fun i j => P (e.symm i) (e.symm j), fun _ _ => stochastic.1 _ _,
    fun _ => (e.symm.sum_comp _).trans (sum_row_of_mem_rowStochastic stochastic _)⟩
  have hR : IsFiniteMarkovChain (fun n ω => e (X n ω)) R ℱ μ :=
    ⟨fun n => Measurable.of_discrete.comp (hX n), fun n j => by
      simpa [R, ← Equiv.eq_symm_apply] using hP n (e.symm j)⟩
  obtain ⟨hs, h⟩ := ((strong_lumpability ones).1 ones_surjective).1 P P' stochastic lumped
  exact (h e (Equiv.refl _) R ⟨P', hs.1, sum_row_of_mem_rowStochastic hs⟩ (fun _ _ => by simp [R])
    (fun _ _ => rfl) hR).1.markov_prop n 2

private lemma rates : IsRateMatrix (P - 1) where
  nonneg_of_ne x y h := by simpa [h] using stochastic.1 x y
  sum_row x := by simp [sum_row_of_mem_rowStochastic stochastic, Matrix.one_apply]

-- The same changes at the times of a Poisson process of rate 1.
example (μ : PMF (Bool × Bool)) : ∃ hQ' : IsRateMatrix (P' - 1),
    (ctmcPathMeasure rates fun x => (μ x).toReal).map (fun x t => ones (x t)) =
      ctmcPathMeasure hQ' fun a => (μ.map ones a).toReal := by
  obtain ⟨hQ', -, h⟩ := ((strong_lumpability.{_, _, 0} ones).1 ones_surjective).2 (P - 1) (P' - 1)
    rates (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, lumped])
  exact ⟨hQ', (h μ).1⟩

-- When states with one image send different masses to a fiber, no matrix on the image works.
example : ¬ ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
    (Matrix.of fun x y => if (x.1, false) = y then 1 else 0 : Matrix (Bool × Bool) _ ℝ) * V =
      V * B := by
  rintro ⟨B, hB⟩
  have h := StrongLumpability.mul_eq_mul_iff.mp hB
  have h1 := h (true, false) 0
  have h2 := h (false, true) 0
  simp [ones] at h1 h2
  exact zero_ne_one (h1.trans h2.symm)

variable {S S' : Type*} [Fintype S] [Nonempty S] [DecidableEq S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [Fintype S'] [DecidableEq S'] [MeasurableSpace S']
  [DiscreteMeasurableSpace S']

-- The identity map: whether a sequence in a finite set is a Markov chain with a given matrix does
-- not depend on the numbering of the set.
example {M N : ℕ} {e : S ≃ Fin (M + 1)} {e' : S ≃ Fin (N + 1)} {R : StochasticMatrix M}
    {R' : StochasticMatrix N} (h : ∀ x y, R'.prob (e' x) (e' y) = R.prob (e x) (e y))
    {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {X : ℕ → Ω → S} (hX : IsFiniteMarkovChain (fun n ω => e (X n ω)) R ℱ μ) :
    IsFiniteMarkovChain (fun n ω => e' (X n ω)) R' ℱ μ := by
  let A : Matrix S S ℝ := Matrix.of fun x y => R.prob (e x) (e y)
  have hA : A ∈ rowStochastic ℝ S := mem_rowStochastic_iff_sum.mpr
    ⟨fun x y => R.nonneg _ _, fun x => (e.sum_comp _).trans (R.row_sum _)⟩
  have hV : (Matrix.of fun x a => if id x = a then (1 : ℝ) else 0) = (1 : Matrix S S ℝ) := by
    ext; simp [Matrix.one_apply]
  exact ((((strong_lumpability id).1 Function.surjective_id).1 A A hA
    (by rw [hV, mul_one, one_mul])).2 e e' R R' (fun _ _ => rfl) h hX).1

-- A map that is not surjective, as a map onto its image.
example (φ : S → S') (P : Matrix S S ℝ) (P' : Matrix (Set.range φ) (Set.range φ) ℝ)
    (hP : P ∈ rowStochastic ℝ S) :
    let W : Matrix S (Set.range φ) ℝ :=
      Matrix.of fun x a => if Set.rangeFactorization φ x = a then 1 else 0
    P * W = W * P' → P' ∈ rowStochastic ℝ (Set.range φ) := fun h =>
  (((strong_lumpability.{_, _, 0} _).1 Set.rangeFactorization_surjective).1 P P' hP h).1

-- Without surjectivity, `P'` and `Q'` can fail to be a stochastic matrix and a rate matrix.
example (φ : S → S') (hφ : ¬ Function.Surjective φ) :
    let W : Matrix S S' ℝ := Matrix.of fun x a => if φ x = a then 1 else 0
    (∃ P ∈ rowStochastic ℝ S, ∃ P', P * W = W * P' ∧ P' ∉ rowStochastic ℝ S') ∧
      ∃ Q, IsRateMatrix Q ∧ ∃ Q', Q * W = W * Q' ∧ ¬ IsRateMatrix Q' := by
  intro W
  obtain ⟨P', h, hP', -⟩ := (strong_lumpability.{_, _, 0} φ).2 hφ 1 1 (by simp)
  obtain ⟨Q', h', -, hQ'⟩ := (strong_lumpability.{_, _, 0} φ).2 hφ 0 0 (by simp)
  exact ⟨⟨1, one_mem _, P', h, hP'⟩, 0, ⟨by simp, by simp⟩, Q', h', hQ'⟩
