/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MorseInequalities
import MathlibExt.Geometry.Manifold.MorseInequalities.Homology
import MathlibExt.Geometry.Manifold.MorseInequalities.Handle
import MathlibExt.Geometry.Manifold.MorseExistence
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
import Mathlib.Geometry.Manifold.Instances.Sphere

open scoped Manifold ContDiff

open CategoryTheory AlgebraicTopology
open MathlibExt.Geometry.MorseTheoryShared
open MathlibExt.Geometry.Manifold.MorseTheoryWanted
open MathlibExt.Geometry.Manifold.MorseInequalities
open MathlibExt.Geometry.MorseInequalitiesWanted.Geometry.MorseInequalities

/-! ### Relative homology of pairs of subsets -/

-- Every pair $(X, X)$ is acyclic: the inclusion of $X$ into itself is an isomorphism.
example {M : Type} [TopologicalSpace M] (X : Set M) : IsAcyclicPair X X := fun k => by
  have : IsIso (TopPair.ofSubset (X := TopCat.of X) {x : X | (x : M) ∈ X}).map :=
    TopCat.isIso_of_bijective_of_isOpenMap _
      ⟨Subtype.val_injective, fun x => ⟨⟨x, x.2⟩, rfl⟩⟩
      (IsOpen.isOpenMap_subtype_val (by simp; exact @isOpen_univ _ _))
  exact (TopPair.HomologyTheoryData.IsExact.isZero_relative_of_isIso_map
    (singularHomologyIntData (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ)) k _).of_iso
    ((relativeSingularHomologyNatToIntIso (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) k).app _).symm

-- An acyclic pair has finite-dimensional relative homology and vanishing alternating sums.
example {M : Type} [TopologicalSpace M] {X A : Set M} (h : IsAcyclicPair X A) :
    HasFiniteRelHomology X A ∧ relAltSum X A 3 = 0 :=
  ⟨h.hasFiniteRelHomology, h.relAltSum_eq_zero 3⟩

-- A pair with the homology of $(D^2, S^1)$ contributes $(-1)^{k-2}$ from degree $2$ on.
example {M : Type} [TopologicalSpace M] {X A : Set M} (h : IsHandlePair X A 2) :
    relAltSum X A 1 = 0 ∧ relAltSum X A 2 = 1 ∧ relAltSum X A 3 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [h.relAltSum_eq] <;> norm_num

-- Subadditivity along a triple $A \subseteq B \subseteq X$ with $(X, B)$ acyclic.
example {M : Type} [TopologicalSpace M] {A B X : Set M} (hAB : A ⊆ B) (hBX : B ⊆ X)
    (hXB : IsAcyclicPair X B) (hBA : IsHandlePair B A 1) (k : ℕ) :
    relAltSum X A k ≤ if 1 ≤ k then (-1 : ℤ) ^ (k - 1) else 0 := by
  have h := (hasFiniteRelHomology_and_relAltSum_le_of_triple hAB hBX
    hXB.hasFiniteRelHomology hBA.hasFiniteRelHomology).2 k
  rwa [hXB.relAltSum_eq_zero, hBA.relAltSum_eq, zero_add] at h

-- The pair $(M, \emptyset)$ computes the Betti numbers of $M$.
example (M : Type) [TopologicalSpace M] :
    relAltSum (Set.univ : Set M) ∅ 1 = bettiNumber M 1 - bettiNumber M 0 := by
  simp [relAltSum_univ_empty, Finset.sum_range_succ]
  ring

/-! ### The Euclidean handle -/

-- In $\mathbb{R}^2$ with $d = 1$: $Q(y) = y_1^2 - y_0^2$.
example (y : EuclideanSpace ℝ (Fin 2)) :
    morseQuadratic 1 2 y = y 1 ^ 2 - y 0 ^ 2 := by
  rw [morseQuadratic_eq_morsePos_sub_morseNeg]
  simp [morsePos, morseNeg, Fin.sum_univ_two]

-- The smooth cutoff given by the existence lemma satisfies the hypotheses of the handle lemma,
-- so the handle in $\mathbb{R}^2$ of index $1$ is a handle pair of index $1$.
example : ∃ μ : ℝ → ℝ, IsHandlePair
    {y : EuclideanSpace ℝ (Fin 2) | morseNeg 1 2 y < 2 ∧ morsePos 1 2 y < 1 ∧
      morseQuadratic 1 2 y - μ (morseNeg 1 2 y + 2 * morsePos 1 2 y) ≤ -1}
    {y : EuclideanSpace ℝ (Fin 2) | morseNeg 1 2 y < 2 ∧ morsePos 1 2 y < 1 ∧
      morseQuadratic 1 2 y ≤ -1} 1 := by
  obtain ⟨μ, hμ, hμ0, -, -, hd⟩ := exists_morseCutoff (ε := 1) one_pos
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hanti : Antitone μ := antitone_of_deriv_nonpos hdiff fun r => (hd r).2
  have hmono : Monotone fun r => r + μ r :=
    monotone_of_deriv_nonneg (differentiable_id.add hdiff) fun r => by
      have h : HasDerivAt (fun x => x + μ x) (1 + deriv μ r) r :=
        (hasDerivAt_id' r).add (hdiff r).hasDerivAt
      rw [h.deriv]
      linarith [(hd r).1]
  refine ⟨μ, isHandlePair_morseHandle (by norm_num) one_pos one_lt_two one_pos hanti
    fun r hr => ?_⟩
  have := hmono hr
  simp only [zero_add] at this
  linarith

-- With a constant cutoff, the handle pair of index $1$ has alternating sums $1, -1, \dots$.
example (k : ℕ) : relAltSum
    {y : EuclideanSpace ℝ (Fin 2) | morseNeg 1 2 y < 2 ∧ morsePos 1 2 y < 1 ∧
      morseQuadratic 1 2 y - (fun _ => 1) (morseNeg 1 2 y + 2 * morsePos 1 2 y) ≤ -1}
    {y : EuclideanSpace ℝ (Fin 2) | morseNeg 1 2 y < 2 ∧ morsePos 1 2 y < 1 ∧
      morseQuadratic 1 2 y ≤ -1} (k + 1) = (-1) ^ k := by
  rw [(isHandlePair_morseHandle (d := 1) (n := 2) (by norm_num) one_pos one_lt_two one_pos
    antitone_const fun r hr => by linarith).relAltSum_eq]
  simp

/-! ### The Morse inequalities -/

-- At $k = 0$: a Morse function has at least $b_0$ minima.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f) :
    bettiNumber M 0 ≤ morseCount I f 0 := by
  have h := morse_inequality f hf 0
  simpa [alternatingPartialSum] using h

-- At $k = 1$ on the sphere $S^2$: $b_1 - b_0 \le c_1 - c_0$.
example (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (hf : IsMorseFunction (𝓡 2) f) :
    (bettiNumber (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 : ℤ) -
        bettiNumber (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 ≤
      morseCount (𝓡 2) f 1 - morseCount (𝓡 2) f 0 := by
  have h := morse_inequality f hf 1
  simp [alternatingPartialSum, Finset.sum_range_succ] at h
  linarith

-- The standing hypotheses on $M$ hold for every sphere, and every sphere carries a smooth
-- function with a quadratic normal form at each critical point. That normal-form notion of a
-- Morse function is a different definition from the hypothesis of `morse_inequality`; the
-- example below shows that hypothesis can be met.
example (n : ℕ) :
    CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsManifold (𝓡 n) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
        MathlibExt.Geometry.Manifold.ReebSphereWanted.IsMorseFunction (I := 𝓡 n) f :=
  ⟨inferInstance, inferInstance, inferInstance,
    MathlibExt.Geometry.Manifold.MorseExistenceWanted.morse_function_exists⟩

-- The hypotheses of the Morse inequalities are satisfiable: on the one-point space
-- $\mathbb{R}^0$ the zero function is a Morse function, with $b_0 \le c_0$.
example : bettiNumber (EuclideanSpace ℝ (Fin 0)) 0 ≤ morseCount 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
    (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) 0 := by
  have hf : IsMorseFunction 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) :=
    ⟨contMDiff_const, Set.toFinite _, fun x hx => ⟨hx, fun v _ => Subsingleton.elim v 0⟩⟩
  simpa [alternatingPartialSum] using morse_inequality _ hf 0
