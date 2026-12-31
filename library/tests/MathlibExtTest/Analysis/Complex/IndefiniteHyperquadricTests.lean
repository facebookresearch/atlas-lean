/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.IndefiniteHyperquadric
import Mathlib.Tactic.NormNum

/-!
# Tests for complex lines on an indefinite hyperquadric in `ℂ³`

Concrete checks exercising `Complex.complex_lines_on_indefinite_hyperquadric`:

1. At the concrete point `p = (1, 0, i) ∈ M`, the theorem supplies a smooth local defining
   function, Hermitian nondegenerate Levi pairing, and opposite-sign diagonal tangent vectors.
2. Concrete points on `L (π / 2)` and `L 0` lie in `M`.
3. The plane `P = {w = 0}` is genuinely analytic, contains every `L θ`, satisfies the
   theorem's `P ⊆ X` clause for `X = P`, and is not contained in `M`.
4. Single-line counterexample: the line `L 0 = {z₁ = z₂, w = 0}` is an analytic subset of `M`
   containing `L 0`, yet it does not contain `P`, showing that `L 0` alone does not suffice.
-/

namespace MathlibExtTest.Analysis.Complex.IndefiniteHyperquadric

open _root_.Complex
open MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MetaMathlibExt
open scoped ComplexConjugate Manifold ContDiff

private lemma isAnalyticSet_plane :
    IsAnalyticSet 3 (Coordinates 3) {z : Coordinates 3 | z 2 = 0} := by
  intro x
  refine ⟨⊤, trivial, by simp, 1,
    fun _ z => z 2, ?_, ?_⟩
  · intro _
    exact (EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).contDiff.contDiffOn
  · ext z
    simp

private lemma isAnalyticSet_lineZero :
    IsAnalyticSet 3 (Coordinates 3) {z : Coordinates 3 | z 0 = z 1 ∧ z 2 = 0} := by
  intro x
  let f : Fin 2 → Coordinates 3 → ℂ := fun i z =>
    if i = 0 then z 0 - z 1 else z 2
  refine ⟨⊤, trivial, by simp, 2, f, ?_, ?_⟩
  · intro i
    fin_cases i
    · change ContDiffOn ℂ ∞ (fun z : Coordinates 3 => z 0 - z 1) _
      exact ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).contDiff.sub
        (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3)).contDiff).contDiffOn
    · change ContDiffOn ℂ ∞ (fun z : Coordinates 3 => z 2) _
      exact (EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).contDiff.contDiffOn
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, TopologicalSpace.Opens.mem_top,
      true_and, extChartAt_model_space_eq_id, Fin.forall_fin_two, f]
    simp [sub_eq_zero]

-- Concrete point `p = (1, 0, i) ∈ M`: defining function, Hermiticity, nondegeneracy, signs.
example :
    let r := fun z : Coordinates 3 => ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im
    let p : Coordinates 3 := !₂[1, 0, I]
    let T := {v : Coordinates 3 | barDerivAlong (fun z => (r z : ℂ)) v p = 0}
    let B := fun u v : Coordinates 3 =>
      ∑ j, ∑ k, conj (u k) * complexHessian r p j k * v j
    r p = 0 ∧
    (∃ U, Manifold.IsLocalDefiningFunction 𝓘(ℝ, Coordinates 3) {z | r z < 0} p U r) ∧
    (∀ u ∈ T, ∀ v ∈ T, B u v = conj (B v u)) ∧
    (∀ u ∈ T, (∀ v ∈ T, B u v = 0) → u = 0) ∧
    (∃ v ∈ T, 0 < (B v v).re) ∧
    (∃ v ∈ T, (B v v).re < 0) := by
  have h := complex_lines_on_indefinite_hyperquadric
  have hp : ‖(!₂[(1 : ℂ), 0, I] : Coordinates 3) 0‖ ^ 2 -
      ‖(!₂[(1 : ℂ), 0, I] : Coordinates 3) 1‖ ^ 2 -
      ((!₂[(1 : ℂ), 0, I] : Coordinates 3) 2).im = 0 := by
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  obtain ⟨hdef, hherm, hndeg, hpos, hneg⟩ := h.1 !₂[1, 0, I] hp
  exact ⟨hp, hdef, hherm, hndeg, hpos, hneg⟩

-- Concrete line points lie in `M`: `(2i, 2, 0) ∈ L (π / 2)` and `(1+i, 1+i, 0) ∈ L 0`.
example :
    let r := fun z : Coordinates 3 => ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im
    r !₂[2 * I, 2, 0] = 0 ∧ r !₂[1 + I, 1 + I, 0] = 0 := by
  have hL := complex_lines_on_indefinite_hyperquadric.2.1
  have h1 : (!₂[2 * I, 2, 0] : Coordinates 3) ∈
      Set.range (fun s : ℂ => !₂[exp (I * ((Real.pi / 2 : ℝ) : ℂ)) * s, s, 0]) := by
    refine ⟨2, ?_⟩
    have hexp : exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hexp]
      ring
    · simp
    · simp
  have h2 : (!₂[1 + I, 1 + I, 0] : Coordinates 3) ∈
      Set.range (fun s : ℂ => !₂[exp (I * (0 : ℝ)) * s, s, 0]) :=
    ⟨1 + I, by simp⟩
  exact ⟨hL (Real.pi / 2) h1, hL 0 h2⟩

-- The plane `P = {w = 0}` is analytic, contains every `L θ`, satisfies `P ⊆ P` via the
-- theorem's `P ⊆ X` clause, and is not contained in `M`.
example :
    let r := fun z : Coordinates 3 => ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im
    let L := fun θ : ℝ => Set.range fun s : ℂ => !₂[exp (I * θ) * s, s, 0]
    let P := {z : Coordinates 3 | z 2 = 0}
    IsAnalyticSet 3 (Coordinates 3) P ∧
    (∀ θ, L θ ⊆ P) ∧
    P ⊆ P ∧
    ¬ (P ⊆ {z | r z = 0}) ∧
    ¬ ∃ X, IsAnalyticSet 3 (Coordinates 3) X ∧ X ⊆ {z | r z = 0} ∧ ∀ θ, L θ ⊆ X := by
  have h := complex_lines_on_indefinite_hyperquadric
  have hLP : ∀ θ : ℝ,
      Set.range (fun s : ℂ => !₂[exp (I * θ) * s, s, 0]) ⊆
        {z : Coordinates 3 | z 2 = 0} := by
    intro θ
    rintro _ ⟨s, rfl⟩
    simp [Matrix.cons_val_two]
  exact ⟨isAnalyticSet_plane, hLP, h.2.2.1 _ isAnalyticSet_plane hLP, h.2.2.2.1, h.2.2.2.2⟩

-- Single-line counterexample: the line `L 0 = {z₁ = z₂, w = 0}` is an analytic subset of `M`
-- containing `L 0`, yet `P ⊄ L 0` (witnessed by `(1, 0, 0)`), showing `L 0` alone is
-- insufficient.
example :
    let r := fun z : Coordinates 3 => ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im
    let L0 := Set.range fun s : ℂ => !₂[exp (I * (0 : ℝ)) * s, s, 0]
    let X := {z : Coordinates 3 | z 0 = z 1 ∧ z 2 = 0}
    let P := {z : Coordinates 3 | z 2 = 0}
    IsAnalyticSet 3 (Coordinates 3) X ∧
    X ⊆ {z | r z = 0} ∧
    L0 ⊆ X ∧
    ¬ (P ⊆ X) := by
  refine ⟨isAnalyticSet_lineZero, ?_, ?_, ?_⟩
  · intro z ⟨h01, hz2⟩
    simp [h01, hz2]
  · rintro _ ⟨s, rfl⟩
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · intro h
    have hmem : (!₂[(1 : ℂ), 0, 0] : Coordinates 3) ∈
        {z : Coordinates 3 | z 0 = z 1 ∧ z 2 = 0} := h (by simp)
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at hmem

end MathlibExtTest.Analysis.Complex.IndefiniteHyperquadric
