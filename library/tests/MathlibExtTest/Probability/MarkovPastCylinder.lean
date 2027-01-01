/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovPastCylinder
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the last transition on a past cylinder

* The identity holds for the coordinates of path space under the path measure of a semigroup of
  Markov kernels on a compact metric space.
* If every transition tosses a fair coin, the states at times `1` and `2` are both `true` with
  probability `1 / 4`, and the identity fails at `t = s`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open MathlibExt.Probability.MarkovSemigroupProjective

namespace MathlibExtTest.Probability.MarkovPastCylinder

/-- Under the path measure, the coordinates at increasing times have the finite chain law. -/
private theorem coordinate_law {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (K : ℝ≥0 → Kernel E E) [∀ u, IsMarkovKernel (K u)]
    (hK : ∀ u v, K (u + v) = K v ∘ₖ K u) (x : E) (n : ℕ) (r : Fin (n + 1) → ℝ≥0)
    (hr : StrictMono r) :
    (pathMeasure K hK x).map (fun ω i => ω (r i)) = finiteChainLaw K x 0 r := by
  let J := Finset.univ.map ⟨r, hr.injective⟩
  have h (k : ℕ) (hk : J.card = k) :
      (pathMeasure K hK x).map (fun ω i => ω (J.orderEmbOfFin hk i)) =
        finiteChainLaw K x 0 (J.orderEmbOfFin hk) := by
    subst hk
    exact map_ordered_pathMeasure K hK x J
  rw [Finset.orderEmbOfFin_unique (s := J) (by simp [J]) (fun i => by simp [J]) hr]
  exact h _ _

/-- The coordinates of path space, for a semigroup of kernels on a compact metric space. -/
example {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (K : ℝ≥0 → Kernel E E) [∀ u, IsMarkovKernel (K u)] (hK : ∀ u v, K (u + v) = K v ∘ₖ K u)
    (x : E) {n : ℕ} {r : Fin (n + 1) → ℝ≥0} (hr : StrictMono r) {s t : ℝ≥0}
    (hs : r (Fin.last n) = s) (hst : s < t) {B : Set (Fin (n + 1) → E)} (hB : MeasurableSet B)
    {C : Set E} (hC : MeasurableSet C) :
    pathMeasure K hK x {ω | (fun i => ω (r i)) ∈ B ∧ ω t ∈ C} =
      ∫⁻ ω in {ω | (fun i => ω (r i)) ∈ B}, K (t - s) (ω s) C ∂pathMeasure K hK x :=
  measure_preimage_inter_eq_setLIntegral K x (X := fun u (ω : ℝ≥0 → E) => ω u)
    measurable_pi_apply (coordinate_law K hK x) hr hs hst hB hC

/-! ### Fair coins -/

/-- A fair coin. -/
private noncomputable def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

private theorem coin_true : coin {true} = 2⁻¹ := by simp [coin]

/-- The kernels that toss a fair coin, whatever the state and the time. -/
private noncomputable def coins (_ : ℝ≥0) : Kernel Bool Bool := Kernel.const Bool coin

private instance instIsMarkovKernelCoins (u : ℝ≥0) : IsMarkovKernel (coins u) := by
  unfold coins
  infer_instance

private theorem coins_add (u v : ℝ≥0) : coins (u + v) = coins v ∘ₖ coins u := by
  simp [coins, Kernel.const_comp']

/-- The path measure of these kernels. -/
private noncomputable abbrev law : Measure (ℝ≥0 → Bool) := pathMeasure coins coins_add true

/-- The identity for one past time `s` and the event that the state at `t` is `true`. -/
private theorem step {s t : ℝ≥0} (hst : s < t) (B : Set Bool) :
    law {ω | ω s ∈ B ∧ ω t = true} = 2⁻¹ * law {ω | ω s ∈ B} := by
  have h := measure_preimage_inter_eq_setLIntegral coins true
    (X := fun u (ω : ℝ≥0 → Bool) => ω u) measurable_pi_apply (coordinate_law coins coins_add true)
    (r := ![s]) (Fin.strictMono_iff_lt_succ.2 fun i => i.elim0) rfl hst (B := {z | z 0 ∈ B})
    (measurable_pi_apply 0 .of_discrete) (C := {true}) .of_discrete
  change law ({ω | ω s ∈ B} ∩ (fun ω => ω t) ⁻¹' {true}) = _
  simpa [coins, coin_true] using h

private theorem law_true {t : ℝ≥0} (ht : 0 < t) : law {ω | ω t = true} = 2⁻¹ := by
  simpa using step ht Set.univ

/-- The states at times `1` and `2` are both `true` with probability `1 / 4`. -/
example : law {ω | ω 1 = true ∧ ω 2 = true} = 4⁻¹ := by
  have h := step one_lt_two {true}
  simp only [Set.mem_singleton_iff, law_true one_pos] at h
  rw [h, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- The identity fails at `t = s`: the kernel at time `0` need not be the identity. -/
example : law {ω | ω 1 = true ∧ ω 1 = true} ≠
    ∫⁻ ω in {ω | ω 1 = true}, coins (1 - 1) (ω 1) {true} ∂law := by
  simp only [coins, Kernel.const_apply, coin_true, lintegral_const, and_self, law_true one_pos,
    Measure.restrict_apply_univ]
  intro h
  simpa using congrArg ENNReal.toReal h

end MathlibExtTest.Probability.MarkovPastCylinder
