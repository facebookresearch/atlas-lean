/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.SetCoverDeterministicRounding
public meta import CSLibExt.Algorithms.Lean.Approximation.SetCoverDeterministicRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for deterministic set-cover rounding

The first section restates Lemma 1.5, Theorem 1.6 and the end-to-end theorem with their own
hypotheses. The worked examples are: an empty ground set, where the maximum frequency is zero and
the cost bound fails; the vertex cover of a triangle, frequency two, where the inclusive threshold
keeps all three vertices and the strict threshold keeps none; and one element in two sets, where
the factor two is attained and thresholding at one over the largest set size keeps nothing. From
these we derive that four variants are false. The last section runs the threshold step on the
triangle and checks its tick count.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Approximation.SetCoverDeterministicRoundingTests

open Finset Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
  Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
  Cslib.Algorithms.Lean.Approximation.SetCoverDeterministicRounding

instance {E J : Type*} [Fintype E] [DecidableEq E] (p : Problem E J) :
    DecidablePred p.Covers :=
  fun I => inferInstanceAs (Decidable (∀ i, ∃ j ∈ I, i ∈ p.family j))

/-! ### Statements -/

example {E J : Type*} [Fintype E] [Fintype J] [DecidableEq E] {p : Problem E J} {x : J → ℝ}
    {f : ℕ} (hf : p.frequency ≤ f) (hx : p.FractionalCover x) :
    p.Covers (thresholdSet x f) :=
  covers_thresholdSet hf hx

example {E J : Type*} [Finite E] [Fintype J] [DecidableEq E] {p : Problem E J} {x : J → ℝ}
    {f : ℕ} (hf : 0 < f) (hw : ∀ j, 0 ≤ p.weight j) (hx : p.FractionalCover x)
    (hmin : ∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j)
    {I : Finset J} (hI : p.Covers I) : p.cost (thresholdSet x f) ≤ f * p.cost I :=
  cost_thresholdSet_le hf hw hx hmin hI

example {E J : Type*} [Fintype E] [Fintype J] [DecidableEq E] [Nonempty E] (p : Problem E J)
    (hw : ∀ j, 0 ≤ p.weight j) (hS : ∀ i, ∃ j, i ∈ p.family j) :
    ∃ x : J → ℝ, p.FractionalCover x ∧
      (∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j) ∧
      ∑ j, p.weight j * x j = p.relaxationValue ∧ 0 < p.frequency ∧
      p.Covers (thresholdSet x p.frequency) ∧
      p.cost (thresholdSet x p.frequency) ≤ p.frequency * p.relaxationValue ∧
      (∀ I, p.Covers I → p.cost (thresholdSet x p.frequency) ≤ p.frequency * p.cost I) ∧
      p.cost (thresholdSet x p.frequency) ≤ p.frequency * p.optimum :=
  exists_lpRounding p hw hS

/-! ### An empty ground set: the maximum frequency must be positive -/

/-- No elements and one set of weight one. -/
def emptyGround : Problem Empty Unit := ⟨fun _ => ∅, fun _ => 1⟩

/-- The zero vector is an optimal fractional cover and the maximum frequency is zero; the threshold
`1 / 0 = 0` keeps the set, while the empty index set is a cover, so the cost `1` exceeds
`0 * 0`. -/
theorem emptyGround_boundary :
    emptyGround.frequency = 0 ∧ emptyGround.FractionalCover (fun _ => 0) ∧
      (∀ y, emptyGround.FractionalCover y →
        ∑ j, emptyGround.weight j * (fun _ => (0 : ℝ)) j ≤ ∑ j, emptyGround.weight j * y j) ∧
      thresholdSet (fun _ : Unit => (0 : ℝ)) emptyGround.frequency = univ ∧
      emptyGround.Covers ∅ ∧
      ¬ emptyGround.cost (thresholdSet (fun _ : Unit => (0 : ℝ)) emptyGround.frequency) ≤
        emptyGround.frequency * emptyGround.cost ∅ := by
  have hf : emptyGround.frequency = 0 := by simp [Problem.frequency]
  have hthr : thresholdSet (fun _ : Unit => (0 : ℝ)) 0 = univ := by
    ext; simp [thresholdSet]
  rw [hf, hthr]
  refine ⟨rfl, ⟨fun _ => le_rfl, fun i => i.elim⟩, fun y hy => ?_, rfl, fun i => i.elim, ?_⟩
  · simpa [emptyGround] using hy.1 ()
  · simp [Problem.cost, emptyGround]

/-- Without `0 < f` the cost bound of Theorem 1.6 is false. -/
example : ¬ ∀ (p : Problem Empty Unit) (x : Unit → ℝ), (∀ j, 0 ≤ p.weight j) →
    p.FractionalCover x →
    (∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j) →
    ∀ I, p.Covers I → p.cost (thresholdSet x p.frequency) ≤ p.frequency * p.cost I := by
  intro h
  obtain ⟨-, hx, hmin, -, hI, hfail⟩ := emptyGround_boundary
  exact hfail (h _ _ (fun _ => zero_le_one) hx hmin _ hI)

/-! ### The triangle: frequency two, inclusive versus strict threshold -/

/-- Vertex cover of a triangle as set cover: the elements are the edges `0 = {0, 1}`,
`1 = {1, 2}` and `2 = {2, 0}`, the set of vertex `j` holds the edges at `j`, unit weights. -/
def triangle : Problem (Fin 3) (Fin 3) := ⟨![{0, 2}, {0, 1}, {1, 2}], fun _ => 1⟩

theorem triangle_frequency : triangle.frequency = 2 := by decide

theorem triangle_halves_optimal :
    triangle.FractionalCover (fun _ => 1 / 2) ∧
      (∀ y, triangle.FractionalCover y →
        ∑ j, triangle.weight j * (fun _ => (1 : ℝ) / 2) j ≤ ∑ j, triangle.weight j * y j) ∧
      ∑ j, triangle.weight j * (fun _ => (1 : ℝ) / 2) j = 3 / 2 := by
  have e0 : ({j | (0 : Fin 3) ∈ triangle.family j} : Finset (Fin 3)) = {0, 1} := by decide
  have e1 : ({j | (1 : Fin 3) ∈ triangle.family j} : Finset (Fin 3)) = {1, 2} := by decide
  have e2 : ({j | (2 : Fin 3) ∈ triangle.family j} : Finset (Fin 3)) = {0, 2} := by decide
  have hval : ∑ j, triangle.weight j * (fun _ => (1 : ℝ) / 2) j = 3 / 2 := by
    simp [triangle]; norm_num
  have g0 : 1 ≤ ∑ j with (0 : Fin 3) ∈ triangle.family j, (fun _ => (1 : ℝ) / 2) j := by
    rw [e0, sum_pair (by decide)]; norm_num
  have g1 : 1 ≤ ∑ j with (1 : Fin 3) ∈ triangle.family j, (fun _ => (1 : ℝ) / 2) j := by
    rw [e1, sum_pair (by decide)]; norm_num
  have g2 : 1 ≤ ∑ j with (2 : Fin 3) ∈ triangle.family j, (fun _ => (1 : ℝ) / 2) j := by
    rw [e2, sum_pair (by decide)]; norm_num
  refine ⟨⟨fun _ => by norm_num, fun i => ?_⟩, fun y hy => ?_, hval⟩
  · fin_cases i
    exacts [g0, g1, g2]
  · have h0 := hy.2 0
    have h1 := hy.2 1
    have h2 := hy.2 2
    rw [e0, sum_pair (by decide)] at h0
    rw [e1, sum_pair (by decide)] at h1
    rw [e2, sum_pair (by decide)] at h2
    rw [hval]
    simp only [triangle, Fin.sum_univ_three, one_mul]
    linarith

/-- The inclusive threshold at `1 / 2` keeps all three vertices, a cover of cost `3`; every cover
costs at least `2` and `{0, 1}` costs `2`, so `3 ≤ 2 * 2`. The strict threshold `1 / 2 < x j`
keeps no vertex and covers no edge. -/
theorem triangle_threshold :
    thresholdSet (fun _ : Fin 3 => (1 : ℝ) / 2) 2 = univ ∧
      triangle.Covers (thresholdSet (fun _ : Fin 3 => (1 : ℝ) / 2) 2) ∧
      triangle.cost (thresholdSet (fun _ : Fin 3 => (1 : ℝ) / 2) 2) = 3 ∧
      triangle.Covers {0, 1} ∧ triangle.cost {0, 1} = 2 ∧
      (∀ I, triangle.Covers I → 2 ≤ triangle.cost I) ∧
      ({j | (1 : ℝ) / 2 < (fun _ : Fin 3 => (1 : ℝ) / 2) j} : Finset (Fin 3)) = ∅ ∧
      ¬ triangle.Covers {j | (1 : ℝ) / 2 < (fun _ : Fin 3 => (1 : ℝ) / 2) j} := by
  have hthr : thresholdSet (fun _ : Fin 3 => (1 : ℝ) / 2) 2 = univ := by
    ext; simp [thresholdSet]
  have hstrict : ({j | (1 : ℝ) / 2 < (fun _ : Fin 3 => (1 : ℝ) / 2) j} : Finset (Fin 3)) = ∅ := by
    ext; simp
  have hcard : ∀ I : Finset (Fin 3), triangle.Covers I → 2 ≤ I.card := by decide
  rw [hthr, hstrict]
  refine ⟨rfl, by decide, by simp [Problem.cost, triangle], by decide, ?_, fun I hI => ?_, rfl,
    by decide⟩
  · simp [Problem.cost, triangle]
  · simp only [Problem.cost, triangle, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard I hI

/-- The guarantee on the triangle: `cost_thresholdSet_le` with `f = 2` and the cover `{0, 1}`. -/
example : triangle.cost (thresholdSet (fun _ : Fin 3 => (1 : ℝ) / 2) triangle.frequency) ≤
    triangle.frequency * triangle.cost {0, 1} :=
  cost_thresholdSet_le (by decide) (fun _ => zero_le_one) triangle_halves_optimal.1
    triangle_halves_optimal.2.1 triangle_threshold.2.2.2.1

/-- The strict threshold `1 / f < x j` need not give a cover, even for an optimal `x`. -/
example : ¬ ∀ (p : Problem (Fin 3) (Fin 3)) (x : Fin 3 → ℝ), p.FractionalCover x →
    (∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j) →
    p.Covers {j | (1 : ℝ) / p.frequency < x j} := by
  intro h
  have := h triangle _ triangle_halves_optimal.1 triangle_halves_optimal.2.1
  rw [triangle_frequency] at this
  exact triangle_threshold.2.2.2.2.2.2.2 (by exact_mod_cast this)

/-! ### One element in two sets: tightness and the largest set size -/

/-- One element lying in two sets of weight one. -/
def pair : Problem Unit (Fin 2) := ⟨fun _ => {()}, fun _ => 1⟩

/-- The maximum frequency is two and the constant `1 / 2` vector is optimal with value one. The
threshold at `1 / 2` keeps both sets (cost `2`), a single set is a cover of cost `1` and every
cover costs at least `1`: the factor `f` of Theorem 1.6 is attained. Every set has one element,
and the threshold at one over the largest set size, `1 / 1`, keeps no set. -/
theorem pair_tight :
    pair.frequency = 2 ∧ pair.FractionalCover (fun _ => 1 / 2) ∧
      (∀ y, pair.FractionalCover y →
        ∑ j, pair.weight j * (fun _ => (1 : ℝ) / 2) j ≤ ∑ j, pair.weight j * y j) ∧
      pair.cost (thresholdSet (fun _ : Fin 2 => (1 : ℝ) / 2) 2) = 2 ∧
      pair.Covers {0} ∧ pair.cost {0} = 1 ∧ (∀ I, pair.Covers I → 1 ≤ pair.cost I) ∧
      (∀ j, (pair.family j).card = 1) ∧ thresholdSet (fun _ : Fin 2 => (1 : ℝ) / 2) 1 = ∅ ∧
      ¬ pair.Covers (thresholdSet (fun _ : Fin 2 => (1 : ℝ) / 2) 1) := by
  have h2 : thresholdSet (fun _ : Fin 2 => (1 : ℝ) / 2) 2 = univ := by
    ext; simp [thresholdSet]
  have h1 : thresholdSet (fun _ : Fin 2 => (1 : ℝ) / 2) 1 = ∅ := by
    ext; simp [thresholdSet]; norm_num
  rw [h2, h1]
  refine ⟨by decide, ⟨fun _ => by norm_num, fun _ => ?_⟩, fun y hy => ?_,
    by simp [Problem.cost, pair], by decide, by simp [Problem.cost, pair],
    fun I hI => ?_, fun _ => card_singleton _, rfl, by decide⟩
  · simp [pair]
  · have := hy.2 ()
    simp [pair, Fin.sum_univ_two] at this ⊢
    linarith
  · obtain ⟨j, hj, -⟩ := hI ()
    have hc : 1 ≤ I.card := card_pos.mpr ⟨j, hj⟩
    simpa [Problem.cost, pair] using (Nat.cast_le.mpr hc : ((1 : ℕ) : ℝ) ≤ I.card)

/-- The factor `f` cannot be lowered to `f - 1`. -/
example : ¬ pair.cost (thresholdSet (fun _ : Fin 2 => (1 : ℝ) / 2) pair.frequency) ≤
    ((pair.frequency - 1 : ℕ) : ℝ) * pair.cost {0} := by
  obtain ⟨hf, -, -, hcost, -, hone, -⟩ := pair_tight
  rw [hf, hcost, hone]
  norm_num

/-- Thresholding at one over the largest set size need not give a cover. -/
example : ¬ ∀ (p : Problem Unit (Fin 2)) (x : Fin 2 → ℝ), p.FractionalCover x →
    (∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j) →
    p.Covers (thresholdSet x (univ.sup fun j => (p.family j).card)) := by
  intro h
  obtain ⟨-, hx, hmin, -, -, -, -, hsize, -, hfail⟩ := pair_tight
  have := h pair _ hx hmin
  simp only [hsize, sup_const univ_nonempty] at this
  exact hfail this

/-! ### The threshold step on the triangle -/

/-- The incidences `(i, j)` with `i ∈ triangle.family j`, each listed once. -/
def triangleIncidences : List (Fin 3 × Fin 3) := [(0, 0), (2, 0), (0, 1), (1, 1), (1, 2), (2, 2)]

theorem triangleIncidences_nodup : triangleIncidences.Nodup := by decide

theorem mem_triangleIncidences (i j : Fin 3) :
    (i, j) ∈ triangleIncidences ↔ i ∈ triangle.family j := by
  revert i j
  decide

#guard (roundingStep triangleIncidences fun _ => (1 / 2 : ℚ)).ret == [true, true, true]
#guard (roundingStep triangleIncidences fun _ => (1 / 2 : ℚ)).time == 12
#guard (roundingStep triangleIncidences ![1, 0, 1]).ret == [true, false, true]
#guard (roundingStep triangleIncidences ![1 / 2, 49 / 100, 51 / 100]).ret == [true, false, true]
#guard (frequencyPass triangleIncidences).ret 1 == 2
#guard (maxPass [2, 1, 2]).ret == 2
#guard (thresholdScan 2 [1 / 2, 49 / 100]).ret == [true, false]

/-- The computed bits agree with `thresholdSet` on the triangle, for every rational vector. -/
example (x : Fin 3 → ℚ) :
    (roundingStep triangleIncidences x).ret =
      List.ofFn fun j => decide (j ∈ thresholdSet (fun i => (x i : ℝ)) 2) := by
  have h := roundingStep_ret triangleIncidences_nodup mem_triangleIncidences
    (by decide : 0 < triangle.frequency) x
  rwa [triangle_frequency] at h

#print axioms covers_thresholdSet
#print axioms cost_thresholdSet_le
#print axioms cost_thresholdSet_le_optimum
#print axioms exists_lpRounding
#print axioms isOptimalFractionalCover_min_one
#print axioms roundingStep_time
#print axioms roundingStep_ret
#print axioms emptyGround_boundary
#print axioms triangle_halves_optimal
#print axioms triangle_threshold
#print axioms pair_tight

end Cslib.Algorithms.Lean.Approximation.SetCoverDeterministicRoundingTests
