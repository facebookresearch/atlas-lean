/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.MichaelModification
import Mathlib.Tactic

/-! # A compatible metric from closed layers -/

public noncomputable section

open Set Filter Metric Topology TopologicalSpace

namespace MichaelModification

variable {X : Type*} [MetricSpace X]
local notation "M(" A ")" => WithTopology _ (topology A)
local notation "up(" A ")" => WithTopology.toTopology (topology A)

private lemma weight_exists (F : ℕ → Set X) (cl : ∀ n, IsClosed (F n)) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x, 0 < w x ↔ x ∈ ⋃ n, F n) ∧
      ∀ x ∉ ⋃ n, F n, ∀ ε > 0, ∀ᶠ y in 𝓝 x, w y < ε := by
  classical
  let w (x : X) := if h : ∃ n, x ∈ F n then 1 / ((Nat.find h : ℝ) + 1) else 0
  refine ⟨w, fun x ↦ ?_, fun x ↦ ?_, fun x nx ε pos ↦ ?_⟩
  · dsimp [w]; split <;> positivity
  · simp only [mem_iUnion]; dsimp [w]; split <;> rename_i h
    · exact iff_of_true (by positivity) h
    · simp [h]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt pos
  have loc : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, y ∉ F i := by
    apply (Finset.eventually_all _).mpr; intro i _
    exact (cl i).isOpen_compl.mem_nhds (fun hi ↦ nx (mem_iUnion.mpr ⟨i, hi⟩))
  filter_upwards [loc] with y hy; dsimp [w]; split <;> rename_i h
  · have le : N ≤ Nat.find h := Nat.le_of_not_gt fun lt ↦
      hy _ (Finset.mem_range.mpr lt) (Nat.find_spec h)
    have cast : (N : ℝ) + 1 ≤ (Nat.find h : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right le 1
    exact (one_div_le_one_div_of_le (by positivity) cast).trans_lt hN
  · exact pos

/-- **A weighted metric for a Michael modification.**

If the isolated labels $A$ are a countable union of closed subsets in a metric space,
there is a compatible metric on the modification. It has the original distance plus
$w(x)+w(y)$ between distinct labels, and zero on the diagonal. The nonnegative weights are
positive exactly on $A$, and tend to zero at every label outside $A$ in the original topology.

Source: The explicit metric is derived here. A. W. Miller,
[*On squares of spaces and $F_\sigma$-sets*](https://arxiv.org/pdf/math/0404421v1), p. 3,
Proposition 3 (attributed there to Engelking, Exercise 5.5.2), states the classical
metrizability equivalence, not this marked metric formula. -/
theorem weighted_metric (F : ℕ → Set X) (cl : ∀ n, IsClosed (F n)) :
    let A := ⋃ n, F n
    ∃ (w : X → ℝ) (m : MetricSpace M(A)),
      m.toUniformSpace.toTopologicalSpace = WithTopology.instTopologicalSpace X (topology A) ∧
      (∀ x, 0 ≤ w x) ∧ (∀ x, 0 < w x ↔ x ∈ A) ∧
      (∀ x ∉ A, Filter.Tendsto w (𝓝 x) (𝓝 0)) ∧
      ∀ x y : X, x ≠ y → @dist _ m.toDist (up(A) x) (up(A) y) = dist x y + w x + w y := by
  classical
  let A := ⋃ n, F n
  obtain ⟨w, nn, positive, small⟩ := weight_exists F cl
  let d (x y : M(A)) := if x = y then 0 else
    dist x.ofTopology y.ofTopology + w x.ofTopology + w y.ofTopology
  have ds (x : M(A)) : d x x = 0 := ite_eq_left rfl
  have dc (x y : M(A)) : d x y = d y x := by
    by_cases eq : x = y; · subst y; rfl
    simp [d, eq, Ne.symm eq, dist_comm y.ofTopology x.ofTopology]; ring
  have lower (x y : M(A)) : dist x.ofTopology y.ofTopology ≤ d x y := by
    by_cases eq : x = y; · subst y; simp [d]
    simp only [d, ite_eq_right eq]; linarith [nn x.ofTopology, nn y.ofTopology]
  have tri (x y z : M(A)) : d x z ≤ d x y + d y z := by
    by_cases e : x = y; · subst y; simp [ds]
    by_cases f : y = z; · subst z; simp [ds]
    by_cases g : x = z; · subst z; rw [ds]; linarith [(lower x y).trans' dist_nonneg,
        (lower y x).trans' dist_nonneg]
    simp only [d, ite_eq_right e, ite_eq_right f, ite_eq_right g]
    linarith [dist_triangle x.ofTopology y.ofTopology z.ofTopology, nn y.ofTopology]
  have zero (x y : M(A)) (eq : d x y = 0) : x = y := WithTopology.ofTopology_injective _
    (dist_le_zero.mp ((lower x y).trans_eq eq))
  have compatible (U : Set M(A)) : IsOpen U ↔
      ∀ x ∈ U, ∃ ε > 0, ∀ y, d x y < ε → y ∈ U := by
    constructor
    · intro op x hx; by_cases h : x.ofTopology ∈ A
      · refine ⟨w x.ofTopology, (positive _).mpr h, fun y lt ↦ ?_⟩
        by_contra no; have ne : x ≠ y := fun eq ↦ no (eq ▸ hx)
        simp only [d, ite_eq_right ne] at lt
        linarith [dist_nonneg (x := x.ofTopology) (y := y.ofTopology), nn y.ofTopology]
      obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp (op x.ofTopology hx h)
      refine ⟨ε, pos, fun y lt ↦ sub ?_⟩
      exact (dist_comm y.ofTopology x.ofTopology ▸ (lower x y).trans_lt lt :
        dist y.ofTopology x.ofTopology < ε)
    · intro balls x hx nx; obtain ⟨ε, pos, he⟩ := balls (up(A) x) hx
      have wx : w x = 0 := (le_of_not_gt (fun h ↦ nx ((positive x).mp h))).antisymm (nn x)
      filter_upwards [small x nx (ε/2) (half_pos pos), ball_mem_nhds x (half_pos pos)] with y wy dy
      apply he (up(A) y); by_cases eq : x = y; · subst y; simpa [d] using pos
      have ne : up(A) x ≠ up(A) y := fun e ↦ eq (WithTopology.toTopology_injective _ e)
      change dist y x < ε/2 at dy; rw [dist_comm] at dy
      change (if up(A) x = up(A) y then 0 else dist x y + w x + w y) < ε
      rw [ite_eq_right ne, wx]; linarith
  let m := MetricSpace.ofDistTopology d ds dc tri compatible zero
  refine ⟨w, m, rfl, nn, positive, fun x nx ↦ ?_, fun x y h ↦ ite_eq_right (fun e ↦ h
    (WithTopology.toTopology_injective _ e))⟩
  apply Metric.tendsto_nhds.mpr; intro ε pos; filter_upwards [small x nx ε pos] with y hy
  simpa [Real.dist_eq, abs_of_nonneg (nn y)] using hy

end MichaelModification
