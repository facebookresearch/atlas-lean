/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MultilayerSISThreshold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the threshold dynamics of the multi-layer SIS model

* **Equal unit rates.** For one class in one patch with positive population and infection and
  recovery rate `1`, `field_single` gives `p' = -p²`. The example proves global asymptotic stability
  of `(0, π)` on `massDomain π` for each positive `π`.
* **No recovery.** For one class in one patch with infection rate `1` and recovery rate `0` and for
  positive `π`, every forward solution starting in `massDomain π` with nonzero initial infection
  tends to `(1, π)`.
* **A transient patch.** One class moves from patch `0` to patch `1` at rate `1` and never back,
  with infection rate `2` and recovery rate `1` (`oneWay`), so patch `1` is the only sink. Every
  forward solution from a feasible state with nonzero initial infection, even if confined initially
  to patch `0`, has infected fraction tending to `1/2` in patch `1`.
-/

open Filter Matrix Set
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.MultilayerSISThreshold

open WantedExt.Biology.MultilayerSISThresholdWanted

/-! ### One class in one patch -/

/-- One class in one patch, with infection rate `1` and recovery rate `δ`. -/
def single (δ : ℝ) : Params Unit Unit where
  move := fun _ => 0
  beta := fun _ => 1
  recovery := fun _ => δ

theorem admissible_single {δ : ℝ} (hδ : 0 ≤ δ) : Admissible (single δ) :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ => by simp [single], fun _ => one_pos, fun _ => hδ⟩

theorem field_single (δ : ℝ) {p x : Unit × Unit → ℝ} (hx : ∀ a, 0 < x a) (a : Unit × Unit) :
    (field (single δ) (p, x)).1 a = (1 - p a) * p a - δ * p a := by
  obtain rfl : a = ((), ()) := rfl
  have hsum : ∀ f : Unit × Unit → ℝ, ∑ b, f b = f ((), ()) := fun f => by
    simp [Fintype.sum_prod_type]
  have he : Finset.univ.erase () = ∅ := by decide
  simp only [field, linearMatrix, infectionMatrix, recoveryMatrix, dispersalMatrix, mixingMatrix,
    Pi.sub_apply, Matrix.mulVec, dotProduct, hsum, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.diagonal_apply_eq, ite_true, he, Finset.sum_empty, Fintype.sum_unique]
  have h : x (default, ()) = x ((), ()) := rfl
  rw [h, div_self (hx _).ne']
  simp only [single]
  ring

theorem connected_single (δ : ℝ) (α : Unit) : ((single δ).move α).IsIndecomposable :=
  (Matrix.isIndecomposable_iff_reflTransGen _).2 fun i j => Subsingleton.elim i j ▸ .refl

theorem dichotomy_single {δ : ℝ} (hδ : 0 ≤ δ) {π : Unit × Unit → ℝ} (hπ : ∀ a, 0 < π a) :
    ThresholdDichotomy (field (single δ)) (massDomain π) (fun p => (p, π)) Prod.fst
      (linearMatrix (single δ) π) :=
  ((threshold_dynamics (single δ) (admissible_single hδ)).2.2.1 (connected_single δ)).2 π hπ
    (by ext; simp [populationField, single])

/-- With both rates `1` and `π` positive, `(0, π)` is globally asymptotically stable on
`massDomain π`. -/
example {π : Unit × Unit → ℝ} (hπ : ∀ a, 0 < π a) :
    GloballyAsymptoticallyStable (field (single 1)) (massDomain π) (0, π) := by
  have h := dichotomy_single zero_le_one hπ
  refine h.2.1.2 (not_lt.1 fun hμ => ?_)
  -- a positive equilibrium would have `p² = 0`
  obtain ⟨p, hp, -, hp0⟩ := h.2.2.2.1.2 hμ
  have h1 : (field (single 1) (p, π)).1 default = 0 := by rw [hp0]; rfl
  rw [field_single 1 hπ] at h1
  nlinarith [hp default]

/-- Without recovery, for positive `π`, every forward solution starting in `massDomain π` with
nonzero initial infection tends to `(1, π)`. -/
example {π : Unit × Unit → ℝ} (hπ : ∀ a, 0 < π a) {z} (hz : Solution (field (single 0)) z)
    (hz0 : z 0 ∈ massDomain π) (hne : (z 0).1 ≠ 0) : Tendsto z atTop (𝓝 (1, π)) := by
  have h := dichotomy_single le_rfl hπ
  have h1 : field (single 0) ((1 : Unit × Unit → ℝ), π) = 0 := by
    refine Prod.ext (funext fun a => ?_) (by ext; simp [field, populationField, single])
    rw [field_single 0 hπ]
    simp
  have hμ := h.2.2.2.1.1 ⟨1, fun _ => one_pos, ⟨⟨fun _ => ⟨zero_le_one, le_rfl⟩, hπ⟩,
    fun _ => rfl⟩, h1⟩
  obtain ⟨p, hp, -, hp0, -, hbasin⟩ := h.2.2.2.2 hμ
  -- the endemic equilibrium is `1`
  have h2 : p = 1 := by
    funext a
    have h3 : (field (single 0) (p, π)).1 a = 0 := by rw [hp0]; rfl
    rw [field_single 0 hπ, zero_mul, sub_zero] at h3
    have := (mul_eq_zero.1 h3).resolve_right (hp a).ne'
    simp only [Pi.one_apply]
    linarith
  have h4 : z 0 ∈ basin (field (single 0)) (massDomain π) (p, π) := by
    rw [hbasin]; exact ⟨hz0, hne⟩
  rw [h2] at h4
  exact h4.2 z hz rfl

/-! ### A transient patch -/

/-- One class that moves from patch `0` to patch `1` at rate `1`, with infection rate `2` and
recovery rate `1` in both patches. -/
def oneWay : Params Unit (Fin 2) where
  move := fun _ => !![-1, 1; 0, 0]
  beta := fun _ => 2
  recovery := fun _ => 1

theorem admissible_oneWay : Admissible oneWay := by
  refine ⟨fun _ i j hij => ?_, fun _ i => ?_, fun _ => two_pos, fun _ => zero_le_one⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [oneWay]
  · fin_cases i <;> norm_num [oneWay, Fin.sum_univ_two]

theorem reachable_one {j : Fin 2} (h : Reachable oneWay () 1 j) : j = 1 :=
  (Relation.reflTransGen_iff_eq fun k hk => by fin_cases k <;> norm_num [oneWay] at hk).1 h

theorem sink_iff (i : Fin 2) : Sink oneWay () i ↔ i = 1 := by
  constructor
  · intro h
    fin_cases i
    · exact absurd (reachable_one (h 1 (.single ⟨by decide, by norm_num [oneWay]⟩))) (by decide)
    · rfl
  · rintro rfl j hj
    rw [reachable_one hj]
    exact .refl

/-- The sink node of `oneWay`. -/
def node : SinkIndex oneWay := ⟨((), 1), (sink_iff 1).2 rfl⟩

theorem eq_node (a : SinkIndex oneWay) : a = node :=
  Subtype.ext (Prod.ext rfl ((sink_iff a.val.2).1 a.property))

/-- For `π ((), 0) = 0` and `0 < π ((), 1)`, the reduced field at the sink is
`(1 - q) * (2 * q) - q`. -/
theorem reducedField_oneWay {π : Unit × Fin 2 → ℝ} (h0 : π ((), 0) = 0) (h1 : 0 < π ((), 1))
    (q : SinkIndex oneWay → ℝ) (a : SinkIndex oneWay) :
    reducedField oneWay π q a = (1 - q a) * (2 * q a) - q a := by
  classical
  have : Unique (SinkIndex oneWay) := ⟨⟨node⟩, eq_node⟩
  obtain rfl : a = node := eq_node a
  have hsum : ∀ f : SinkIndex oneWay → ℝ, ∑ b, f b = f node := fun f => by
    rw [Fintype.sum_unique]
    exact congrArg f (eq_node _)
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [reducedField, reducedA, reducedB, reducedD, reducedF, reducedL, infectionMatrix,
    recoveryMatrix, mixingMatrix, dispersalMatrix, Pi.sub_apply, Matrix.mulVec, dotProduct,
    hsum, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply_eq, node, ite_true, he, Finset.sum_singleton, Fintype.sum_unique]
  have h2 : π (default, 1) = π ((), 1) := rfl
  rw [h2, h0]
  have h3 : π ((), 1) / π ((), 1) = 1 := div_self h1.ne'
  rw [h3]
  simp only [oneWay]
  ring

/-- For `oneWay`, every forward solution from a feasible state with nonzero initial infection, even
if confined initially to patch `0`, has infected fraction tending to `1/2` in patch `1`. -/
example {z} (hz : Solution (field oneWay) z) (hz0 : z 0 ∈ feasible Unit (Fin 2))
    (hne : (z 0).1 ≠ 0) : Tendsto (fun t => (z t).1 ((), 1)) atTop (𝓝 (1 / 2)) := by
  classical
  obtain ⟨π, -, hπ, -, -, -, hdom, hdich⟩ :=
    (threshold_dynamics oneWay admissible_oneWay).2.2.2 (z 0).2 hz0.2
  have h0 : π ((), 0) = 0 := le_antisymm (not_lt.1 fun h => by
    have := (sink_iff 0).1 ((hπ ((), 0)).2.1 h)
    exact absurd this (by decide)) (hπ ((), 0)).1
  have h1 : 0 < π ((), 1) := (hπ ((), 1)).2.2 ((sink_iff 1).2 rfl)
  have hirr : (reducedA oneWay π).IsIndecomposable :=
    (Matrix.isIndecomposable_iff_reflTransGen _).2 fun i j => by
      rw [eq_node i, eq_node j]
  have hrec : SinkRecovery oneWay := fun _ i _ => ⟨i, .refl, .refl, one_pos⟩
  obtain ⟨-, -, -, -, hiff, hend⟩ := hdich hirr hrec
  have hμ := hiff.1 ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by constructor <;> norm_num, by
    funext a
    rw [reducedField_oneWay h0 h1]
    norm_num⟩
  obtain ⟨q, hq, -, hq0, -, hbasin⟩ := hend hμ
  have h2 : q node = 1 / 2 := by
    have h3 := congrFun hq0 node
    rw [reducedField_oneWay h0 h1, Pi.zero_apply] at h3
    have h4 : q node * (1 - 2 * q node) = 0 := by linarith
    have := (mul_eq_zero.1 h4).resolve_left (hq node).ne'
    linarith
  have h5 : z 0 ∈ projectedBasin (field oneWay) (reducedDomain oneWay π)
      (reducedObservation oneWay) (q, π) := by
    rw [hbasin]; exact ⟨hdom _ hz0 rfl, hne⟩
  have h6 := (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp (h5.2 z hz rfl))) node
  rw [← h2]
  exact h6

end DomainsTest.Biology.Epidemiology.MultilayerSISThreshold
