/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Separation.MichaelLine
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

open Set Filter Function Metric Topology TopologicalSpace MichaelModification

namespace MichaelModificationTest

local notation "M(" A ")" => WithTopology _ (topology A)
local notation "up(" A ")" => WithTopology.toTopology (topology A)
local notation "P" => Set.ofPred Irrational

-- Countable probes anywhere among the irrational labels admit separation. This is a
-- strictly different conclusion from taking the full irrational probe in the same line.
example (S : Set ℝ) (h : S.Countable) (sub : S ⊆ P) :
    SeparatedNhds {p : M(P) × S | p.1.ofTopology = p.2.val}
      {p : M(P) × S | ¬ Irrational p.1.ofTopology} ∧
    ¬ SeparatedNhds {p : M(P) × P | p.1.ofTopology = p.2.val}
      {p : M(P) × P | ¬ Irrational p.1.ofTopology} := by
  refine ⟨(envelope P S sub).2.mpr ?_, irrational_product.2.2.2.2.2⟩
  rcases S.eq_empty_or_nonempty with e | ne
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, by simp [e], by simp⟩
  obtain ⟨a, ha⟩ := h.exists_eq_range ne
  have eq : (⋃ n, {a n}) = S := by rw [ha, iUnion_singleton_eq_range]
  exact ⟨fun n ↦ {a n}, fun _ ↦ isClosed_singleton, eq.ge, eq.subset.trans sub⟩

-- The probe itself need not be Fσ: isolate all nonzero reals, but probe only the
-- irrationals. The intervening Fσ envelope misses zero, so the wall is nonempty.
example : let A : Set ℝ := {0}ᶜ
    SeparatedNhds {p : M(A) × P | p.1.ofTopology = p.2.val}
      {p : M(A) × P | p.1.ofTopology ∉ A} ∧
      ¬ ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = P := by
  let A : Set ℝ := {0}ᶜ
  have sub : P ⊆ A := fun x hx eq ↦ hx ⟨0, by simpa using (show x = 0 from eq).symm⟩
  refine ⟨(envelope A P sub).2.mpr ?_, fun ex ↦ irrational_product.2.2.2.1
    ((full_probe P).2.2.mp ex)⟩
  let F (n : ℕ) := {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x|}
  refine ⟨F, fun _ ↦ isClosed_le continuous_const continuous_abs, ?_, ?_⟩
  · intro x hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub hx : x ≠ 0))
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  · rintro x hx eq; obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    change 1 / ((n : ℝ) + 1) ≤ |x| at hn; rw [show x = 0 from eq, abs_zero] at hn
    exact hn.not_gt (by positivity)

-- Reverse which labels are isolated. The rationals form a dense countable, nonclosed
-- subset, yet isolating them produces a metrizable space and a normal full-probe product.
example : let Q := range ((↑) : ℚ → ℝ)
    MetrizableSpace M(Q) ∧ NormalSpace (M(Q) × Q) := by
  let Q := range ((↑) : ℚ → ℝ)
  obtain ⟨a, ha⟩ := (countable_range ((↑) : ℚ → ℝ)).exists_eq_range (range_nonempty _)
  have lay : ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = Q :=
    ⟨fun n ↦ {a n}, fun _ ↦ isClosed_singleton, (iUnion_singleton_eq_range _).trans ha.symm⟩
  have ch := full_probe Q
  exact ⟨ch.2.2.mp lay, ch.1.mpr (ch.2.1.mpr lay)⟩

-- The graphs of the forgetful labels contain the two different topologies on purpose:
-- an irrational label is isolated upstairs, but the second-factor singleton is not open.
example (a : P) : IsOpen ({up(P) a.val} : Set M(P)) ∧ ¬ IsOpen ({a} : Set P) := by
  refine ⟨(neighborhoods P).2.1 _ a.prop, ?_⟩
  let : OrderTopology P := inferInstanceAs (OrderTopology {x : ℝ // Irrational x})
  let : NoMaxOrder P := inferInstanceAs (NoMaxOrder {x : ℝ // Irrational x})
  let : DenselyOrdered P := inferInstanceAs (DenselyOrdered {x : ℝ // Irrational x})
  let : (𝓝[≠] a).NeBot := (nhdsGT_neBot a).mono (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht))
  exact not_isOpen_singleton a

-- On a single closed layer the weighted formula is visible on opposite sides of it:
-- center zero has positive weight, the point one has zero weight, and the new distance
-- between the two exceeds the old one. Both self-distances remain zero.
example : let A : Set ℝ := {0}
    ∃ m : MetricSpace M(A), m.toUniformSpace.toTopologicalSpace = WithTopology.instTopologicalSpace
        ℝ (topology A) ∧
      1 < @dist _ m.toDist (up(A) 0) (up(A) 1) ∧ @dist _ m.toDist (up(A) 0) (up(A) 0) = 0 := by
  let F (_ : ℕ) : Set ℝ := {0}
  have eq : (⋃ n, F n) = {0} := by simp [F]
  have weights := weighted_metric F (fun _ ↦ isClosed_singleton)
  dsimp only at weights; rw [eq] at weights
  obtain ⟨w, m, top, nn, pos, _, formula⟩ := weights
  refine ⟨m, top, ?_, @dist_self _ m.toPseudoMetricSpace _⟩
  rw [formula 0 1 zero_ne_one]; have g := (pos 0).mpr (mem_singleton 0)
  norm_num [Real.dist_eq]; linarith [nn 1]

end MichaelModificationTest
