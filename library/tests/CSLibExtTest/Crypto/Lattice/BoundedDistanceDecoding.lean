/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Lattice.BoundedDistanceDecoding

/-!
# Tests for bounded distance decoding

The three membership characterizations hold by definition. A lattice vector is a decoding of
itself, every target has exactly one decoding on either promise, and no target meets the
absolute promise for a negative distance bound.
-/

namespace CSLibExtTest.Crypto.Lattice.BoundedDistanceDecoding

open Cslib.Crypto.Lattice

example (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (t : EuclideanSpace ℝ (Fin 1)) :
    (b, t) ∈ (boundedDistanceDecoding (1 / 4) (by norm_num) 1 Nat.one_pos).1.relPromise ↔
      Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤
        1 / 4 * ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) :=
  Iff.rfl

example (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (d : ℝ)
    (t : EuclideanSpace ℝ (Fin 1)) :
    (b, d, t) ∈ (boundedDistanceDecoding (1 / 4) (by norm_num) 1 Nat.one_pos).1.absPromise ↔
      d < ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) / 2 ∧
        Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤ d :=
  Iff.rfl

example (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (t v : EuclideanSpace ℝ (Fin 1)) :
    v ∈ (boundedDistanceDecoding (1 / 4) (by norm_num) 1 Nat.one_pos).1.output b t ↔
      v ∈ Submodule.span ℤ (Set.range b) ∧
        ∀ w ∈ Submodule.span ℤ (Set.range b), ‖t - v‖ ≤ ‖t - w‖ :=
  Iff.rfl

variable {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α < 1 / 2)
  (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))

-- A lattice vector is a decoding of itself, with no promise needed.
example {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Submodule.span ℤ (Set.range b)) :
    v ∈ (boundedDistanceDecoding α hα n hn).1.output b v :=
  (((boundedDistanceDecoding α hα n hn).2 b).2.2.1 v v).2 ⟨hv, fun w _ => by simp⟩

-- On the relative promise there is exactly one decoding.
example {t : EuclideanSpace ℝ (Fin n)}
    (ht : (b, t) ∈ (boundedDistanceDecoding α hα n hn).1.relPromise) :
    ∃! v, v ∈ (boundedDistanceDecoding α hα n hn).1.output b t := by
  obtain ⟨⟨v, hv⟩, huniq⟩ := ((boundedDistanceDecoding α hα n hn).2 b).2.2.2.1 t ht
  exact ⟨v, hv, fun w hw => huniq hw hv⟩

-- On the absolute promise there is exactly one decoding.
example {d : ℝ} {t : EuclideanSpace ℝ (Fin n)}
    (ht : (b, d, t) ∈ (boundedDistanceDecoding α hα n hn).1.absPromise) :
    ∃! v, v ∈ (boundedDistanceDecoding α hα n hn).1.output b t := by
  obtain ⟨⟨v, hv⟩, huniq⟩ := ((boundedDistanceDecoding α hα n hn).2 b).2.2.2.2 d t ht
  exact ⟨v, hv, fun w hw => huniq hw hv⟩

-- No target meets the absolute promise for a negative distance bound.
example {d : ℝ} (hd : d < 0) (t : EuclideanSpace ℝ (Fin n)) :
    (b, d, t) ∉ (boundedDistanceDecoding α hα n hn).1.absPromise := by
  rw [((boundedDistanceDecoding α hα n hn).2 b).2.1 d t]
  exact fun h => (Metric.infDist_nonneg.trans h.2).not_gt hd

end CSLibExtTest.Crypto.Lattice.BoundedDistanceDecoding
