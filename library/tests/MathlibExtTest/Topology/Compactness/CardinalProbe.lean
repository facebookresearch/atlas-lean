/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactness.CardinalProbe.Ordinals
import MathlibExt.Topology.Compactness.CardinalProbe.Size
import Mathlib.SetTheory.Cardinal.Regular

open Set Filter Cardinal Topology Topology.CardinalProbe
open scoped Cardinal Ordinal

namespace CardinalProbeTest

attribute [local instance] tailTopology

variable {I X Y : Type} [Infinite I] [TopologicalSpace X] [TopologicalSpace Y]

example : #(Option (Finset I)) = #I := probe_cardinality

example : T2Space (Option (Finset I)) := probe_points.1

example (F : Finset I) : IsClopen (tail F) := clopen_tail F

example : ¬ IsOpen ({none} : Set (Option (Finset I))) := by simp [probe_points.2]

example (κ : Cardinal) (h : ℵ₀ ≤ κ) : LocalSize κ (Option (Finset I)) ↔ #I ≤ κ :=
  size_iff κ h

example : ¬ CompactSpace (Option (Finset I)) := probe_noncompact I

example {F G : Finset I} (a : I) (h : a ∈ F) (notMem : a ∉ G) : some G ∉ tail F :=
  fun incl => notMem (incl G rfl h)

example (A : Set X) : Initial (ℵ₀ : Cardinal.{0}) A ↔ IsCountablyCompact A := countable_level A

example (A : Set X) (h : IsCompact A) (κ : Cardinal) : Initial κ A := compact_initial h

example (A : Set X) (κ : Cardinal) : Initial κ A ↔ Initial κ (Set.univ : Set A) :=
  initial_subspace A

example (f : X → Y) : IsClosedMap (Prod.map f (id : Option (Finset I) → _)) ↔
    IsClosedMap f ∧ ∀ y, Initial (#I) (f ⁻¹' {y}) := probe_iff I f

example (f : X → Y) (h : IsClosedMap (Prod.map f (id : Option (Finset I) → _))) :
    IsClosedMap f := ((probe_iff I f).mp h).1

example (f : X → Y) (κ : Cardinal) (hi : ℵ₀ ≤ κ) :
    IsClosedMap (Prod.map f (id : Option (Finset κ.out) → _)) ↔
      IsClosedMap f ∧ ∀ y, Initial κ (Set.univ : Set (f ⁻¹' {y})) := cardinal_test κ hi f

example (f : X → Y) (h : IsClosedMap (Prod.map f (id : Option (Finset I) → _)))
    (Z : Type) [TopologicalSpace Z] (small : LocalSize (#I) Z) :
    IsClosedMap (Prod.map f (id : Z → _)) := (all_tests I f).mp h Z small

example : IsClosedMap (Prod.snd : X × Option (Finset ℕ) → _) ↔ CountablyCompactSpace X :=
  countable_test X

example (U : I → Set X) (x : X) : (x, none) ∈ missed U ↔ ∀ i, x ∉ U i := by
  simp [missed_tip]

example (U : I → Set X) (x : X) (F : Finset I) :
    (x, some F) ∈ missed U ↔ x ∉ ⋃ i ∈ F, U i := missed_tag U x F

example (o : Ordinal) (lim : Order.IsSuccLimit o) :
    IsClosedMap (Prod.snd : Iio o × Option (Finset I) → _) ↔ #I < o.cof :=
  ordinal_projection I o lim

example : IsClosedMap (Prod.snd : Iio (ω₁ : Ordinal.{0}) × Option (Finset ℕ) → _) := by
  rw [ordinal_projection _ _ (isSuccLimit_omega 1), mk_nat, cof_omega_one]
  exact aleph0_lt_aleph_one

example : ¬ IsClosedMap (Prod.snd : Iio (ω : Ordinal.{0}) × Option (Finset ℕ) → _) := by
  rw [ordinal_projection _ _ Ordinal.isSuccLimit_omega0, mk_nat, Ordinal.cof_omega0]
  exact lt_irrefl _

end CardinalProbeTest
