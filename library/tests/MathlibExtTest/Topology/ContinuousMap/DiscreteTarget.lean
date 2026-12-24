/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Sampling
import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Fibers
import Mathlib.Tactic

/-!
# Component counts and agreement controls for discrete targets
-/

noncomputable section
open Set Function Filter Topology TopologicalSpace ContinuousMap.DiscreteTarget
namespace DiscreteTargetTest

local notation "Cantor" => (ℕ → Bool)
local notation "PMap" X:arg D:arg => {f : X → D // Continuous f}

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]

example [Finite (ConnectedComponents X)] (f : C(X, D)) (x : X) :
    colorChart X D f (ConnectedComponents.mk x) = f x := color_read f x
example [Finite (ConnectedComponents X)] (u : ConnectedComponents X → D) (x : X) :
    (colorChart X D).symm u x = u (ConnectedComponents.mk x) := color_pull u x
example [Finite D] (hk : 2 ≤ Nat.card D) :
    Nat.card C(X, D) = Nat.card D ^ 2 ↔ Nat.card (ConnectedComponents X) = 2 := square_iff hk
example [Finite D] [Nontrivial D] [Finite (ConnectedComponents X)] :
    Nat.card C(X, D) = Nat.card D ^ Nat.card (ConnectedComponents X) := (count_maps).2 inferInstance
example [Nontrivial D] [Infinite (ConnectedComponents X)] : Infinite C(X, D) := infinite_maps
example : IsEmpty C(X, Fin 0) ↔ Nonempty X := (small_targets X).2.1
example [IsEmpty X] : Nonempty (Unique C(X, Fin 0)) := (small_targets X).2.2 inferInstance
example : Nonempty (Unique C(X, Fin 1)) := (small_targets X).1
example [Finite D] [Nontrivial D] : Countable C(X, D) ↔ Countable (Clopens X) := countable_iff
example (f g : C(X, D)) : (∀ d, fibers f d = fibers g d) → f = g :=
  fun h => fibers_injective (funext h)
example {K : Set X} (h : Hits K) {f g : C(X, D)} (e : EqOn f g K) : f = g := determines h e
example : (∃ F : Set X, F.Finite ∧ Hits F) ↔ Finite (ConnectedComponents X) := finite_hitting X
example (f : C(X, D)) {K : Set X} (hK : IsCompact K) :
    IsOpen {g : C(X, D) | EqOn g f K} := compact_agree f hK
example [Nontrivial D] (f : C(X, D)) : IsOpen ({f} : Set C(X, D)) ↔
    ∃ K : Set X, IsCompact K ∧ Hits K := compact_isolated f
example [Nontrivial D] (p : PMap X D) : IsOpen ({p} : Set (PMap X D)) ↔
    Finite (ConnectedComponents X) := (point_isolated p).2
example [Finite (ConnectedComponents X)] :
    ∃ F : Set X, F.Finite ∧ Hits F ∧ Nat.card F = Nat.card (ConnectedComponents X) :=
  (optimal_samples X).2
example (p : PMap Cantor Bool) : ¬ IsOpen ({p} : Set (PMap Cantor Bool)) :=
  (cantor_contrast Bool).2.1 p
example : Countable C(Cantor, Fin 3) ∧ Infinite C(Cantor, Fin 3) := cantor_count _
example : IsEmpty (C(Cantor, Bool) ≃ₜ PMap Cantor Bool) := (cantor_contrast Bool).2.2
example : DiscreteTopology C(Cantor × ℝ, ℕ) := (cylinder_contrast ℕ).1
example (k : ℕ) : ENat.card C(X, Fin k) = ((k^2 : ℕ) : ℕ∞) ↔
    (k = 0 ∧ Nonempty X) ∨ k = 1 ∨ (2 ≤ k ∧ Nat.card (ConnectedComponents X) = 2) :=
  palette_test X k

end DiscreteTargetTest
