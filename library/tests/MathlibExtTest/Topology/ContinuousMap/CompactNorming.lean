/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.CompactNorming.Spikes
import MathlibExt.Topology.ContinuousMap.CompactNorming.Realization
import MathlibExt.Topology.ContinuousMap.CompactNorming.CountableComplement
import Mathlib.Tactic

/-!
# The two bounded-map topologies and their compact controls
-/

noncomputable section
open Set Function Metric Filter Topology BoundedContinuousFunction ContinuousMap.CompactNorming
open scoped unitInterval BoundedContinuousFunction
namespace CompactNormingTest

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
variable {K : Set X} (ck : IsCompact K) (hit : Covers K)

example : stoneCechUnit '' K = univ := (shadow_full ck).mp hit
example {x : X} (miss : stoneCechUnit x ∉ stoneCechUnit '' K) :
    ∃ f : C(X, I), (∀ y ∈ K, f y = 0) ∧ f x = 1 := bump ck miss
example [T35Space X] : K = univ := t35_cover.mp hit
example (f g : X →ᵇ Y) : dist (f.domRestrict K) (g.domRestrict K) = dist f g :=
  (restrict_isometry hit).dist_eq f g
example (f : C(X, Y)) : f '' K = range f := image_eq_range hit f
example (f : C(X, Y)) : IsCompact (range f) := compact_image ck hit f
example (f : X →ᵇ Y) : full_chart ck hit f = f.toContinuousMap := full_read ..
example (g : C(X, Y)) (x : X) : (full_chart ck hit).symm g x = g x := full_back ..
example : IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ Y) → C(X, Y)) :=
  embedding_of_cover ck hit
example (f : C(X, I)) {x : X} (h : f x = 1) :
    dist (pack X f) (pack X (ContinuousMap.const X 0)) = 1 := packed_zero_dist h
example : ContinuousAt (pack X) (ContinuousMap.const X 0) ↔
    ∃ K : Set X, IsCompact K ∧ Covers K := (interval_test X).2
example [T35Space X] : IsEmbedding (BoundedContinuousFunction.toContinuousMap :
    (X →ᵇ I) → C(X, I)) ↔ CompactSpace X := regular_iff X
example (γ : C(I, Y)) (h : γ 0 ≠ γ 1) : IsEmbedding (BoundedContinuousFunction.toContinuousMap :
    (X →ᵇ Y) → C(X, Y)) ↔ ∃ K : Set X, IsCompact K ∧ Covers K := path_target γ h
example : Tendsto spike atTop (𝓝 (ContinuousMap.const ℕ 0)) := spike_limit
example (m n : ℕ) (h : m ≠ n) : dist (pack ℕ (spike m)) (pack ℕ (spike n)) = 1 := pair_spikes h
example : ¬ CompactSpace (ℕ →ᵇ I) := not_homeomorphic.2.1
example : IsEmpty (C(ℕ, I) ≃ₜ (ℕ →ᵇ I)) := not_homeomorphic.2.2
example (A : Type*) [Uncountable A] (a : A) : letI := countableComplement A
    T1Space A ∧ ¬ CompactSpace A := ⟨(singleton_cc.{0,_} a).1,(singleton_cc.{0,_} a).2.1⟩
example (A : Type*) [Uncountable A] (a : A) : letI := countableComplement A
    stoneCechUnit '' {a} = univ := (singleton_cc.{0,_} a).2.2.1
example (A : Type*) (S : Set A) : letI := countableComplement A
    IsCompact S ↔ S.Finite := compact_cc (t := countableComplement A) rfl S

end CompactNormingTest
