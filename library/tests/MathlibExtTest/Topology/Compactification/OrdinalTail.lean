/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.OrdinalTail.Remainder
import MathlibExt.Topology.Compactification.OrdinalTail.Singleton
import Mathlib.Tactic

open Set Filter Function Topology Ordinal Order Cardinal Topology.OrdinalTail
open scoped Topology Cardinal Ordinal

namespace OrdinalTailTest

universe u
variable {o : Ordinal.{u}} {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

example (h : IsSuccLimit o) : DenseRange (@inc o) := (endpoint h).1

example (h : IsSuccLimit o) : Tendsto (@inc o) atTop (𝓝 (tip o)) := (endpoint h).2

example (a : Iio o) : Continuous (clamp a) := clamp_cont a

example (a : Iio o) : clamp a (tip o) = a := Subtype.ext (min_eq_right a.property.le)

example (p : Iio o × K) : comparison o K (stoneCechUnit p) = includeFace p := cmp_unit p

example (h : IsSuccLimit o) : Surjective (comparison o K) := cmp_onto h

example (h : ℵ₀ < o.cof) : Injective (comparison o K) := cmp_inj h

example {M : Type*} [PseudoMetricSpace M] (f : C(Iio o, M)) (h : ℵ₀ < o.cof) :
    ∃ a : Iio o, ∀ x ≥ a, ∀ y ≥ a, dist (f x) (f y) < 1 := small_tail h f zero_lt_one

example (f : C(Iio o × K, ℝ)) (h : ℵ₀ < o.cof) :
    ∃ a : Iio o, ∀ x ≥ a, ∀ k, f (x, k) = f (a, k) := uniform_cutoff h f

example (f : C(Iio o × K, ℝ)) (h : ℵ₀ < o.cof) :
    ∃ F : C(Iic o × K, ℝ), ∀ p, F (includeFace p) = f p := by
  obtain ⟨_, F, e, _, _⟩ := extend_metric h f; exact ⟨F, e⟩

example (h : o.cof = ℵ₀) : ∃ s : ℕ → Iio o, ∃ r : C(Iio o, ℕ), LeftInverse r s := by
  obtain ⟨s, r, _, _, e⟩ := clopen_ladder h; exact ⟨s, r, e⟩

example [Nonempty K] (h : o.cof = ℵ₀) : ¬ IsHomeomorph (comparison o K) := cmp_not_homeo h

example (h : ℵ₀ < o.cof) : IsHomeomorph (comparison o K) := homeo_above o K h

example [IsEmpty K] (h : IsSuccLimit o) : IsHomeomorph (comparison o K) :=
  ((comparison_iff o K h).1).mpr (Or.inl inferInstance)

example (h : o.cof = ℵ₀) (k : K) : ∃ e : {p : StoneCech ℕ // p ∉ range stoneCechUnit} →
    {z : StoneCech (Iio o × K) // comparison o K z = (tip o, k)}, IsClosedEmbedding e :=
  remainder_embedding h k

example : IsHomeomorph (comparison (ω₁ : Ordinal.{0}) K) := homeo_above _ _ (by simp)

example : ¬ IsHomeomorph (comparison (ω : Ordinal.{0}) Unit) := cmp_not_homeo Ordinal.cof_omega0

example : ∃ e : StoneCech (Iio (ω₁ : Ordinal.{0})) ≃ₜ Iic (ω₁ : Ordinal.{0}),
    ∀ x, e (stoneCechUnit x) = inc x := first_uncountable

end OrdinalTailTest
