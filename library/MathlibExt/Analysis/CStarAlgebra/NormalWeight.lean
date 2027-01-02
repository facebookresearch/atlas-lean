/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.Weight
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Order.ScottContinuity

/-!
# Normal weights on von Neumann algebras

The positive cone carries the spectral order. A weight is normal when it preserves
suprema of increasing nets in that cone, including nets whose weights have infinite
supremum. The directed-set formulation gives a predicate independent of index universes.
-/

@[expose] public section

open scoped ENNReal

namespace CStarAlgebra.ScalarWeight

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

universe u v

/-- A weight on a von Neumann algebra is normal when every increasing net of positive
elements, indexed by a nonempty directed preorder and having a least upper bound in
the cone, has weight at that bound equal to the supremum of its weights in `ℝ≥0∞`.
This uses `ScottContinuous` on the value function. The `WStarAlgebra` hypothesis restricts
the definition to abstract von Neumann algebras, although the order condition alone
does not use the predual.

Source: [F. Hiai, *Concise lectures on selected topics of von Neumann algebras*
(v1, §7.1, Definition 7.1, p. 63, and §1.1, p. 3 for increasing nets)][hiai2020concise]
(not read; unverified). -/
def Weight.IsNormal {M : Type u} [CStarAlgebra M] [_hM : WStarAlgebra M] (φ : Weight M) : Prop :=
  ScottContinuous φ.value

variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {φ : Weight M}

/-- A normal weight preserves the least upper bound of an increasing net indexed by
a nonempty directed preorder in any universe. The supremum of values may be infinite. -/
theorem Weight.IsNormal.map_iSup (h : φ.IsNormal) {ι : Type v} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {x : ι → PositiveElement M} (hx : Monotone x)
    {z : PositiveElement M} (hz : IsLUB (Set.range x) z) :
    φ.value z = ⨆ i, φ.value (x i) := by
  have hφ := h (Set.range_nonempty x) hx.directed_le.directedOn_range hz
  rw [← Set.range_comp'] at hφ
  exact hφ.iSup_eq.symm

/-- Testing increasing nets over all nonempty directed preorders in any universe at
least as large as the algebra's characterizes normality. Every nonempty directed subset
of the positive cone can serve as the range of such a net. -/
theorem Weight.isNormal_iff (φ : Weight M) :
    φ.IsNormal ↔ ∀ (ι : Type (max u v)) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      (x : ι → PositiveElement M), Monotone x → ∀ z, IsLUB (Set.range x) z →
        φ.value z = ⨆ i, φ.value (x i) := by
  constructor
  · intro h ι _ _ _ x hx z hz
    exact h.map_iSup hx hz
  · intro h d hd hdir z hz
    have inhabitedSet : Nonempty d := hd.to_subtype
    have directedSet : IsDirectedOrder d := hdir.isDirectedOrder
    have directedLift : IsDirectedOrder (ULift.{v} d) := by
      constructor
      intro i j
      obtain ⟨k, hi, hj⟩ := exists_ge_ge i.down j.down
      exact ⟨ULift.up k, hi, hj⟩
    let x : ULift.{v} d → PositiveElement M := fun i => i.down.val
    have hr : Set.range x = d := by
      ext a
      exact ⟨by rintro ⟨i, rfl⟩; exact i.down.property, fun ha => ⟨ULift.up ⟨a, ha⟩, rfl⟩⟩
    have hx : Monotone x := fun _ _ hij => hij
    have hl : IsLUB (Set.range x) z := hr.symm ▸ hz
    have him : Set.range (fun i => φ.value (x i)) = φ.value '' d := by
      rw [Set.range_comp', hr]
    rw [h _ x hx z hl, ← him]
    exact isLUB_iSup

/-- For a normal weight and an increasing net with least upper bound `z`, the weight of
`z` is at most `b` exactly when all the weights along the net are at most `b`. This applies
`iSup_le_iff` to `Weight.IsNormal.map_iSup` for every bound, including infinity. -/
theorem Weight.IsNormal.le_iff (h : φ.IsNormal) {ι : Type v} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {x : ι → PositiveElement M} (hx : Monotone x)
    {z : PositiveElement M} (hz : IsLUB (Set.range x) z) (b : ℝ≥0∞) :
    φ.value z ≤ b ↔ ∀ i, φ.value (x i) ≤ b := by
  rw [h.map_iSup hx hz, iSup_le_iff]

/-- Normality is equivalent to the upper-bound test on all increasing nets with a least
upper bound, for all extended nonnegative bounds. As in `Weight.isNormal_iff`, the test
uses nonempty directed preorders in any universe at least as large as the algebra's. -/
theorem Weight.isNormal_iff_forall_le (φ : Weight M) :
    φ.IsNormal ↔ ∀ (ι : Type (max u v)) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      (x : ι → PositiveElement M), Monotone x → ∀ z, IsLUB (Set.range x) z →
        ∀ b : ℝ≥0∞, φ.value z ≤ b ↔ ∀ i, φ.value (x i) ≤ b := by
  constructor
  · intro h ι _ _ _ x hx z hz b
    exact h.le_iff hx hz b
  · intro h
    apply (Weight.isNormal_iff.{u, v} φ).mpr
    intro ι _ _ _ x hx z hz
    apply eq_of_forall_ge_iff
    intro b
    rw [h ι x hx z hz b, iSup_le_iff]

end CStarAlgebra.ScalarWeight
