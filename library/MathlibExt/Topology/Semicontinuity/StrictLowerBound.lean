/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Strict lower bounds on compact sets

On a compact set, a lower semicontinuous function that is everywhere strictly above a
threshold has infimum strictly above that threshold, including for the empty set when the
threshold is below the top element.
-/

@[expose] public section

open Set

/-- Let `s` be a compact subset of a topological space, `f` a function to a complete linear
order that is lower semicontinuous on `s`, and `b < ⊤`. Then `b < inf (f '' s)` if and only
if `b < f x` at every point `x ∈ s`. For empty `s` the infimum is `⊤`.

Sources: Derived here from the lower semicontinuous extreme-value theorem
(`LowerSemicontinuousOn.exists_isMinOn`); cf. Dufresne, Harrington and Raman, *The geometry of
sloppiness*, Theorem 4.13, https://doi.org/10.18409/jas.v9i1.64. -/
theorem IsCompact.lt_sInf_image_iff_of_lowerSemicontinuousOn {X L : Type*}
    [TopologicalSpace X] [CompleteLinearOrder L] {s : Set X} {f : X → L} {b : L}
    (hs : IsCompact s) (hf : LowerSemicontinuousOn f s) (hb : b < ⊤) :
    b < sInf (f '' s) ↔ ∀ x ∈ s, b < f x := by
  refine ⟨fun h x hx => h.trans_le (sInf_le ⟨x, hx, rfl⟩), fun h => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hb
  obtain ⟨x, hx, hmin⟩ := hf.exists_isMinOn hne hs
  apply (h x hx).trans_le (le_sInf ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact isMinOn_iff.mp hmin y hy
