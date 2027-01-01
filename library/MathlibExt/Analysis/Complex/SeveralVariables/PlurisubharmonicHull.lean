/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Plurisubharmonic hulls in several complex variables

We use ambient functions with values in `EReal` and rule out `⊤` on the open set `U`.
This allows both a slice identically equal to `⊥` and an unbounded supremum over a set in `U`.
The line test only uses discs whose closures map into `U`.
-/

@[expose] public section

open Metric Set

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- A plurisubharmonic function on an open set `U` in `ℂⁿ` takes values in `[-∞, +∞)` there
and has open strict sublevel sets in `U`. On every affine complex line, a real function harmonic
on a disc and continuous on its closure that dominates the slice on the boundary dominates it
throughout the disc, provided the closed disc maps into `U`. The line test is stated for every
real radius `r`: for `r ≤ 0` the open disc is empty and the test says nothing, so this is the
cited definition, whose discs have positive radius.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §2.4, Definitions 2.4.1,
p. 78 and 2.4.8, pp. 83–84)][lebl2026scv] (not read; unverified). -/
structure IsPlurisubharmonicOn (u : (Fin n → ℂ) → EReal) (U : Set (Fin n → ℂ)) : Prop where
  isOpen : IsOpen U
  ne_top : ∀ z ∈ U, u z ≠ ⊤
  upperSemicontinuousOn : UpperSemicontinuousOn u U
  le_on_ball : ∀ (a b : Fin n → ℂ) (c : ℂ) (r : ℝ) (g : ℂ → ℝ),
    MapsTo (fun t : ℂ => a + t • b) (closedBall c r) U →
    InnerProductSpace.HarmonicOnNhd g (ball c r) → ContinuousOn g (closedBall c r) →
    (∀ t ∈ sphere c r, u (a + t • b) ≤ g t) → ∀ t ∈ ball c r, u (a + t • b) ≤ g t

/-- The plurisubharmonic hull of a nonempty subset `K` of an open set `U` in `ℂⁿ` consists
of the points of `U` where each plurisubharmonic function on `U` is bounded above by its
extended-real supremum over `K`. The hull of the empty set is empty.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §2.5, Definition 2.5.1
and Theorem 2.5.2, p. 90)][lebl2026scv] (not read; unverified). -/
def plurisubharmonicHull (U K : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {z ∈ U | K.Nonempty ∧ ∀ u, IsPlurisubharmonicOn u U → u z ≤ ⨆ w ∈ K, u w}

/-- An open set `U` in `ℂⁿ` is convex with respect to plurisubharmonic functions if the hull
of every relatively compact subset of `U` is relatively compact in `U`. In both cases the
ambient closure must be compact and contained in `U`.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §2.5, Definition 2.5.1
and Theorem 2.5.2, p. 90)][lebl2026scv] (not read; unverified). -/
def IsPlurisubharmonicallyConvex (U : Set (Fin n → ℂ)) : Prop :=
  IsOpen U ∧ ∀ K, IsCompact (closure K) → closure K ⊆ U →
    IsCompact (closure (plurisubharmonicHull U K)) ∧ closure (plurisubharmonicHull U K) ⊆ U

variable {U K L : Set (Fin n → ℂ)}

@[simp] theorem plurisubharmonicHull_empty (U : Set (Fin n → ℂ)) :
    plurisubharmonicHull U ∅ = ∅ := by
  ext
  simp [plurisubharmonicHull]

theorem subset_plurisubharmonicHull (h : K ⊆ U) : K ⊆ plurisubharmonicHull U K :=
  fun z hz => ⟨h hz, ⟨z, hz⟩, fun u _ => le_biSup u hz⟩

/-- The plurisubharmonic hull is monotone, in the stronger form that `K` need only lie in `L`
together with the hull of `L`. Monotonicity for `K ⊆ L` is the special case
`plurisubharmonicHull_mono (subset_union_of_subset_left h _)`. -/
theorem plurisubharmonicHull_mono (h : K ⊆ L ∪ plurisubharmonicHull U L) :
    plurisubharmonicHull U K ⊆ plurisubharmonicHull U L := by
  rintro z ⟨hz, ⟨w, hw⟩, hle⟩
  refine ⟨hz, ?_, fun u hu => (hle u hu).trans (iSup₂_le fun x hx => ?_)⟩
  · rcases h hw with hw | hw
    · exact ⟨w, hw⟩
    · exact hw.2.1
  · rcases h hx with hx | hx
    · exact le_biSup u hx
    · exact hx.2.2 u hu

@[simp] theorem plurisubharmonicHull_idem (U K : Set (Fin n → ℂ)) :
    plurisubharmonicHull U (plurisubharmonicHull U K) = plurisubharmonicHull U K := by
  refine Subset.antisymm ?_ (subset_plurisubharmonicHull fun _ hz => hz.1)
  rintro z ⟨hz, ⟨w, hw⟩, hle⟩
  exact ⟨hz, hw.2.1, fun u hu => (hle u hu).trans (iSup₂_le fun _ hx => hx.2.2 u hu)⟩

end MathlibExt.SeveralComplexVariables
