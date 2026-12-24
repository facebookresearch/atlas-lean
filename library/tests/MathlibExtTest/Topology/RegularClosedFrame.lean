/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.RegularClosedFrame
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for regular closed sets and frames

In `ℝ`, the closed interval `[0, 1]` is regular closed while the single point `{0}` is not, since
its interior is empty. The frame of all regular closed sets contains both `∅` and the whole space.
-/

public section

open Topology.RegularClosed

/-- A closed interval is regular closed: it is the closure of the open interval. -/
example : IsRegularClosed (Set.Icc (0 : ℝ) 1) := by
  simp [IsRegularClosed, interior_Icc, closure_Ioo zero_ne_one]

/-- A single point of `ℝ` is not regular closed: its interior is empty. -/
example : ¬ IsRegularClosed ({0} : Set ℝ) := by
  simp [IsRegularClosed, interior_singleton]

/-- The full frame contains the empty set and the whole space. -/
example (T : Type*) [TopologicalSpace T] :
    ∅ ∈ (Frame.full T).carrier ∧ Set.univ ∈ (Frame.full T).carrier :=
  ⟨(Frame.full T).empty_mem, (Frame.full T).univ_mem⟩

/-- Every region of a frame is closed. -/
example {T : Type*} [TopologicalSpace T] (F : Frame T) {X : Set T} (hX : X ∈ F.carrier) :
    IsClosed X :=
  (F.isRegularClosed_of_mem X hX).isClosed
