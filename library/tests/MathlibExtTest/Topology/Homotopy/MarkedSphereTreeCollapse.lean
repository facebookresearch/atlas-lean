/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.MarkedSphereTreeCollapse

open Function Metric Set Topology ContinuousMap MarkedSphereGraph

noncomputable section

local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "I" => unitInterval

variable {L J : Type} {E T : Set (L × J)} {m : E → S} {Y : Type} [TopologicalSpace Y]
variable (P : Presentation E m Y) (p : S) (u : ∀ e, Path (m e) p)

example : Presentation E m (IntervalModel.space E m) := IntervalModel.model E m

example (e : E) : P.edge e 0 = P.sheet e.val.1 (m e) := (P.ends e).1

example (q : Y) : (∃ i x, P.sheet i x = q) ∨ (∃ j, P.hub j = q) ∨ ∃ e t, P.edge e t = q :=
  P.cover q

example (i : L) (j : J) : (SegmentGraph.graph E).Adj (.inl i) (.inr j) ↔ (i, j) ∈ E :=
  SegmentGraph.adjacent_iff E i j

example (i k : L) (j l : J) : ¬ (SegmentGraph.graph E).Adj (.inl i) (.inl k) ∧
    ¬ (SegmentGraph.graph E).Adj (.inr j) (.inr l) := SegmentGraph.same_side E i k j l

example (e : T) : SegmentGraph.segment T e 1 = SegmentGraph.vertex T (.inr e.val.2) :=
  (SegmentGraph.ends T e).2

example (e : E) (h : e.val ∈ T) (t : I) : residual (T := T) e t = joint L ↥(E \ T) :=
  in_tree e h t

example (e : E) (h : e.val ∉ T) (t : I) : residual (T := T) e t =
    circleArm (L := L) (⟨e.val, e.property, h⟩ : ↥(E \ T)) (turn t) := off_tree e h t

example : Surjective turn := turn_onto

example (t : I) : turn t = 1 ↔ t = 0 ∨ t = 1 := turn_pole t

example (s t : I) (h : s ≠ 0 ∧ s ≠ 1) : turn s = turn t ↔ s = t := by
  rw [turn_eq]; tauto

variable {C : Type}

example (i : L) : sphereArm (C := C) p i p = joint L C := sphere_joint p i

example (e : C) : circleArm (L := L) e 1 = joint L C := circle_joint e

example (i : L) : IsEmbedding (sphereArm (C := C) p i) := sphere_embedding p i

example (e : C) : IsEmbedding (circleArm (L := L) e) := circle_embedding e

example (y : bouquet L C) : y = joint L C ∨ (∃ i x, sphereArm p i x = y) ∨
    ∃ e x, circleArm e x = y := bouquet_cover p y

example {Z : Type} [TopologicalSpace Z] (z : Z) (a : L → C(S, Z)) (b : C → C(Circle, Z))
    (ha : ∀ i, a i p = z) (hb : ∀ e, b e 1 = z) : ∃! f : C(bouquet L C, Z),
    f (joint L C) = z ∧ (∀ i x, f (sphereArm p i x) = a i x) ∧
      ∀ e x, f (circleArm e x) = b e x := bouquet_maps p z a b ha hb

variable [Finite L] [Finite J] (sub : T ⊆ E) (tree : (SegmentGraph.graph T).IsTree)

example (r : L ⊕ J) : Nonempty ((ContinuousMap.id (SegmentGraph.carrier T)).HomotopyRel
    (.const _ (SegmentGraph.vertex T r)) {SegmentGraph.vertex T r}) :=
  SegmentGraph.rooted_contraction T tree r

example : ∃ f : Y ≃ₕ bouquet L ↥(E \ T),
    (∀ i x, f (P.sheet i x) = sphereArm p i x) ∧ ∀ j, f (P.hub j) = joint L ↥(E \ T) :=
  tree_splitting sub tree p P

example : ∃ f : Y ≃ₕ bouquet L ↥(E \ T), (∀ i x, f (P.sheet i x) = sphereArm p i x) ∧
    (∀ j, f (P.hub j) = joint L ↥(E \ T)) ∧ ∀ e t, f (P.edge e t) =
      (((u e).map (sphereArm (C := ↥(E \ T)) p e.val.1).continuous).trans
        ((residual (T := T) e).cast (sphere_joint p e.val.1) rfl)) t :=
  collapse_along_paths sub tree p P u

example (hc : (SegmentGraph.graph E).Connected) : ∃ T : Set (L × J), T ⊆ E ∧
    (SegmentGraph.graph T).IsTree ∧ ∃ f : IntervalModel.space E m ≃ₕ bouquet L ↥(E \ T),
      (∀ i x, f ((IntervalModel.model E m).sheet i x) = sphereArm p i x) ∧
      ∀ j, f ((IntervalModel.model E m).hub j) = joint L ↥(E \ T) :=
  connected_splitting (IntervalModel.model E m) hc p
