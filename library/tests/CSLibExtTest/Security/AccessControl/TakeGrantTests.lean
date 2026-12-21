/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.TakeGrant
import Cslib.Foundations.Semantics.LTS.Relation
import Mathlib.Data.Fintype.Basic

/-! # Regression tests for the de jure take–grant rules -/

namespace Cslib.Security.AccessControl.TakeGrant.Tests

private abbrev Vertex := Fin 4
private abbrev Right := Fin 5

-- Rights 0–3 are read, write, take and grant. Right 4 is an additional right.
private def rightIndex : BasicRight → Right
  | .read => 0
  | .write => 1
  | .take => 2
  | .grant => 3

private def right : BasicRight ↪ Right :=
  ⟨rightIndex, by intro a b; cases a <;> cases b <;> decide⟩

-- Vertex 0 acts, vertices 1 and 2 start as objects, and vertex 3 starts absent.
-- Independently specified rows cover all pairs, including unmentioned and absent endpoints.
private def labels (vertices : Finset Vertex) (xy xz yz xu : Finset Right) (a b : Vertex) :
    Finset Right :=
  if a ∈ vertices ∧ b ∈ vertices then
    match a, b with
    | 0, 1 => xy
    | 0, 2 => xz
    | 1, 2 => yz
    | 0, 3 => xu
    | _, _ => ∅
  else ∅

private theorem labels_supported (vertices : Finset Vertex) (xy xz yz xu : Finset Right)
    {a b : Vertex} {r : Right} (hr : r ∈ labels vertices xy xz yz xu a b) :
    a ∈ vertices ∧ b ∈ vertices := by
  by_cases hab : a ∈ vertices ∧ b ∈ vertices
  · exact hab
  · simp [labels, hab] at hr

private def graph (vertices subjects : Finset Vertex) (xy xz yz xu : Finset Right) :
    ProtectionGraph Vertex right where
  vertices := vertices
  subjects := subjects ∩ vertices
  subjects_subset_vertices := Finset.inter_subset_right
  label := labels vertices xy xz yz xu
  endpoints_of_mem_label := labels_supported vertices xy xz yz xu

private theorem graph_vertices (vs ss : Finset Vertex) (xy xz yz xu : Finset Right) :
    (graph vs ss xy xz yz xu).vertices = vs := by
  unfold graph
  exact ProtectionGraph.vertices_mk Finset.inter_subset_right (labels_supported vs xy xz yz xu)

private theorem graph_subjects (vs ss : Finset Vertex) (xy xz yz xu : Finset Right) :
    (graph vs ss xy xz yz xu).subjects = ss ∩ vs := by
  unfold graph
  exact ProtectionGraph.subjects_mk Finset.inter_subset_right (labels_supported vs xy xz yz xu)

private theorem graph_label (vs ss : Finset Vertex) (xy xz yz xu : Finset Right) (a b : Vertex) :
    (graph vs ss xy xz yz xu).label a b = labels vs xy xz yz xu a b := by
  unfold graph
  exact ProtectionGraph.label_mk Finset.inter_subset_right (labels_supported vs xy xz yz xu) a b

attribute [local simp] graph_vertices graph_subjects graph_label

local notation "initial" => graph {0, 1, 2} {0} {2, 3} {1} {0} ∅
local notation "taken" => graph {0, 1, 2} {0} {2, 3} {0, 1} {0} ∅
local notation "granted" => graph {0, 1, 2} {0} {2, 3} {0, 1} {0, 1} ∅
local notation "noTarget" => graph {0, 1, 2} {0} {2, 3} ∅ {0} ∅
local notation "addedTarget" => graph {0, 1, 2} {0} {2, 3} {0} {0} ∅
local notation "newSubject" => graph {0, 1, 2, 3} {0, 3} {2, 3} {1} {0} ∅
local notation "newObject" => graph {0, 1, 2, 3} {0} {2, 3} {1} {0} {4}

-- Rewrite through the public constructor laws before deciding the finite fixture facts.
local macro "check_fixture" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) <;> decide))

-- Take from a passive object. The existing write right is retained and all other labels agree.
private theorem take_test : (Rule.take 0 1 2 {0}).Yields initial taken := by
  apply Rule.Yields.take <;> check_fixture

-- Grant to a passive object, without deleting the grantor's write right or the recipient's read right.
private theorem grant_test : (Rule.grant 0 1 2 {1}).Yields taken granted := by
  apply Rule.Yields.grant <;> check_fixture

-- Take creates a previously missing target edge when the copied rights are nonempty.
example : (Rule.take 0 1 2 {0}).Yields noTarget addedTarget := by
  apply Rule.Yields.take <;> check_fixture

-- Empty additions leave the whole graph unchanged, even when the target edge is absent.
example : (Rule.take 0 1 2 ∅).Yields noTarget noTarget := by
  apply Rule.Yields.take <;> check_fixture

example : (Rule.grant 0 1 2 ∅).Yields initial initial := by
  apply Rule.Yields.grant <;> check_fixture

-- Create admits an isolated subject as well as an object with a nonempty label, here an extra right.
example : (Rule.create 0 3 true ∅).Yields initial newSubject := by
  apply Rule.Yields.create <;> check_fixture

example : (Rule.create 0 3 false {4}).Yields initial newObject := by
  apply Rule.Yields.create <;> check_fixture

-- Remove drops just the selected rights, and deletes the edge when its label becomes empty.
example : (Rule.remove 0 2 {1}).Yields taken addedTarget := by
  apply Rule.Yields.remove <;> check_fixture

-- The grant right was not on this edge, so asking to remove it too has no extra effect.
example : (Rule.remove 0 2 {1, 3}).Yields initial noTarget := by
  apply Rule.Yields.remove <;> check_fixture

-- Guard regression tests consume only the public inductive API of `Rule.Yields`.
example (H : ProtectionGraph Vertex right) :
    ¬(Rule.take 0 1 2 {0}).Yields (graph {0, 1, 2} {0} {3} {1} {0} ∅) H := by
  have hno : right .take ∉ (graph {0, 1, 2} {0} {3} {1} {0} ∅).label 0 1 := by check_fixture
  intro h
  cases h
  contradiction

example (H : ProtectionGraph Vertex right) :
    ¬(Rule.take 0 1 2 ∅).Yields (graph {0, 1, 2} {0} {2, 3} {1} ∅ ∅) H := by
  have hno : ¬((graph {0, 1, 2} {0} {2, 3} {1} ∅ ∅).label 1 2).Nonempty := by check_fixture
  intro h
  cases h
  contradiction

example (H : ProtectionGraph Vertex right) : ¬(Rule.grant 0 1 1 {2}).Yields initial H := by
  intro h
  cases h
  contradiction

example (H : ProtectionGraph Vertex right) : ¬(Rule.grant 0 1 2 ∅).Yields noTarget H := by
  have hno : ¬((noTarget).label 0 2).Nonempty := by check_fixture
  intro h
  cases h
  contradiction

example (H : ProtectionGraph Vertex right) : ¬(Rule.create 0 1 false ∅).Yields initial H := by
  have hpresent : (1 : Vertex) ∈ (initial).vertices := by check_fixture
  intro h
  cases h
  contradiction

example (H : ProtectionGraph Vertex right) : ¬(Rule.remove 0 2 ∅).Yields noTarget H := by
  have hno : ¬((noTarget).label 0 2).Nonempty := by check_fixture
  intro h
  cases h
  contradiction

-- Check the empty run and a two-step run, using the independently specified graphs above.
example : (deJure right).CanReach initial initial := LTS.CanReach.refl _ _

private theorem twoSteps : Relation.ReflTransGen (deJure right).UnlabelledTr initial granted := by
  apply Relation.ReflTransGen.tail (b := taken)
  · exact Relation.ReflTransGen.single ⟨_, deJure_tr_iff.mpr take_test⟩
  · exact ⟨_, deJure_tr_iff.mpr grant_test⟩

-- A client can pass that run directly to CSLib's reachability API.
example : (deJure right).CanReach initial granted :=
  (LTS.reflTransGen_unlabelledTr_iff _).mp twoSteps

end Cslib.Security.AccessControl.TakeGrant.Tests
