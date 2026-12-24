/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Relation.RelatesInSteps
public import MathlibExt.Combinatorics.Digraph.Distance

/-! # Directed walks and exact relation steps

A list walk in a digraph and a derivation of CSLib's step relation count the same edges.
The equivalence needs neither finite vertices nor decidable adjacency.
-/

public section

/-- A directed walk of exactly `n` edges from `a` to `b` exists if and only if `a` and `b`
are related by exactly `n` steps of adjacency. -/
theorem Digraph.reachesIn_iff_relatesInSteps {V : Type*} {G : Digraph V} {a b : V} {n : ℕ} :
    G.ReachesIn n a b ↔ Relation.RelatesInSteps G.Adj a b n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => simp only [reachesIn_succ, Relation.RelatesInSteps.succ'_iff, ih]
