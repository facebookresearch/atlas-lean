/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WordRepresentable
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Permutation

namespace WordRepresentableTest
open SimpleGraph WordRepresentable

-- C₄ with a valid bipartite orientation and an invalid orientation of the same graph.
private def square := SimpleGraph.fromRel (fun a b : Fin 4 => a + 1 = b)
private instance : DecidableRel square.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x + 1 = y ∨ y + 1 = x)))
private abbrev good : List (Fin 4) := [0, 2, 1, 3]
private abbrev bad : List (Fin 4) := [0, 1, 2, 3]
private abbrev centers : List (Fin 4) := [2, 3]
example : checkOrder square good = true ∧ checkOrder square bad = false := by decide +kernel
example : ¬square.IsSemiTransitiveOrientation (first square bad) := by
  rw [← checkOrder_iff square bad (by decide +kernel)]; decide +kernel
private theorem square_rep : Represents (buildWord square good centers) square := by
  refine (buildWord_spec (by decide +kernel : good.Nodup) (by decide +kernel)
    ((checkOrder_iff square good (by decide +kernel)).mp (by decide +kernel)) centers
    (by decide) (by decide +kernel)).1
example : buildWord square good centers =
    [0, 2, 1, 3, 2, 0, 1, 3, 0, 2, 1, 3, 0, 2, 3, 1] := by decide +kernel
example : project (buildWord square good [2]) 2 0 = [0, 2, 2, 0] := by decide +kernel

-- A nonuniform representation of P₃; the center occurs twice, the last leaf once.
private def path := SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)
private instance : DecidableRel path.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)))
private abbrev uneven : List (Fin 3) := [0, 1, 0, 2, 1]
example : path.IsSemiTransitiveOrientation (first path uneven) := by
  apply first_semi; unfold Represents; decide +kernel
example : ¬path.IsTransitiveOrientation (first path uneven) := by
  intro h; have a : first path uneven 0 1 := by decide +kernel
  have b : first path uneven 1 2 := by decide +kernel
  exact (by decide +kernel : ¬first path uneven 0 2) (h.2.trans 0 1 2 a b)

-- The five-cycle is represented; adjoining a universal hub makes the six-vertex
-- odd wheel nonrepresentable. For the latter, witness a missing diagonal in every order.
private def pentagon := SimpleGraph.fromRel (fun a b : Fin 5 => a + 1 = b)
private instance : DecidableRel pentagon.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x + 1 = y ∨ y + 1 = x)))
example : Represents ([0, 4, 1, 0, 2, 1, 3, 2, 4, 3] : List (Fin 5)) pentagon := by
  unfold Represents; decide +kernel
private def link (a b : Fin 6) := a = 5 ∨ b = 5 ∨ (a.val + 1) % 5 = b.val
private instance : DecidableRel link := fun x y => by unfold link; infer_instance
private def wheel := SimpleGraph.fromRel link
private instance : DecidableRel wheel.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (link x y ∨ link y x)))
private abbrev labels : List (Fin 6) := [0, 1, 2, 3, 4, 5]
private def obstructs (l : List (Fin 6)) : List (Fin 6) → Bool
  | [a, b, c, d] => decide (first wheel l a b ∧ first wheel l b c ∧ first wheel l c d ∧
      first wheel l a d ∧ ¬(first wheel l a c ∧ first wheel l b d))
  | _ => false
private lemma rejects {p q : List (Fin 6)} (h : obstructs p q = true) :
    ¬wheel.IsSemiTransitiveOrientation (first wheel p) := by
  unfold obstructs at h; split at h
  · obtain ⟨a, b, c, d, missing⟩ := of_decide_eq_true h
    exact fun s => missing (diagonals s a b c d)
  · contradiction
-- Enumerate by choosing the next remaining label. This form reduces in the kernel.
private def orders : ℕ → List (Fin 6) → List (List (Fin 6))
  | 0, _ => [[]]
  | k+1, pool => pool.flatMap fun x => (orders k (pool.erase x)).map (x :: ·)
private lemma enumerates {p pool : List (Fin 6)} (perm : p.Perm pool) :
    p ∈ orders p.length pool := by
  induction p generalizing pool with
  | nil => simp [orders]
  | cons x t ih =>
    apply List.mem_flatMap.mpr; refine ⟨x, perm.mem_iff.mp List.mem_cons_self, ?_⟩
    exact List.mem_map.mpr ⟨t, ih (by simpa using perm.erase x), rfl⟩
private theorem wheel_fails : ¬∃ w, Represents w wheel := by
  rintro ⟨w, rep⟩; obtain ⟨p, pm, ok⟩ := (permutation_iff wheel labels (by decide +kernel)
    (by decide +kernel)).mp ⟨w, rep⟩
  have all : (orders 6 labels).all (fun l => (l.sublistsLen 4).any (obstructs l)) = true := by
    decide +kernel
  have perm := List.mem_permutations.mp pm
  have plen : p.length = 6 := perm.length_eq.trans rfl
  have found := enumerates perm
  rw [plen] at found
  obtain ⟨q, _, witness⟩ := List.any_eq_true.mp (List.all_eq_true.mp all p found)
  have covers (v : Fin 6) := perm.mem_iff.mpr
    (show v ∈ labels from (by decide +kernel : ∀ z : Fin 6, z ∈ labels) v)
  exact rejects witness ((checkOrder_iff wheel p covers).mp ok)

-- A full topological order need not be semi-transitive. Even with all vertices as
-- centers, the unchecked builder can then lose an actual edge of the square.
example : square.Adj 0 1 ∧
    ¬(project (buildWord square bad bad) 0 1).IsChain (· ≠ ·) := by decide +kernel

-- An empty inventory has no forward arcs, so the shortcut scan passes even on
-- the wheel which the exhaustive test proves is not word-representable.
example : checkOrder wheel [] = true ∧ ¬wheel.IsWordRepresentable :=
  ⟨by decide +kernel, wheel_fails⟩

end WordRepresentableTest
