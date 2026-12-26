/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MaximumParsimonyDistance

/-!
# Tests for the maximum parsimony distance

Two quartet trees on the taxa `0, 1, 2, 3`, with vertex set `Fin 6`: in `quartet 0` the leaves
`0` and `1` are joined to the vertex `4` and the leaves `2` and `3` to the vertex `5`; in
`quartet 1` the leaves `0` and `2` are joined to `4` and the leaves `1` and `3` to `5`; in both,
`4` and `5` are joined. Checked: `quartet 0` and `quartet 1` are not isomorphic; the maximum
parsimony distance from `quartet 0` to itself is `0`, and from `quartet 0` to `quartet 1` it is
`1`; the unrooted SPR distance from `quartet 0` to itself is `0`; and on every unrooted binary
tree with taxa `Fin 4`, the character with constant value `2 : Fin 4` is convex.
-/

namespace DomainsTest.Biology.Phylogenetics.MaximumParsimonyDistance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
open Domains.Biology.Phylogenetics.MaximumParsimonyDistance

/-- `innerOf k x` is `4` when `x` is `0` or `k + 1`, and `5` otherwise. -/
private def innerOf (k : Fin 3) (x : Fin 6) : Fin 6 :=
  if x = 0 ∨ x = Fin.castLE (by omega) k.succ then 4 else 5

/-- `quartetAdj k u v` holds when one of `u`, `v` is a vertex `w < 4` and the other is
`innerOf k w`, or when `u` and `v` are `4` and `5` in either order. -/
private def quartetAdj (k : Fin 3) (u v : Fin 6) : Prop :=
  (u.val < 4 ∧ v = innerOf k u) ∨ (v.val < 4 ∧ u = innerOf k v) ∨ (u = 4 ∧ v = 5) ∨
    (u = 5 ∧ v = 4)

private instance instDecidableRelQuartetAdj (k : Fin 3) : DecidableRel (quartetAdj k) :=
  fun u v => by
    unfold quartetAdj
    infer_instance

/-- The graph on `Fin 6` with adjacency `quartetAdj k`. -/
private def quartetGraph (k : Fin 3) : SimpleGraph (Fin 6) where
  Adj := quartetAdj k
  symm := ⟨by
    intro u v h
    revert k u v
    decide⟩
  loopless := by
    refine ⟨fun u h => ?_⟩
    revert k u
    decide

private instance instDecidableRelQuartetGraphAdj (k : Fin 3) :
    DecidableRel (quartetGraph k).Adj := fun u v =>
  inferInstanceAs (Decidable (quartetAdj k u v))

private theorem quartetGraph_isTree (k : Fin 3) : (quartetGraph k).IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have hnb : ∀ v : Fin 6, v = 4 ∨ (quartetGraph k).Adj v 4 ∨ (quartetGraph k).Adj v 5 := by
      revert k
      decide
    have h54 : (quartetGraph k).Adj 5 4 := by
      revert k
      decide
    have hr : ∀ v, (quartetGraph k).Reachable v 4 := fun v => by
      rcases hnb v with rfl | h | h
      · rfl
      · exact h.reachable
      · exact h.reachable.trans h54.reachable
    exact SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨4, fun v => (hr v).symm⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    revert k
    decide

private theorem degree_leaf (k : Fin 3) (x : Fin 4) :
    (quartetGraph k).degree (Fin.castLE (by omega) x) = 1 := by
  revert k x
  decide

private theorem lt_of_degree (k : Fin 3) (v : Fin 6) (h : (quartetGraph k).degree v = 1) :
    v.val < 4 := by
  revert k v
  decide

/-- The unrooted binary tree on the taxa `Fin 4` with graph `quartetGraph k`, the taxon `x` at the
vertex `x`. -/
private noncomputable def quartet (k : Fin 3) : UnrootedBinaryTree (Fin 4) where
  V := Fin 6
  G := quartetGraph k
  isTree := quartetGraph_isTree k
  label := Equiv.ofBijective (fun x => ⟨Fin.castLE (by omega) x, degree_leaf k x⟩)
    ⟨fun x y h => by simpa [Fin.ext_iff] using h,
      fun v => ⟨⟨v.1.val, lt_of_degree k v.1 v.2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
  degree_eq_three := by
    intro v
    revert k v
    decide

/-- `quartet 0` and `quartet 1` are not isomorphic. -/
private theorem not_iso : ¬ (quartet 0).Iso (quartet 1) := by
  rintro ⟨e, he⟩
  have h0 : e (0 : Fin 6) = (0 : Fin 6) := he 0
  have h1 : e (1 : Fin 6) = (1 : Fin 6) := he 1
  have a0 : (quartetGraph 1).Adj (e (0 : Fin 6)) (e (4 : Fin 6)) :=
    e.map_adj_iff.mpr (show (quartetGraph 0).Adj 0 4 by decide)
  have a1 : (quartetGraph 1).Adj (e (1 : Fin 6)) (e (4 : Fin 6)) :=
    e.map_adj_iff.mpr (show (quartetGraph 0).Adj 1 4 by decide)
  rw [h0] at a0
  rw [h1] at a1
  have hno : ∀ w : Fin 6, ¬ ((quartetGraph 1).Adj 0 w ∧ (quartetGraph 1).Adj 1 w) := by decide
  exact hno _ ⟨a0, a1⟩

/-- The maximum parsimony distance from `quartet 0` to itself is `0`. -/
example : mpDist (quartet 0) (quartet 0) = 0 := (mpDist_metric _ _ (quartet 0)).1.mpr
  ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩

/-- The maximum parsimony distance from `quartet 0` to `quartet 1` is `1`. -/
example : mpDist (quartet 0) (quartet 1) = 1 := by
  have hpos : mpDist (quartet 0) (quartet 1) ≠ 0 := fun h =>
    not_iso ((mpDist_metric _ _ (quartet 0)).1.mp h)
  have hle := mpDist_le (quartet 0) (quartet 1)
  have hsq : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Fintype.card_fin, Nat.cast_ofNat, hsq] at hle
  have : (mpDist (quartet 0) (quartet 1) : ℝ) ≤ 1 := by linarith
  have : mpDist (quartet 0) (quartet 1) ≤ 1 := by exact_mod_cast this
  omega

/-- The unrooted SPR distance from `quartet 0` to itself is `0`. -/
example : sprDist (quartet 0) (quartet 0) = 0 := by
  rw [sprDist_def]
  exact Nat.le_zero.mp (Nat.sInf_le
    ⟨fun _ => quartet 0, rfl, ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩, fun i => i.elim0⟩)

/-- On every unrooted binary tree with taxa `Fin 4`, the character with constant value `2 : Fin 4`
is convex. -/
example (T : UnrootedBinaryTree (Fin 4)) : IsConvex T (fun _ : Fin 4 => (2 : Fin 4)) := by
  have h0 : charLength T.G (fun x => (T.label x).1) (fun _ : Fin 4 => (2 : Fin 4)) = 0 := by
    refine Nat.le_zero.mp (Nat.sInf_le ⟨fun _ => 2, fun _ => rfl, ?_⟩)
    classical
    unfold changeNumber
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun e he => ?_)
    rw [Finset.mem_filter] at he
    obtain ⟨-, he⟩ := he
    induction e using Sym2.ind with
    | mk u v => exact he rfl
  rw [isConvex_iff, h0, Set.range_const, Set.ncard_singleton]

end DomainsTest.Biology.Phylogenetics.MaximumParsimonyDistance
