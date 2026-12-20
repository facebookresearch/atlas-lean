/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.AlkaneTrees
import Mathlib.Tactic.NormNum

/-!
# Alkane tree and alkyl radical tests

There is no tree on the empty vertex set, so there are no alkane trees or alkyl radicals with no
carbons, no alkane with no carbons, and one alkyl radical with no carbons, the empty one. The
single-vertex tree is an alkane tree and an alkyl radical with one carbon, and it is the only one
up to isomorphism.
-/

@[expose] public section

namespace DomainsTest.Chemistry.EnumerationTopology.AlkaneTrees

open Domains.Chemistry.EnumerationTopology

private theorem not_isTree_fin_zero (G : SimpleGraph (Fin 0)) : ¬ G.IsTree := fun h =>
  h.connected.nonempty.elim fun v => v.elim0

private theorem eq_bot_fin_one (G : SimpleGraph (Fin 1)) : G = ⊥ := by
  ext a b
  simp only [SimpleGraph.bot_adj, iff_false]
  intro h
  obtain rfl := Subsingleton.elim a b
  exact G.irrefl h

private theorem quot_isEmpty {α : Type} [IsEmpty α] (r : α → α → Prop) : IsEmpty (Quot r) :=
  ⟨fun q => Quot.ind (β := fun _ => False) (fun x => isEmptyElim x) q⟩

private instance : IsEmpty (AlkaneTree 0) := ⟨fun G => not_isTree_fin_zero G.1 G.2.1⟩

/-- There is no alkane tree with no carbons. -/
example : IsEmpty (AlkaneTree 0) := inferInstance

/-- There is no alkyl radical with no carbons. -/
example : IsEmpty (AlkylRadical 0) := ⟨fun p => p.1.2.elim0⟩

/-- No alkane has no carbons. -/
example : alkaneTreeCount 0 = 0 := by
  unfold alkaneTreeCount
  have := quot_isEmpty (fun G H : AlkaneTree 0 => Nonempty (SimpleGraph.Iso G.1 H.1))
  exact Nat.card_of_isEmpty

/-- The empty alkyl radical is counted once. -/
example : alkylRadicalCount 0 = 1 := by simp [alkylRadicalCount]

private theorem bot_isTree_fin_one : (⊥ : SimpleGraph (Fin 1)).IsTree :=
  SimpleGraph.isTree_iff_existsUnique_path.mpr ⟨⟨0⟩, fun v w => by
    obtain rfl := Subsingleton.elim v w
    refine ExistsUnique.intro SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil fun q _ => ?_
    cases q with
    | nil => rfl
    | cons h _ => exact absurd h (by simp)⟩

private theorem bot_neighborSet_ncard (v : Fin 1) :
    ((⊥ : SimpleGraph (Fin 1)).neighborSet v).ncard = 0 := by
  simp

/-- The tree with one vertex is an alkane tree with one carbon. -/
private def methaneSkeleton : AlkaneTree 1 :=
  ⟨⊥, bot_isTree_fin_one, fun v => by rw [bot_neighborSet_ncard]; norm_num⟩

/-- The tree with one vertex, rooted at it, is an alkyl radical with one carbon. -/
private def methylRadical : AlkylRadical 1 :=
  ⟨(⊥, 0), bot_isTree_fin_one, by
      show ((⊥ : SimpleGraph (Fin 1)).neighborSet 0).ncard ≤ 3
      rw [bot_neighborSet_ncard]; norm_num,
    fun v hv => absurd (Subsingleton.elim v 0) hv⟩

example : Nonempty (AlkaneTree 1) := ⟨methaneSkeleton⟩

example : Nonempty (AlkylRadical 1) := ⟨methylRadical⟩

/-- There is exactly one alkane with one carbon, methane. -/
example : alkaneTreeCount 1 = 1 := by
  unfold alkaneTreeCount
  have : Subsingleton (AlkaneTree 1) :=
    ⟨fun G H => Subtype.ext ((eq_bot_fin_one _).trans (eq_bot_fin_one _).symm)⟩
  have : Nonempty (Quot fun G H : AlkaneTree 1 => Nonempty (SimpleGraph.Iso G.1 H.1)) :=
    ⟨Quot.mk _ methaneSkeleton⟩
  exact Nat.card_unique

/-- There is exactly one alkyl radical with one carbon, methyl. -/
example : alkylRadicalCount 1 = 1 := by
  change Nat.card (Quot fun p q : AlkylRadical 1 =>
    ∃ e : SimpleGraph.Iso p.1.1 q.1.1, e p.1.2 = q.1.2) = 1
  have : Subsingleton (AlkylRadical 1) :=
    ⟨fun p q => Subtype.ext (Prod.ext ((eq_bot_fin_one _).trans (eq_bot_fin_one _).symm)
      (Subsingleton.elim _ _))⟩
  have : Nonempty (Quot fun p q : AlkylRadical 1 =>
      ∃ e : SimpleGraph.Iso p.1.1 q.1.1, e p.1.2 = q.1.2) := ⟨Quot.mk _ methylRadical⟩
  exact Nat.card_unique

end DomainsTest.Chemistry.EnumerationTopology.AlkaneTrees
