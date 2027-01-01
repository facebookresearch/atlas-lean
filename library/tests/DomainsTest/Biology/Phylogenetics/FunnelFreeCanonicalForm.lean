/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.FunnelFreeCanonicalForm
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-! A canonical one-edge NELP network can have infinitely many lengths. -/

namespace DomainsTest.Biology.Phylogenetics.FunnelFreeCanonicalForm

open WantedExt.Biology.FunnelFreeCanonicalFormWanted

-- All positive real lengths on a single edge. The frozen hypotheses do not
-- imply finiteness of length sets, even in the canonical NELP case.
private def oneEdge : WeightedDAG Unit where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1
  root := 0
  leaf := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
  leaves v := by
    change (∃ _ : Unit, (1 : Fin 2) = v) ↔ ∀ _ : Fin 1, (0 : Fin 2) ≠ v
    fin_cases v <;> decide
  lengths := fun _ => Set.Ioi 0
  lengths_nonempty _ := ⟨1, zero_lt_one⟩
  lengths_positive _ _ h := h
  acyclic := Digraph.IsTopologicalOrder.isAcyclic (σ := (Equiv.refl _).trans (finCongr (by simp)))
    (by rintro _ _ ⟨e, rfl, rfl⟩; decide)
  root_source _ := by decide
  reachable v := by
    fin_cases v
    · exact .refl
    · exact .single ⟨0, rfl, rfl⟩

private theorem oneEdge_simple : NoParallel oneEdge := fun _ _ _ => Subsingleton.elim (_ : Fin 1) _

private theorem oneEdge_canonical : IsCanonical oneEdge := by
  rintro _ ⟨⟨e, rfl⟩, f, h, _⟩
  exact (by decide : (0 : Fin 2) ≠ 1) h

private theorem oneEdge_nelp : NELP oneEdge := by
  let _instQ : Quiver (Fin oneEdge.vertexCount) := weightedQuiver oneEdge
  have emptyPrefix {a b : Fin oneEdge.vertexCount} (p : Quiver.Path a b) (hb : b = (0 : Fin 2)) :
      p.length = 0 := by
    cases p with
    | nil => rfl
    | cons p e => exact ((by decide : (1 : Fin 2) ≠ 0) (e.property.2.1.trans hb)).elim
  intro a b p q h
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q f =>
      have hq := q.eq_of_length_zero (emptyPrefix q f.property.1.symm)
      exact ((by decide : (1 : Fin 2) ≠ 0) (f.property.2.1.trans (hq.trans f.property.1.symm))).elim
  | cons p e =>
    have hlen := emptyPrefix p e.property.1.symm
    obtain rfl := p.eq_of_length_zero hlen
    obtain rfl := p.eq_nil_of_length_zero hlen
    cases q with
    | nil => exact ((by decide : (1 : Fin 2) ≠ 0) (e.property.2.1.trans e.property.1.symm)).elim
    | cons q f =>
      have hlen' := emptyPrefix q f.property.1.symm
      obtain rfl := q.eq_of_length_zero hlen'
      obtain rfl := q.eq_nil_of_length_zero hlen'
      simp only [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add] at h
      exact congrArg Quiver.Hom.toPath (Subtype.ext (Prod.ext (Subsingleton.elim (_ : Fin 1) _) h))

example : ∃ N : Network Unit, IsCanonical N.val ∧ NELP N.val ∧
    ∃ e, (N.val.lengths e).Infinite :=
  ⟨⟨oneEdge, oneEdge_simple⟩, oneEdge_canonical, oneEdge_nelp, (0 : Fin 1), Set.Ioi_infinite 0⟩

-- Choosing weight 1 gives an actual displayed tree in the network above.
private def unitTree : WeightedDAG Unit :=
  { oneEdge with
    lengths := fun _ => {1}
    lengths_nonempty := fun _ => ⟨1, rfl⟩
    lengths_positive := fun _ _ hd => (Set.mem_singleton_iff.mp hd) ▸ zero_lt_one }

example : IsDisplayed oneEdge unitTree := by
  have htree : IsTree unitTree := by
    refine ⟨Digraph.isRootedTree_iff.mpr ⟨?_, ?_, unitTree.reachable⟩, oneEdge_simple, ?_⟩
    · rintro _ ⟨e, _, he⟩
      exact unitTree.root_source e he
    · intro v hv
      change Fin 2 at v
      fin_cases v
      · exact (hv rfl).elim
      · exact ⟨(0 : Fin 2), ⟨(0 : Fin 1), rfl, rfl⟩, fun _ ⟨_, hs, _⟩ => hs.symm⟩
    · exact fun _ => Set.subsingleton_singleton
  have included : IsContained unitTree oneEdge :=
    ⟨Function.Embedding.refl _, Function.Embedding.refl _, rfl, fun _ => rfl,
      fun e => ⟨rfl, rfl, fun _ hd => unitTree.lengths_positive e _ hd⟩⟩
  let iso : Iso unitTree unitTree :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  exact ⟨htree, oneEdge_canonical, unitTree, unitTree, htree, included, .refl,
    oneEdge_canonical, ⟨iso⟩⟩

-- The uniqueness clause applies without a finiteness assumption on length sets.
example (C : Network Unit) (hc : IsCanonicalForm ⟨oneEdge, oneEdge_simple⟩ C) (hn : NELP C.val) :
    Nonempty (Iso oneEdge C.val) :=
  (funnelFreeCanonicalForm Unit ⟨oneEdge, oneEdge_simple⟩).2.2.2 oneEdge_canonical oneEdge_nelp
    C hc.1 hn hc.2

-- The middle vertex of a two-edge chain must disappear before reduction terminates.
private def twoStep : WeightedDAG Unit where
  vertexCount := 3
  edgeCount := 2
  source := Fin.castSucc
  target := Fin.succ
  root := 0
  leaf := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩
  leaves v := by
    change (∃ _ : Unit, (2 : Fin 3) = v) ↔ ∀ e : Fin 2, e.castSucc ≠ v
    fin_cases v <;> decide
  lengths := fun _ => {1}
  lengths_nonempty _ := Set.singleton_nonempty _
  lengths_positive _ _ h := (Set.mem_singleton_iff.mp h) ▸ zero_lt_one
  acyclic := Digraph.IsTopologicalOrder.isAcyclic (σ := (Equiv.refl _).trans (finCongr (by simp)))
    (by rintro _ _ ⟨e, rfl, rfl⟩; exact Nat.lt_succ_self e.val)
  root_source e := Fin.succ_ne_zero e
  reachable v := by
    have h : Relation.ReflTransGen (fun u v : Fin 3 => ∃ e : Fin 2, e.castSucc = u ∧ e.succ = v)
        0 1 := .single ⟨0, rfl, rfl⟩
    fin_cases v
    · exact .refl
    · exact h
    · exact h.tail ⟨1, rfl, rfl⟩

private theorem twoStep_simple : NoParallel twoStep :=
  fun _ _ eq => Fin.succ_inj.mp (Prod.mk.inj eq).2

private theorem middle_funnel : IsFunnel twoStep (1 : Fin 3) :=
  ⟨⟨(0 : Fin 2), rfl⟩, (1 : Fin 2), rfl, fun _ h => Fin.castSucc_inj.mp h⟩

example : ∃ C : Network Unit, IsCanonicalForm ⟨twoStep, twoStep_simple⟩ C ∧
    Relation.ReflTransGen Reduction twoStep C.val ∧ C.val ≠ twoStep := by
  obtain ⟨C, hc, path, _, _⟩ := (funnelFreeCanonicalForm Unit ⟨twoStep, twoStep_simple⟩).1
  refine ⟨C, hc, path, fun he => ?_⟩
  have canonical := hc.1
  rw [he] at canonical
  exact canonical _ middle_funnel

end DomainsTest.Biology.Phylogenetics.FunnelFreeCanonicalForm
