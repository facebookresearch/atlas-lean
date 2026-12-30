/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.GridRule
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.UniversalCycles.PairedGrid

/-!
# Deterministic approximate link-path packing with identical opposite coverage
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Paired path partition.** A family of $r$-sets has a paired partition when it is the
disjoint union of the $r+1$ consecutive faces of each of finitely many injective words of
length $2r$, and interchanging the two halves of every word also gives a disjoint
partition of that same family. The word pairs are indexed together, not chosen as two
unrelated partitions.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as links;
paired packing property)][glockJoosKuhnOsthus2020]. -/
@[expose] public def HasPairedPathPartition {V : Type*} [DecidableEq V] (r : ℕ)
    (H : Finset (Finset V)) : Prop :=
  ∃ C : Finset (Bool → (Fin (r + (r + 1) - 1) ↪ V)),
    (∀ w ∈ C, ∀ j, w true j = w false ⟨if j.val < r then j.val + r else j.val - r, by
      have h := j.isLt; split_ifs <;> omega⟩) ∧ ∀ z : Bool,
    (↑C : Set (Bool → (Fin (r + (r + 1) - 1) ↪ V))).PairwiseDisjoint
      (fun w ↦ pathCopy r (r + 1) (w z)) ∧
      C.biUnion (fun w ↦ pathCopy r (r + 1) (w z)) = H

private theorem paired_join {V : Type*} [DecidableEq V] {r : ℕ} {H K : Finset (Finset V)}
    (dis : Disjoint H K) (h : HasPairedPathPartition r H) (k : HasPairedPathPartition r K) :
    HasPairedPathPartition r (H ∪ K) := by
  classical
  obtain ⟨C, hc, pc⟩ := h
  obtain ⟨D, hd, pd⟩ := k
  refine ⟨C ∪ D, fun w hw ↦ (Finset.mem_union.mp hw).elim (hc w) (hd w), fun z ↦ ?_⟩
  let E := fun w : Bool → (Fin (r + (r + 1) - 1) ↪ V) ↦ pathCopy r (r + 1) (w z)
  have sep (i j) (hi : i ∈ C) (hj : j ∈ D) : Disjoint (E i) (E j) := dis.mono
    (fun e he ↦ (pc z).2 ▸ Finset.mem_biUnion.mpr ⟨i, hi, he⟩)
    (fun e he ↦ (pd z).2 ▸ Finset.mem_biUnion.mpr ⟨j, hj, he⟩)
  constructor
  · intro i hi j hj ij
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact (pc z).1 hi hj ij
    · exact sep i j hi hj
    · exact (sep j i hj hi).symm
    · exact (pd z).1 hi hj ij
  · rw [Finset.union_biUnion, (pc z).2, (pd z).2]

/-- **Projection to an ordinary path partition.** A paired partition of a family of
$r$-sets gives an exact partition into simple tight paths of $r+1$ edges.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as
links)][glockJoosKuhnOsthus2020]. -/
public theorem paired_to_path_partition {V : Type*} [DecidableEq V] {r : ℕ}
    {H : Finset (Finset V)} (hp : HasPairedPathPartition r H) : HasPathPartition r (r + 1) H := by
  classical
  obtain ⟨C, _, hc⟩ := hp
  let first := fun w : Bool → (Fin (r + (r + 1) - 1) ↪ V) ↦ w false
  refine ⟨C.image first, ?_, ?_⟩
  · intro f hf g hg ne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    exact (hc false).1 hi hj (fun h ↦ ne (congrArg first h))
  · rw [Finset.image_biUnion]; exact (hc false).2

/-- **Paired path partitions are a transversal tiling property.** On any finite alphabet,
for $r>0$, the paired path partition property accepts the empty family, disjoint unions,
and any transversal grid on $r$ classes of size $r+1$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as links;
paired grid criterion)][glockJoosKuhnOsthus2020]. -/
public theorem paired_path_grid_rule {V : Type*} [Fintype V] [DecidableEq V] (J : Type*)
    [DecidableEq J] (r : ℕ) [NeZero r] :
    GridPackingRule J r (r + 1) (HasPairedPathPartition (V := V) r) := by
  classical
  refine ⟨⟨∅, by simp, by simp⟩, fun _ _ ↦ paired_join, ?_⟩
  intro c A hc hf
  let L := Fin (r + 1)
  obtain ⟨lift, inj, chart⟩ := color_grid_chart (L := L) c A hc
    (fun j hj ↦ by simpa [L] using hf j hj)
  let row (u : Fin r → L) := Finset.univ.image fun j ↦ lift (j, u j)
  have ri : Function.Injective row := inj
  obtain ⟨B, w, E, swap, windows⟩ := paired_transversal_paths r
  let push (b : ↥B) (z : Bool) := (w z b).trans lift
  let C := Finset.univ.image push
  let win (b : ↥B) (z : Bool) (t : Fin (r + 1)) := Finset.univ.image fun j : Fin r ↦
    push b z ⟨t.val + j.val, by have h := t.isLt; have h' := j.isLt; omega⟩
  have winEq (b : ↥B) (z : Bool) (t : Fin (r + 1)) : win b z t = row (E z (b, t)) := by
    simpa only [win, push, row, Finset.image_image, Function.comp_def,
      Function.Embedding.trans_apply]
      using congrArg (Finset.image lift) (windows z b t)
  have mem (b : ↥B) (z : Bool) (e : Finset V) : e ∈ pathCopy r (r + 1) (push b z) ↔
      ∃ t, win b z t = e := by
    simp only [pathCopy, Finset.mem_image, Finset.mem_univ, true_and, win]
  refine ⟨C, ?_, fun z ↦ ⟨?_, ?_⟩⟩
  · intro v hv j
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    exact congrArg lift (swap b j)
  · intro v hv u hu hne
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    apply Finset.disjoint_left.mpr
    intro e he hh
    obtain ⟨i, hi⟩ := (mem b z e).mp he
    obtain ⟨j, hj⟩ := (mem a z e).mp hh
    have eq := (E z).injective (ri ((winEq b z i).symm.trans
      (hi.trans (hj.symm.trans (winEq a z j)))))
    exact hne (congrArg push (congrArg Prod.fst eq))
  · rw [← chart]
    change C.biUnion (fun w ↦ pathCopy r (r + 1) (w z)) = Finset.univ.image row
    ext e
    constructor
    · intro he
      obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp he
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i, hi⟩ := (mem b z e).mp h
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (winEq b z i).symm.trans hi⟩
    · intro he
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨⟨b, i⟩, hi⟩ := (E z).surjective u
      exact Finset.mem_biUnion.mpr ⟨push b, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (mem b z _).mpr ⟨i, (winEq b z i).trans (congrArg row hi)⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
