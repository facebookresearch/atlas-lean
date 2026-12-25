/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Trees given by parent pointers

The graph joining every vertex but a root to
its parent, when parents are one level closer to the root, is connected, the distance to the
root is the level, and a vertex lies between the root and another vertex exactly when it is one
of its ancestors.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

variable {V : Type} (ρ : V) (par : V → V)

/- The graph joining every vertex other than `ρ` to its parent. -/
def parentGraph : SimpleGraph V := SimpleGraph.fromRel fun u w => u ≠ ρ ∧ par u = w

variable {ρ par} {dep : V → ℕ} (hpar : ∀ v, v ≠ ρ → dep (par v) + 1 = dep v)
include hpar

theorem parentGraph_adj {u w : V} :
    (parentGraph ρ par).Adj u w ↔ (u ≠ ρ ∧ par u = w) ∨ (w ≠ ρ ∧ par w = u) := by
  rw [parentGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e => ?_, h⟩
    subst e
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩ <;> have := hpar u hu <;> rw [hp] at this <;> omega

theorem dep_adj {u w : V} (h : (parentGraph ρ par).Adj u w) :
    dep u = dep w + 1 ∨ dep w = dep u + 1 := by
  rcases (parentGraph_adj hpar).mp h with ⟨hu, rfl⟩ | ⟨hw, rfl⟩
  · exact Or.inl (hpar u hu).symm
  · exact Or.inr (hpar w hw).symm

theorem dep_le_walk {a b : V} (q : (parentGraph ρ par).Walk a b) : dep a ≤ dep b + q.length := by
  induction q with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases dep_adj hpar hadj with h | h <;> omega

theorem reachable_root (v : V) : (parentGraph ρ par).Reachable v ρ := by
  induction hd : dep v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    by_cases hv : v = ρ
    · subst hv
      exact SimpleGraph.Reachable.refl _
    · have hp := hpar v hv
      have hadj : (parentGraph ρ par).Adj v (par v) :=
        (parentGraph_adj hpar).mpr (Or.inl ⟨hv, rfl⟩)
      exact hadj.reachable.trans (ih (dep (par v)) (by omega) (par v) rfl)

theorem connected_parentGraph : (parentGraph ρ par).Connected :=
  have : Nonempty V := ⟨ρ⟩
  SimpleGraph.Connected.mk fun u w => (reachable_root hpar u).trans (reachable_root hpar w).symm

/- The distance to the root is the level. -/
theorem dist_root (h0 : dep ρ = 0) (v : V) : (parentGraph ρ par).dist v ρ = dep v := by
  have hc := connected_parentGraph hpar
  refine le_antisymm ?_ ?_
  · induction hd : dep v using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      by_cases hv : v = ρ
      · subst hv
        simp
      · have hp := hpar v hv
        have hadj : (parentGraph ρ par).Adj v (par v) :=
          (parentGraph_adj hpar).mpr (Or.inl ⟨hv, rfl⟩)
        have h1 := ih (dep (par v)) (by omega) (par v) rfl
        have h2 := hc.dist_triangle (u := v) (v := par v) (w := ρ)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h2
        omega
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v ρ
    have := dep_le_walk hpar p
    omega

/- A walk that goes down as many levels as its length follows the parents. -/
theorem iterate_par_of_walk {a b : V} (q : (parentGraph ρ par).Walk a b)
    (hq : dep a = dep b + q.length) : par^[q.length] a = b := by
  induction q with
  | nil => rfl
  | @cons u w x hadj q ih =>
    rw [SimpleGraph.Walk.length_cons] at hq ⊢
    have hle := dep_le_walk hpar q
    rcases (parentGraph_adj hpar).mp hadj with ⟨hu, rfl⟩ | ⟨hw, rfl⟩
    · have := hpar u hu
      rw [Function.iterate_succ_apply]
      exact ih (by omega)
    · have := hpar w hw
      omega

/- A vertex lies between the root and `w` exactly when it is an ancestor of `w` (the root
being its own parent). -/
theorem between_root_iff (h0 : dep ρ = 0) (hρ : par ρ = ρ) (v w : V) :
    (parentGraph ρ par).dist ρ v + (parentGraph ρ par).dist v w = (parentGraph ρ par).dist ρ w ↔
      ∃ k, par^[k] w = v := by
  have hc := connected_parentGraph hpar
  rw [SimpleGraph.dist_comm (u := ρ) (v := v), SimpleGraph.dist_comm (u := ρ) (v := w),
    dist_root hpar h0, dist_root hpar h0]
  constructor
  · intro h
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist w v
    rw [SimpleGraph.dist_comm] at h
    exact ⟨q.length, iterate_par_of_walk hpar q (by omega)⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hu : par^[k] w = ρ
      · rw [hu, hρ]
        rwa [hu] at ih
      · have hp := hpar _ hu
        have hadj : (parentGraph ρ par).Adj (par^[k] w) (par (par^[k] w)) :=
          (parentGraph_adj hpar).mpr (Or.inl ⟨hu, rfl⟩)
        have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        have h2 := hc.dist_triangle (u := par (par^[k] w)) (v := par^[k] w) (w := w)
        have h3 := hc.dist_triangle (u := w) (v := par (par^[k] w)) (w := ρ)
        rw [dist_root hpar h0, dist_root hpar h0, SimpleGraph.dist_comm (u := w)] at h3
        omega

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel (parentGraph ρ par).Adj]

theorem neighborFinset_parentGraph (v : V) :
    (parentGraph ρ par).neighborFinset v =
      (if v = ρ then ∅ else {par v}) ∪ Finset.univ.filter (fun w => w ≠ ρ ∧ par w = v) := by
  ext w
  by_cases hv : v = ρ <;> simp [parentGraph_adj hpar, hv, eq_comm (a := par v)]

/- The degree of a vertex: its parent (unless it is the root) and its children. -/
theorem degree_parentGraph (v : V) :
    (parentGraph ρ par).degree v =
      (if v = ρ then 0 else 1) + (Finset.univ.filter (fun w => w ≠ ρ ∧ par w = v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_parentGraph hpar,
    Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs with hv
    · exact Finset.disjoint_empty_left _
    · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      rintro ⟨-, hw, hpv⟩
      have h1 := hpar v hv
      have h2 := hpar (par v) hw
      rw [hpv] at h2
      omega

omit [Fintype V] [DecidableEq V] [DecidableRel (parentGraph ρ par).Adj] in
theorem isTree_parentGraph [Finite V] : (parentGraph ρ par).IsTree := by
  classical
  have := Fintype.ofFinite V
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_parentGraph hpar, ?_⟩
  have hE : (parentGraph ρ par).edgeFinset =
      (Finset.univ.erase ρ).image fun v => s(v, par v) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, parentGraph_adj hpar,
        Finset.mem_image]
      constructor
      · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
        · exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩
        · exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, Sym2.eq_swap⟩
      · rintro ⟨v, hv, he⟩
        have hv' := (Finset.mem_erase.mp hv).1
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hv', rfl⟩
        · exact Or.inr ⟨hv', rfl⟩
  have hinj : Set.InjOn (fun v => s(v, par v)) ((Finset.univ.erase ρ : Finset V) : Set V) := by
    intro v hv w hw he
    have hv' : v ≠ ρ := by simpa using hv
    have hw' : w ≠ ρ := by simpa using hw
    rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · have e1 := hpar v hv'
      have e2 := hpar w hw'
      rw [h2] at e1
      rw [← h1] at e2
      omega
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hE,
    Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ ρ),
    Finset.card_univ, Nat.card_eq_fintype_card]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨ρ⟩
  omega

end Finite

end WantedExt.Biology.TBRKernelWanted.Kernel
