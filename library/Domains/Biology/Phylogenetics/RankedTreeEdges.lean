/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RNNI
import Mathlib.Data.List.GetD

/-!
# Directed edges of ranked binary trees

Use the node identifiers of `RankedGeneTree`. Leaves have identifiers below `n` and
rank zero. A merger at step `t` has identifier `n + t` and rank `t + 1`. Thus comparing
any node to an internal node by identifier compares their ranks.
-/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree

namespace Domains.Biology.Phylogenetics.RankedSPR

variable {n : ℕ} {T R : RankedHistory n} {p q i j x u k : ℕ}

/-- The two children of merger `p` in a ranked history on `n` leaves, or the empty set
if `p` is outside the internal identifiers from `n` through `2 * n - 2`.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
def children (T : RankedHistory n) (p : ℕ) : Finset ℕ :=
  if n ≤ p ∧ p < 2 * n - 1 then {fstChild T (p - n), sndChild T (p - n)} else ∅

/-- The directed edges of the ranked tree, with the parent first and the child second.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
def edges (T : RankedHistory n) : Set (ℕ × ℕ) := {e | e.2 ∈ children T e.1}

/-- The children of an internal node are exactly the lineages merged at its step. -/
theorem children_merger (T : RankedHistory n) {t : ℕ} (ht : t < n - 1) :
    children T (n + t) = {fstChild T t, sndChild T t} := by
  simp [children, show n + t < 2 * n - 1 by omega]

/-- Every parent is internal, and every child has strictly smaller rank. -/
theorem bounds (h : x ∈ children T p) : n ≤ p ∧ p < 2 * n - 1 ∧ x < p := by
  unfold children at h
  split at h
  · rename_i hp
    have h₁ := fstChild_lt T (i := p - n) (by omega)
    have h₂ := sndChild_lt T (i := p - n) (by omega)
    simp only [mem_insert, mem_singleton] at h
    omega
  · simp at h

/-- Each internal node has two distinct children. Other identifiers have none. -/
theorem card_children (T : RankedHistory n) (p : ℕ) :
    #(children T p) = if n ≤ p ∧ p < 2 * n - 1 then 2 else 0 := by
  unfold children
  split
  · rename_i hp
    have ht : p - n < n - 1 := by omega
    have hne : fstChild T (p - n) ≠ sndChild T (p - n) := by
      intro he
      have hd := disjoint_nodeCluster_children T ht
      obtain ⟨a, ha⟩ := nodeCluster_nonempty T (x := fstChild T (p - n))
        (by have := fstChild_lt T ht; omega)
      rw [← he] at hd
      exact disjoint_left.mp hd ha ha
    simp [hne]
  · rfl

/-- A leaf lies below a merger exactly when it lies below one of the two children. -/
theorem mem_cluster (T : RankedHistory n) (hp : n ≤ p) (hp' : p < 2 * n - 1) {a : Fin n} :
    a ∈ nodeCluster T p ↔ ∃ x ∈ children T p, a ∈ nodeCluster T x := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp
  have ht : t < n - 1 := by omega
  rw [children_merger T ht, nodeCluster_merger T ht]
  simp

private theorem next_names (l : List ℕ) (hd : l.Nodup) {a b z : ℕ}
    (ha : a < b) (hb : b < l.length) :
    x ∈ (l.set a z).eraseIdx b ↔ x = z ∨ x ∈ l ∧ x ≠ l[a] ∧ x ≠ l[b] := by
  rw [List.mem_eraseIdx_iff_getElem]
  constructor
  · rintro ⟨k, hk, hkb, rfl⟩
    by_cases h : a = k
    · subst k
      simp
    · rw [List.getElem_set_ne h]
      exact .inr ⟨List.getElem_mem _, mt hd.getElem_inj_iff.mp (Ne.symm h),
        mt hd.getElem_inj_iff.mp hkb⟩
  · rintro (rfl | ⟨hx, hxa, hxb⟩)
    · exact ⟨a, by simp; omega, ha.ne, List.getElem_set_self _⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨k, by simpa, fun e => hxb (by subst k; rfl), ?_⟩
      exact List.getElem_set_ne (fun e => hxa (by subst k; rfl)) _

/-- At step `t`, the current lineages are exactly the nodes already born and not yet
taken as children. -/
theorem live (T : RankedHistory n) {t : ℕ} (ht : t ≤ n - 1) :
    x ∈ lineageNames T t ↔ x < n + t ∧ ∀ p < n + t, x ∉ children T p := by
  suffices (lineageNames T t).Nodup ∧ ∀ z, z ∈ lineageNames T t ↔
      z < n + t ∧ ∀ p < n + t, z ∉ children T p from this.2 x
  induction t with
  | zero =>
    refine ⟨List.nodup_range, fun z => ?_⟩
    simp only [lineageNames, List.mem_range, Nat.add_zero]
    exact ⟨fun hz => ⟨hz, fun p hp h => (bounds h).1.not_gt hp⟩, And.left⟩
  | succ t ih =>
    obtain ⟨hd, hl⟩ := ih (by omega)
    obtain ⟨hlow, hhi⟩ := mergeLo_lt_mergeHi T ht
    have hh : mergeHi T t < (lineageNames T t).length := by
      rw [length_lineageNames T (by omega)]
      exact hhi
    have hnew : n + t ∉ lineageNames T t := fun h => (lt_irrefl _ ((hl _).mp h).1)
    rw [lineageNames]
    refine ⟨List.Nodup.eraseIdx _ (hd.set hnew), fun z => ?_⟩
    rw [next_names _ hd hlow hh, hl, Nat.add_succ]
    have ch : z ∈ children T (n + t) ↔
        z = (lineageNames T t)[mergeLo T t] ∨ z = (lineageNames T t)[mergeHi T t] := by
      rw [children_merger T ht, fstChild, sndChild, List.getD_eq_getElem _ _ (hlow.trans hh),
        List.getD_eq_getElem _ _ hh, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | ⟨⟨hz, hp⟩, ha, hb⟩)
      · exact ⟨by omega, fun p h h' => by have := bounds h'; omega⟩
      · refine ⟨by omega, fun p h => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
        · exact hp _ h'
        · exact fun h' => (ch.mp h').elim ha hb
    · rintro ⟨hz, hp⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with h | h
      · have hn := mt ch.mpr (hp _ (Nat.lt_succ_self _))
        exact .inr ⟨⟨h, fun p h' => hp p (by omega)⟩, not_or.mp hn⟩
      · exact .inl h

/-- Children of a merger were live immediately before it. -/
theorem child_live (h : x ∈ children T p) : x ∈ lineageNames T (p - n) := by
  obtain ⟨h₁, h₂, _⟩ := bounds h
  have ht : p - n < n - 1 := by omega
  obtain ⟨hl, hh⟩ := mergeLo_lt_mergeHi T ht
  have he := length_lineageNames T ht.le
  simp only [children, ite_eq_left (And.intro h₁ h₂), mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · rw [fstChild, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [sndChild, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

/-- A node occurs as a child at most once in a ranked history. -/
theorem parent_unique (hp : x ∈ children T p) (hq : x ∈ children T q) : p = q := by
  have := bounds hp
  have := bounds hq
  rcases lt_trichotomy p q with h | h | h
  · exact ((live T (t := q - n) (by omega) |>.mp (child_live hq)).2 p (by omega) hp).elim
  · exact h
  · exact ((live T (t := p - n) (by omega) |>.mp (child_live hp)).2 q (by omega) hq).elim

/-- Every node strictly below the root has a parent. -/
theorem exists_parent (T : RankedHistory n) (hx : x < 2 * n - 2) : ∃ p, x ∈ children T p := by
  by_contra! h
  have he := (live T (t := n - 1) (x := x) le_rfl).mpr ⟨by omega, fun p _ => h p⟩
  rw [lineageNames_last T (by omega), List.mem_singleton] at he
  omega

/-- Agreement of the children up to any given identifier implies agreement of its cluster. -/
theorem cluster_congr (hk : k < 2 * n - 1)
    (h : ∀ p ≤ k, children T p = children R p) : nodeCluster T k = nodeCluster R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hn : k < n
    · rw [nodeCluster_leaf T hn, nodeCluster_leaf R hn]
    ext z
    rw [mem_cluster T (by omega) hk, mem_cluster R (by omega) hk, ← h k le_rfl]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    have hlt := (bounds hx).2.2
    rw [ih x hlt (hlt.trans hk) (fun p hp => h p (by omega))]

/-- The sets of children determine the ranked tree. -/
theorem children_injective (n : ℕ) : Function.Injective (children (n := n)) := by
  intro T R h
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    apply RNNI.clusters_injective n
    funext i
    exact cluster_congr (by omega) (fun p _ => congrFun h p)

end Domains.Biology.Phylogenetics.RankedSPR
