/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ParentChildConsensus
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparing unrestricted and observed-arc consensus on six labels

All centers are rooted labeled out-trees on the same vertex set. Requiring their arcs to occur
in the input is an additional constraint. Here it raises the minimum full distance from 16 to 18.
-/

@[expose] public section

namespace ParentChildConsensus.SixLabel

open Finset

/-- Four trees rooted at 0: the selected branch is the parent of hub 1, and the hub is the
parent of the other three branches. -/
def family (i : Fin 4) : Tree (Fin 6) :=
  let j : Fin 6 := ⟨i.val + 2, by omega⟩
  let p (v : Fin 6) := if v = 1 then j else if v = j then 0 else 1
  let d (v : Fin 6) : ℕ := if v = 0 then 0 else if v = j then 1 else if v = 1 then 2 else 3
  ofParent 0 p d (by
    have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
    have h1 : j ≠ 1 := by intro h; have := congrArg Fin.val h; simp [j] at this
    intro v hv
    by_cases h : v = 1
    · simp [p, d, h, hj, Ne.symm h1]
    · by_cases g : v = j <;> simp [p, d, h, g, hj, h1, hv, Ne.symm h1])

/-- A center with the arc from root 0 directly to hub 1, the parent of all four branches. -/
def hubTree : Tree (Fin 6) :=
  ofParent 0 (fun v ↦ if v = 1 then 0 else 1)
    (fun v ↦ if v = 0 then 0 else if v = 1 then 1 else 2) (by
      intro v hv
      by_cases h : v = 1 <;> simp [h, hv])

-- The high-frequency arcs enter four branches from the hub. Selecting all four would
-- leave no way for the (necessarily external) root 0 to reach that hub in the union.
private def high : Finset (Fin 6 × Fin 6) := {(1,2), (1,3), (1,4), (1,5)}

private theorem union_bound (R : Tree (Fin 6)) (hs : R.1 ⊆ support family univ) :
    18 ≤ cost family univ R := by
  obtain ⟨r, hr⟩ := R.property
  let G : Digraph (Fin 6) := ⟨fun u v ↦ (u,v) ∈ R.1⟩
  have no0 : ∀ p : Fin 6, (p,0) ∉ support family univ := by decide +kernel
  have root : r = 0 := by
    by_contra h
    obtain ⟨p, hp, -⟩ := hr.2.2.1 0 (Ne.symm h)
    exact no0 p (hs hp)
  subst r
  have reaches : Relation.ReflTransGen G.Adj 0 1 := hr.2.2.2 1
  obtain eq | ⟨v, (hv : (0,v) ∈ R.1), _⟩ := Relation.ReflTransGen.cases_head_iff.mp reaches
  · exact (absurd eq (by decide))
  have branch : ∀ v : Fin 6, (0,v) ∈ support family univ → (1,v) ∈ high ∧ v ≠ 0 := by
    decide +kernel
  obtain ⟨inHigh, hn⟩ := branch v (hs hv)
  have missing : (1,v) ∉ R.1 := fun h ↦ (by decide : (0 : Fin 6) ≠ 1)
    ((hr.2.2.1 v hn).unique hv h)
  have hcard : R.1.card = 5 := card_edges R
  have cardHigh : high.card = 4 := by decide
  have ltHigh : (R.1 ∩ high).card < high.card := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h ↦ missing
      (mem_inter.mp (h.symm ▸ inHigh : (1,v) ∈ R.1 ∩ high)).1⟩)
  have counts : ∀ e ∈ support family univ,
      frequency family univ e = 1 + (if e ∈ high then 2 else 0) := by decide +kernel
  have hw : weight family univ R = 5 + 2 * (R.1 ∩ high).card := by
    unfold weight
    rw [sum_congr rfl fun e he ↦ counts e (hs he), sum_add_distrib, ← sum_filter]
    have eq : R.1.filter (· ∈ high) = R.1 ∩ high := by ext; simp
    simp [eq, hcard, Nat.mul_comm]
  have balanced := cost_add_twice_weight family univ R
  change cost family univ R + 2 * weight family univ R = 40 at balanced
  omega

private theorem unrestricted_bound (R : Tree (Fin 6)) : 16 ≤ cost family univ R := by
  by_cases hs : R.1 ⊆ support family univ
  · exact le_trans (by decide : 16 ≤ 18) (union_bound R hs)
  let observed := R.1 ∩ support family univ
  have ht : observed ⊂ R.1 := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦
    hs (h ▸ (inter_subset_right : observed ⊆ support family univ))⟩
  have hc := card_lt_card ht
  have hsize : R.1.card = 5 := card_edges R
  have zero : ∀ e : Fin 6 × Fin 6, e ∉ support family univ → frequency family univ e = 0 := by
    decide +kernel
  have maximum : ∀ e : Fin 6 × Fin 6, frequency family univ e ≤ 3 := by decide +kernel
  have hw : weight family univ R ≤ observed.card * 3 := calc
    _ = ∑ e ∈ observed, frequency family univ e :=
      (sum_subset inter_subset_left (fun e he h ↦ zero e fun h' ↦ h (mem_inter.mpr ⟨he, h'⟩))).symm
    _ ≤ ∑ _e ∈ observed, 3 := sum_le_sum fun e _ ↦ maximum e
    _ = _ := by simp
  have bal := cost_add_twice_weight family univ R
  change cost family univ R + 2 * weight family univ R = 40 at bal
  omega

/-- For these four distinct trees with common root 0, the minimum full parent-child distance is
16 among all rooted trees on the six labels, attained by the hub tree. Among trees supported
on the union of the four input edge sets, the minimum is 18, attained by the first input. -/
theorem exact_optima : Function.Injective family ∧ cost family univ hubTree = 16 ∧
    (∀ R : Tree (Fin 6), 16 ≤ cost family univ R) ∧
    (family 0).1 ⊆ support family univ ∧ cost family univ (family 0) = 18 ∧
    ∀ R : Tree (Fin 6), R.1 ⊆ support family univ → 18 ≤ cost family univ R :=
  ⟨by decide +kernel, by decide +kernel, unrestricted_bound,
    fun _ he ↦ mem_biUnion.mpr ⟨0, mem_univ _, he⟩, by decide +kernel, union_bound⟩

end ParentChildConsensus.SixLabel
