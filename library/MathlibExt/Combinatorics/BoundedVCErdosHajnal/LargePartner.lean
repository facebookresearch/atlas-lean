/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.MixedLift
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.PatternUnion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A nearly spanning partner for a block

If each outside vertex has mixed adjacency on only a small fraction of blocks, one block is
mixed for few outside vertices. In a restricted table this leaves a large set attached to
that block with the same color everywhere.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

private theorem column_average {V : Type*} (S : Finset V) {k z n : ℕ} (hk : 0 < k) (hs : S.card ≤ n)
    (p : Fin k → V → Bool) (h : ∀ v ∈ S, z * (univ.filter fun i => p i v).card ≤ k) :
    ∃ i, z * (S.filter fun v => p i v).card ≤ n := by
  by_contra! hn
  have e : ∑ i, z * (S.filter fun v => p i v).card =
      ∑ v ∈ S, z * (univ.filter fun i => p i v).card := by
    simp only [card_filter, mul_sum]
    rw [sum_comm]
  have hle := sum_le_sum h
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin k)))
    (univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun i _ => hn i)
  rw [e] at hlt
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt hle
  exact (Nat.mul_le_mul_left k hs).not_gt (by simpa [mul_comm] using hlt.trans_le hle)

/-- In a `1/z`-restricted table, let `k` nonempty blocks together occupy at most `n/z`
vertices. Suppose every outside vertex is mixed on at most `k/z` blocks. Some block then has a
disjoint partner of size at least `n - 3n/z`, with all cross entries of the restricted color. -/
public theorem large_partner {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Bool)
    (sym : ∀ x y, R x y = R y x) {c : Bool} {z k : ℕ} (hk : 0 < k)
    (hr : Restricted R c z univ) (B : Fin k → Finset V) (hn : ∀ i, (B i).Nonempty)
    (hsmall : z * (univ.biUnion B).card ≤ Fintype.card V)
    (hm : ∀ v ∉ univ.biUnion B, ∃ M : Finset (Fin k),
      (∀ i, i ∈ M ↔ Mixed R v (B i)) ∧ z * M.card ≤ k) : ∃ i, ∃ T : Finset V,
      Disjoint (B i) T ∧ (∀ x ∈ B i, ∀ y ∈ T, R x y = c) ∧
      z * (Fintype.card V - T.card) ≤ 3 * Fintype.card V := by
  classical
  let U := univ.biUnion B
  let mixed i v := decide (Mixed R v (B i))
  have freq (v) (hv : v ∈ Uᶜ) : z * (univ.filter fun i => mixed i v).card ≤ k := by
    obtain ⟨M, hm, hM⟩ := hm v (mem_compl.mp hv)
    have e : (univ.filter fun i => mixed i v) = M := by ext i; simp [mixed, hm]
    simpa [e] using hM
  obtain ⟨i, hcol⟩ := column_average Uᶜ hk (card_le_univ _) mixed freq
  obtain ⟨a, ha⟩ := hn i
  let A := Uᶜ.filter fun v => mixed i v
  let E := univ.filter fun y => R a y ≠ c
  let T := (U ∪ A ∪ E)ᶜ
  have nots (y : V) (hy : y ∈ T) : y ∉ U ∧ y ∉ A ∧ R a y = c := by
    simpa [T, E, not_or, and_assoc] using hy
  refine ⟨i, T, disjoint_left.mpr (fun x hx h => (nots x h).1 (mem_biUnion.mpr
    ⟨i, mem_univ _, hx⟩)), ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨nu, nA, hc⟩ := nots y hy
    by_contra bad
    have mix : Mixed R y (B i) := by
      intro b
      by_cases eq : b = c
      · exact ⟨a, ha, (sym y a).trans (hc.trans eq.symm)⟩
      · exact ⟨x, hx, (sym y x).trans (by cases h : R x y <;> cases b <;> cases c <;> simp_all)⟩
    exact nA (mem_filter.mpr ⟨mem_compl.mpr nu, decide_eq_true mix⟩)
  · have sz : Fintype.card V - T.card ≤ U.card + A.card + E.card := calc
      _ = (U ∪ A ∪ E).card := by
        change _ - (U ∪ A ∪ E)ᶜ.card = _
        rw [card_compl, Nat.sub_sub_self (card_le_univ _)]
      _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    have ha' := hr a (mem_univ _)
    rw [card_univ] at ha'
    change z * E.card ≤ _ at ha'
    change z * A.card ≤ _ at hcol
    change z * U.card ≤ _ at hsmall
    have e := Nat.mul_le_mul_left z sz
    simp only [Nat.mul_add] at e
    omega

end MathlibExt.Combinatorics.PureBlocks
