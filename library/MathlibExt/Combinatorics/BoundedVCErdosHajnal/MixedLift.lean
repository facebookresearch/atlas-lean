/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.Bigraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Lifting a bipartite pattern across mixed blocks

An outside vertex that sees both colors in every block can provide one extra row in a
bi-induced pattern. Column vertices are chosen first; pointwise purity bounds the union of
their exceptional sets inside any remaining row block.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- An outside vertex is mixed on a block when its row takes both Boolean values there. -/
@[expose] public def Mixed {V : Type*} (R : V → V → Bool) (x : V) (B : Finset V) : Prop :=
  ∀ c : Bool, ∃ y ∈ B, R x y = c

private theorem avoid_errors {V J : Type*} [Fintype J] (B : Finset V)
    (E : J → Finset V) {k : ℕ} (hj : Fintype.card J < k) (hb : B.Nonempty)
    (he : ∀ j, k * (E j).card ≤ B.card) : ∃ z ∈ B, ∀ j, z ∉ E j := by
  classical
  let U := univ.biUnion E
  have lt : U.card < B.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    calc
      _ ≤ k * ∑ j, (E j).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ j, k * (E j).card := mul_sum ..
      _ ≤ ∑ _j : J, B.card := sum_le_sum fun j _ => he j
      _ = Fintype.card J * B.card := by simp
      _ < k * B.card := Nat.mul_lt_mul_of_pos_right hj hb.card_pos
  obtain ⟨z, hz, hu⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨z, hz, fun j h => hu (mem_biUnion.mpr ⟨j, mem_univ _, h⟩)⟩

/-- Suppose a symmetric table has disjoint nonempty blocks outside `x`, each mixed on `x`,
whose cross rows make at most a `1/k` fraction of errors relative to a symmetric pattern table.
If the pattern on block indices contains `H` with its first row removed and `H` has fewer
than `k` columns, then the original table contains the full bipartite pattern. -/
public theorem lift_mixed {V K J : Type*} [Fintype J] {m k : ℕ} (H : Fin (m + 1) → J → Bool)
    (R : V → V → Bool) (rs : ∀ x y, R x y = R y x) (P : K → K → Bool)
    (ps : ∀ i j, P i j = P j i) (B : K → Finset V) (bn : ∀ i, (B i).Nonempty)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (x : V) (out : ∀ i, x ∉ B i)
    (mixed : ∀ i, Mixed R x (B i)) (hj : Fintype.card J < k)
    (herr : ∀ i j, i ≠ j → ∀ v ∈ B i, k * ((B j).filter fun y => R v y ≠ P i j).card ≤ (B j).card)
    (h : BiCopy (fun i : Fin m => H i.succ) P) : BiCopy H R := by
  classical
  obtain ⟨f, g, hfg, copy⟩ := h
  choose ys hys hyr using fun j => mixed (g j) (H 0 j)
  have pick (i : Fin m) : ∃ z ∈ B (f i), ∀ j, R z (ys j) = H i.succ j := by
    let E j := (B (f i)).filter fun z => R (ys j) z ≠ P (g j) (f i)
    obtain ⟨z, hz, he⟩ := avoid_errors (B (f i)) E hj (bn _) fun j =>
      herr _ _ (hfg i j).symm _ (hys j)
    refine ⟨z, hz, fun j => ?_⟩
    have e : R (ys j) z = P (g j) (f i) := by
      by_contra bad
      exact he j (mem_filter.mpr ⟨hz, bad⟩)
    rw [rs, e, ps, copy]
  choose zs hzs hzr using pick
  have neq {i j : K} {v w : V} (hij : i ≠ j) (hv : v ∈ B i) (hw : w ∈ B j) : v ≠ w :=
    fun e => disjoint_left.mp (dis i j hij) hv (e ▸ hw)
  have hi : Function.Injective zs := fun i j eq => by
    by_contra ne
    exact neq (f.injective.ne ne) (hzs i) (hzs j) eq
  have hg : Function.Injective ys := fun i j eq => by
    by_contra ne
    exact neq (g.injective.ne ne) (hys i) (hys j) eq
  let vs : Fin (m + 1) → V := Fin.cases x zs
  have nz (i) : x ≠ zs i := fun e => out _ (e ▸ hzs i)
  have ny (j) : x ≠ ys j := fun e => out _ (e ▸ hys j)
  have hvs : Function.Injective vs := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp
    · exact fun e => (nz _ e).elim
    · exact fun e => (nz _ e.symm).elim
    · exact fun e => congrArg Fin.succ (hi e)
  refine ⟨⟨vs, hvs⟩, ⟨ys, hg⟩, ?_, ?_⟩
  · intro i j
    induction i using Fin.cases with
    | zero => exact ny j
    | succ i => exact neq (hfg i j) (hzs i) (hys j)
  · intro i j
    induction i using Fin.cases with
    | zero => exact hyr j
    | succ i => exact hzr i j

end MathlibExt.Combinatorics.PureBlocks
