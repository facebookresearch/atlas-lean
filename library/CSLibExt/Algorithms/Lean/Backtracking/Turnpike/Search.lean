/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Insert
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Sub.Unbundled.Basic

/-!
# Two-way turnpike reconstruction inside a fixed span

The input to one state is its placed coordinate set and the multiset of still unspent
distance occurrences. Use the largest residual occurrence or its reflection in the
span. Before recurring, verify that every incident gap is available *with multiplicity*.
The depth counts unplaced points, not distinct gap values.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.Turnpike
open Int.Turnpike Finset MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

/-- **Maximum gap, or zero if the multiset is empty.** Only this choice of a branch
coordinate forgets multiplicities. Testing and subtracting a proposed insertion do not.

Source: maximum-residual formulation of the turnpike problem developed here. -/
abbrev peak (D : Multiset ℕ) : ℕ := D.sup

/-- **Maximum residual gap dominates all occurrences.** When any positive gap remains,
the chosen maximum is itself an occurrence in the residual multiset.

Source: finite-maximum properties used by the turnpike branch proof here. -/
theorem peak_spec (D : Multiset ℕ) : (∀ d ∈ D, d ≤ peak D) ∧
    (D.toFinset.Nonempty → peak D ∈ D) := by
  refine ⟨fun _ m => Multiset.le_sup m, ?_⟩
  intro ne
  obtain ⟨d, m, eq⟩ := exists_mem_eq_sup D.toFinset ne id
  have e : peak D = D.toFinset.sup id := le_antisymm
    (Multiset.sup_le.mpr fun _ h => le_sup (f := id) (Multiset.mem_toFinset.mpr h))
    (Finset.sup_le fun _ h => Multiset.le_sup (Multiset.mem_toFinset.mp h))
  rw [e, eq]; exact Multiset.mem_toFinset.mp m

/-- **All exact completions after a prescribed number of insertions.** Assume that
$0,W$ are already placed and that all placed points lie in $[0,W]$. Both endpoint
choices are tried, but a midpoint or a reconstruction reached in two orders appears
only once. With no insertions left, a nonempty residual is a failure, not a completion.

Source: exact integer-line backtracking algorithm and proof given here. -/
def complete (W : ℤ) : ℕ → Finset ℤ → Multiset ℕ → Finset (Finset ℤ)
  | 0,S,R => if R=0 then {S} else ∅
  | t+1,S,R =>
    let r : ℤ := peak R
    ({r,W-r} : Finset ℤ).biUnion fun x =>
      let add := incident S x
      if x ∉ S ∧ 0 ≤ x ∧ x ≤ W ∧ add ≤ R then complete W t (insert x S) (R-add) else ∅

private theorem remaining_nonempty {P S : Finset ℤ} (sub : S ⊆ P) (more : S.card < P.card)
    (zero : 0 ∈ S) (bound : ∀ p ∈ P, 0 ≤ p) : (pending P S).toFinset.Nonempty := by
  obtain ⟨x,hp,hs⟩ : ∃ x ∈ P, x ∉ S := by
    by_contra! all; have := card_le_card (show P ⊆ S from fun x h => all x h); omega
  have lt : 0 < x := lt_of_le_of_ne (bound x hp) (fun eq => hs (eq ▸ zero))
  exact ⟨_,Multiset.mem_toFinset.mpr (mem_pending.mpr ⟨0,sub zero,x,hp,lt,.inr hs,rfl⟩)⟩

/-- **Exact state invariant in both directions.** With the two extremes placed and all
placed points in range, the search returns precisely the in-range supersets of the right
cardinality whose entire spectrum equals placed distances plus the supplied residual.
No consistency promise on that residual is needed.

Source: structural induction on the unplaced-point count, using `largest_pending`. -/
theorem mem_complete (W : ℤ) (t : ℕ) (S P : Finset ℤ) (R : Multiset ℕ) (lo : 0 ∈ S) (hi : W ∈ S)
    (box : ∀ x ∈ S, 0 ≤ x ∧ x ≤ W) : P ∈ complete W t S R ↔
    S ⊆ P ∧ (∀ x ∈ P, 0 ≤ x ∧ x ≤ W) ∧ P.card = S.card+t ∧ R+distances S = distances P := by
  induction t generalizing S R with
  | zero =>
    rw [complete]; constructor
    · intro h; split at h
      next eq => obtain rfl := mem_singleton.mp h; exact ⟨Subset.rfl,box,by omega,by simp [eq]⟩
      next => simp at h
    · rintro ⟨sub,_,size,sum⟩; have eq := eq_of_subset_of_card_le sub (by omega); subst P
      have zero : R=0 := add_right_cancel (sum.trans (zero_add _).symm)
      simp [zero]
  | succ t ih =>
    let r : ℤ := peak R
    have inside (x) (b : 0 ≤ x ∧ x ≤ W) : ∀ z ∈ insert x S, 0 ≤ z ∧ z ≤ W := by
      intro z m; rcases mem_insert.mp m with rfl|h
      · exact b
      · exact box _ h
    rw [complete,mem_biUnion]; constructor
    · rintro ⟨x,_,branch⟩; dsimp only at branch; split at branch
      next valid =>
        obtain ⟨fresh,left,right,afford⟩ := valid
        obtain ⟨sub,bounds,size,sum⟩ := (ih _ _ (mem_insert_of_mem lo) (mem_insert_of_mem hi)
          (inside x ⟨left,right⟩)).mp branch
        rw [card_insert_of_notMem fresh] at size; rw [distances_insert fresh,← add_assoc,
          tsub_add_cancel_of_le afford] at sum
        exact ⟨(subset_insert ..).trans sub,bounds,by omega,sum⟩
      next => simp at branch
    · rintro ⟨sub,bounds,size,sum⟩
      have rem : pending P S = R := add_right_cancel ((pending_add sub).trans sum.symm)
      have ne := remaining_nonempty sub (by omega) lo (fun x m => (bounds x m).1)
      rw [rem] at ne; have member := (peak_spec R).2 ne
      obtain ⟨x,choice,hp,fresh⟩ : ∃ x ∈ ({r,W-r} : Finset ℤ), x ∈ P ∧ x ∉ S := by
        rcases largest_pending (r := peak R) sub lo hi bounds (by rwa [rem])
          (by rw [rem]; exact (peak_spec R).1) with a|b
        · exact ⟨r,by simp,a⟩
        · exact ⟨W-r,by simp,b⟩
      have sub' := insert_subset hp sub
      have all := pending_add sub'; rw [distances_insert fresh,← sum,← add_assoc] at all
      have rest : pending P (insert x S)+incident S x = R := add_right_cancel all
      have afford : incident S x ≤ R := by rw [← rest]; exact Multiset.le_add_left _ _
      refine ⟨x,choice,?_⟩; simp only [ite_eq_left (And.intro fresh (And.intro (bounds x hp).1
        (And.intro (bounds x hp).2 afford)))]
      apply (ih _ _ (mem_insert_of_mem lo) (mem_insert_of_mem hi) (inside x (bounds x hp))).mpr
      refine ⟨sub',bounds,by rw [card_insert_of_notMem fresh]; omega,?_⟩
      rw [distances_insert fresh,← add_assoc,tsub_add_cancel_of_le afford,sum]

end Cslib.Algorithms.Lean.Turnpike
