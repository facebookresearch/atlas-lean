/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes
public import Mathlib.Data.Fin.Rev

/-!
# Reversal symmetry of labeled consecutive-ones orders

Reversing every position preserves every interval row. With two or more columns the
endpoint labels are distinct, and the smaller-endpoint-first orientation selects exactly
one order from each reversal pair. The optimizer's count is of oriented orders: it is
twice the number of these representatives, not the number of reversal classes.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset
variable {m n : ℕ}

/-- **Read an order from its other end.** `flip σ` sends position `p` to `σ` of the reversed
position, `Fin.rev p`.

Source: reversal of a linear interval preserves contiguity. -/
@[expose] def flip (σ : Equiv.Perm (Fin n)) := Fin.revPerm.trans σ

/-- **Reversing twice recovers the same labeled order.** `flip (flip σ) = σ`.

Source: involutivity of `Fin.rev`. -/
theorem flip_twice (σ : Equiv.Perm (Fin n)) : flip (flip σ) = σ := by
  apply Equiv.ext; intro i; change σ (i.rev.rev) = σ i; simp

/-- **The consecutive-ones predicate is invariant under order reversal.** `Accepts A (flip σ)` holds
exactly when `Accepts A σ` holds.

Source: antitonicity of position reversal and the positional interval definition. -/
theorem accepts_flip (A : Fin m → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    Accepts A (flip σ) ↔ Accepts A σ := by
  have one (s : Equiv.Perm (Fin n)) (ok : Accepts A s) : Accepts A (flip s) :=
    fun r _ _ _ ij jk hi hk => ok r _ _ _ (Fin.rev_le_rev.mpr jk) (Fin.rev_le_rev.mpr ij) hk hi
  exact ⟨fun h => flip_twice σ ▸ one _ h,one _⟩

open Classical in
/-- **For at least two original columns, the count is twice the number of solutions whose left
endpoint has smaller ID than their right endpoint.** For `n + 2` columns, the count of `solve A` is
twice the number of permutations `σ` with `Accepts A σ` and `σ 0 < σ (Fin.last (n+1))`.

Source: fixed-point-free reversal pairing, proved here. -/
theorem count_reversals (A : Fin m → Fin (n + 2) → Bool) :
    (solve A).1 = 2 * (univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) =>
      Accepts A σ ∧ σ 0 < σ (Fin.last (n+1)))).card := by
  classical
  let start := fun σ : Equiv.Perm (Fin (n + 2)) => σ 0 < σ (Fin.last (n+1))
  have opposite (σ : Equiv.Perm (Fin (n + 2))) : start (flip σ) ↔ ¬start σ := by
    have ne : σ 0 ≠ σ (Fin.last (n+1)) := σ.injective.ne (by
      intro eq; have := congrArg Fin.val eq; simp at this)
    change σ (Fin.rev 0) < σ (Fin.rev (Fin.last _)) ↔ ¬σ 0 < σ (Fin.last _)
    simp only [Fin.rev_zero,Fin.rev_last]
    exact ⟨fun h => not_lt_of_gt h,fun h => lt_of_le_of_ne (le_of_not_gt h) ne.symm⟩
  let positive := univ.filter (fun σ => Accepts A σ ∧ start σ)
  let negative := univ.filter (fun σ => Accepts A σ ∧ ¬start σ)
  have union : univ.filter (Accepts A) = positive ∪ negative := by
    ext σ; simp [positive,negative]; tauto
  have dis : Disjoint positive negative := by
    apply disjoint_left.mpr; intro σ h g; exact (mem_filter.mp g).2.2 (mem_filter.mp h).2.2
  have bij : positive.card = negative.card := by
    apply card_bij (fun σ _ => flip σ)
    · intro σ h; obtain ⟨ok,left⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,(accepts_flip ..).mpr ok,fun bad => (opposite _).mp bad left⟩
    · intro a _ b _ e; simpa only [flip_twice] using congrArg flip e
    · intro σ h; obtain ⟨ok,right⟩ := (mem_filter.mp h).2
      exact ⟨flip σ,mem_filter.mpr ⟨mem_univ _,(accepts_flip ..).mpr ok,(opposite _).mpr right⟩,
        flip_twice σ⟩
  rw [(solve_spec A).1,union,card_union_of_disjoint dis,← bij,Nat.two_mul]

end Cslib.Algorithms.Lean.ConsecutiveOnes
