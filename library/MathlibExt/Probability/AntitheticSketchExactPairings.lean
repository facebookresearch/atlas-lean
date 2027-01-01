/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Exact antithetic pairings of a signed stream counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, frequency moments of streams, pp. 75–76. Vadhan sketches frequency moments with
signs. The multiplicity obstruction for a perfectly stable paired counter is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AntitheticSketchExactPairings
open Finset

/-- **Squared counter on pairs of frequencies with opposite orientations.** Each pair
has a signed difference $d_i$. Its independent orientation either preserves or negates
that difference before accumulation. Adding a deterministic bias correction afterwards
does not change whether the result is constant across all sign choices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, frequency moments of streams, pp. 75–76. Vadhan estimates frequency moments by
a signed counter. The opposite-sign pairing model is defined here. -/
def squared {I : Type*} [Fintype I] (d : I → ℝ) (s : I → Bool) :=
  (∑ i,if s i then -d i else d i)^2

/-- **Stability needs at most one unequal pair, and multiplicity parity decides existence.**
For a fixed finite pairing the squared counter has one value for every orientation if
and only if no two different pairs have nonzero differences. For a supplied inventory
with even total size, grouping equal levels into pairs and leaving at most one unequal
pair is possible exactly when at most two distinct levels have odd multiplicity. The
inventory equation represents the equal pairs by their counts and the unmatched items
by a set of distinct levels of size zero or two; it includes zero-count levels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, frequency moments of streams, pp. 75–76. Vadhan uses signs to sketch the
second frequency moment. These deterministic stability and exact pairing criteria are derived
here. -/
theorem classify {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A] (d : I → ℝ) (n : A → ℕ)
    (even : Even (∑ a, n a)) :
    ((∀ s,squared d s=squared d (fun _ ↦ false)) ↔ ∀ i j,i≠j → d i=0 ∨ d j=0) ∧
      ((∃ (p : A → ℕ) (S : Finset A),(S.card=0 ∨ S.card=2) ∧
        ∀ a,n a=2*p a+(if a∈S then 1 else 0)) ↔ (univ.filter (fun a ↦ n a%2=1)).card≤2) := by
  classical
  have flip (S : Finset I) : squared d (fun i ↦ decide (i∈S))=((∑ i,d i)-2*∑ i∈S,d i)^2 := by
    have each i : (if decide (i∈S)=true then -d i else d i)=d i-2*(if i∈S then d i else 0) := by
      by_cases h : i∈S <;> simp [h]; ring
    unfold squared; simp_rw [each]; rw [sum_sub_distrib,← mul_sum,← sum_filter]; simp
  constructor
  · constructor
    · intro all i j ne
      have one (S : Finset I) := (flip S).symm.trans (all (fun i ↦ decide (i∈S)))
      have a := one {i}; have b := one {j}; have c := one {i,j}
      simp only [sum_singleton,sum_pair ne,squared,Bool.false_eq_true,ite_false] at a b c
      apply mul_eq_zero.mp; linear_combination (c-a-b)/8
    · intro all s; by_cases z : ∃ i,d i≠0
      · obtain ⟨i,hi⟩ := z; have other j (ne : j≠i) : d j=0 := (all i j ne.symm).resolve_left hi
        have atone : (∑ j,if s j then -d j else d j)=(if s i then -d i else d i) := by
          apply sum_eq_single i; · intro j _ ne; simp [other j ne]
          · simp
        have total : (∑ j,d j)=d i := sum_eq_single i (fun j _ ne ↦ other j ne) (by simp)
        simp [squared,atone,total]
      · push Not at z; simp [squared,z]
  · let S := univ.filter (fun a ↦ n a%2=1)
    have mem a : a∈S ↔ n a%2=1 := by simp [S]
    constructor
    · rintro ⟨p,T,card,fill⟩; have eq : S=T := by
        ext a; rw [mem,fill a]; by_cases h : a∈T <;> simp [h]
      change S.card ≤ 2; rw [eq]; omega
    · intro cap; let p := fun a ↦ n a/2
      have fill a : n a=2*p a+(if a∈S then 1 else 0) := by
        dsimp [p]; have h := Nat.mod_add_div (n a) 2
        by_cases e : n a%2=1 <;> simp [mem,e] <;> omega
      have h := sum_congr (s₁ := univ) rfl (fun a _ ↦ fill a)
      rw [sum_add_distrib,← mul_sum] at h; have cnt : (∑ a,if a∈S then 1 else 0)=S.card := by simp
      change (∑ a,n a)=2*(∑ a,p a)+(∑ a,if a∈S then 1 else 0) at h
      have parity : Even (2*(∑ a,p a)+S.card) := by rw [← cnt,← h]; exact even
      obtain ⟨k,hk⟩ := parity; change S.card≤2 at cap
      exact ⟨p,S,by omega,fill⟩

end MathlibExt.Probability.AntitheticSketchExactPairings
