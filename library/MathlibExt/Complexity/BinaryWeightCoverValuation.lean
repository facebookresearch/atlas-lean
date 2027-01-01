/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Monomial covers determine the first possible nonzero weight bit.**
A family of square-free binary monomials defines a parity rule on subsets of the
coordinate set. For a nonempty subfamily $B$, its cost is its cardinality minus one
plus the number of coordinates its union misses. If every cost is at least $k$, the
number of true inputs is divisible by $2^k$. Under the same lower bound on all costs, its
divisibility by $2^{k+1}$ is equivalent to even parity of the number of cost-$k$ subfamilies.
The formula includes the constant monomial and makes no disjointness assumption on the supports.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 6.22, p. 149, relates odd support to full binary degree. The
cover-sensitive power-of-two congruence is proved here. -/
theorem binary_weight_cover_valuation {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (k : ℕ) :
    let W := ((univ : Finset (Finset I)).filter (fun x => Odd (A.filter (· ⊆ x)).card)).card
    let F := A.powerset.erase ∅
    let cost := fun B : Finset (Finset I) => B.card-1 + (Fintype.card I-(B.biUnion id).card)
    (∀ B∈F,k≤cost B) → 2^k ∣ W ∧ (2^(k+1) ∣ W ↔ Even (F.filter (fun B => cost B=k)).card) := by
  classical
  intro W F cost low
  let t := fun (x : Finset I) (m : Finset I) => if m⊆x then (-2:ℤ) else 0
  have prod' x B : (∏ m∈B,t x m) = if B.biUnion id⊆x then (-2:ℤ)^B.card else 0 := by
    dsimp only [t]; by_cases all : B.biUnion id⊆x
    · rw [ite_eq_left all]
      have yes m (hm : m∈B) := (subset_biUnion_of_mem id hm).trans all
      exact (prod_congr rfl (fun m hm => ite_eq_left (yes m hm))).trans (by simp)
    · rw [ite_eq_right all]
      obtain ⟨m,hm,bad⟩ : ∃ m∈B,¬m⊆x := by simpa [biUnion_subset_iff_forall_subset] using all
      exact prod_eq_zero hm (ite_eq_right bad)
  have sign x : (∏ m∈A, (1+t x m)) = if Odd (A.filter (· ⊆ x)).card then (-1:ℤ) else 1 := by
    have cell m : 1+t x m=if m⊆x then (-1:ℤ) else 1 := by dsimp only [t]; split_ifs <;> norm_num
    simp_rw [cell,←prod_filter,prod_const]; split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_odd_iff_even.mp h).neg_one_pow
  have supCount (b : Finset I) : ((univ : Finset (Finset I)).filter (b ⊆ ·)).card=
      2^(Fintype.card I-b.card) := by
    have eq : (univ.filter (b ⊆ ·) : Finset (Finset I))=Icc b univ := by ext; simp
    rw [eq,card_Icc_finset (subset_univ _),card_univ]
  have cell x : (if Odd (A.filter (· ⊆ x)).card then (2:ℤ) else 0)=
      -∑ B∈F,∏ m∈B,t x m := by
    have e := prod_one_add (f := t x) A; rw [sign] at e
    have q := sum_erase_add A.powerset (fun B => ∏ m∈B,t x m) (empty_mem_powerset A)
    change (∑ B∈F,∏ m∈B,t x m)+_= _ at q
    simp only [prod_empty] at q; split_ifs at e ⊢ <;> linarith only [e,q]
  have sum' : 2*(W:ℤ) = ∑ B∈F,-((-2:ℤ)^B.card)*2^(Fintype.card I-(B.biUnion id).card) := by
    have step := sum_congr (s₁ := (univ : Finset (Finset I))) rfl (fun x _ => cell x)
    simp only [←sum_filter,sum_const,nsmul_eq_mul,←sum_neg_distrib] at step
    rw [sum_comm] at step; change (W:ℤ)*2 = _ at step; rw [mul_comm] at step
    rw [step]; apply sum_congr rfl; intro B _
    simp only [prod',apply_ite Neg.neg,neg_zero,←sum_filter,
      sum_const,nsmul_eq_mul,supCount,Nat.cast_pow,Nat.cast_ofNat]; ring
  let sgn := fun B : Finset (Finset I) => (-1:ℤ)^(B.card+1)
  have signpow B (hB : B∈F) : -((-2:ℤ)^B.card)*2^(Fintype.card I-(B.biUnion id).card)=
      2*(sgn B*2^cost B) := by
    have ne : B≠∅ := (mem_erase.mp hB).1; have sz := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    dsimp only [sgn,cost]; rw [show (-2:ℤ)=(-1)*2 by norm_num,mul_pow,pow_add,pow_succ];
    have h : (2:ℤ)^B.card = 2*2^(B.card-1) := by rw [←pow_succ']; congr 1; omega
    rw [h]; ring
  have weight : (W:ℤ) = ∑ B∈F,sgn B*2^cost B := by
    rw [sum_congr rfl signpow,←mul_sum] at sum'; omega
  let T := ∑ B∈F,sgn B*2^(cost B-k)
  have wt : (W:ℤ)=2^k*T := by
    rw [weight]; dsimp only [T]; rw [mul_sum]; apply sum_congr rfl; intro B hB
    calc sgn B*2^cost B=sgn B*2^(k+(cost B-k)) := by rw [Nat.add_sub_of_le (low B hB)]
      _=_ := by rw [pow_add]; ring
  have parity : T ≡ ((F.filter (fun B => cost B=k)).card : ℤ) [ZMOD 2] := by
    have e B (hB : B∈F) : sgn B*2^(cost B-k) ≡ (if cost B=k then (1:ℤ) else 0) [ZMOD 2] := by
      by_cases eq : cost B=k
      · simp only [eq,Nat.sub_self,pow_zero,mul_one,ite_true]
        exact (show (-1:ℤ) ≡ 1 [ZMOD 2] by decide).pow _ |>.trans (by simp)
      · rw [ite_eq_right eq]; have ex : ∃ n,cost B-k=n+1 := ⟨cost B-k-1,by have := low B hB; omega⟩
        obtain ⟨n,hn⟩ := ex; rw [hn,pow_succ,Int.modEq_zero_iff_dvd]; exact ⟨sgn B*2^n,by ring⟩
    simpa only [←sum_filter,sum_const,nsmul_eq_mul,mul_one] using Int.ModEq.sum e
  have d : (2:ℤ)^k ∣ W := ⟨_,wt⟩
  refine ⟨by exact_mod_cast d,?_⟩
  have cancel : (2:ℤ)^(k+1) ∣ W ↔ 2 ∣ T := by
    rw [wt,pow_succ]; exact mul_dvd_mul_iff_left (by positivity)
  rw [←Int.natCast_dvd_natCast]; push_cast; rw [cancel,←Int.modEq_zero_iff_dvd];
  rw [show (T ≡ 0 [ZMOD 2]) ↔ (_ ≡ 0 [ZMOD 2]) from
    ⟨fun h => parity.symm.trans h,fun h => parity.trans h⟩,Int.modEq_zero_iff_dvd]
  exact_mod_cast even_iff_two_dvd.symm

end BooleanCube
