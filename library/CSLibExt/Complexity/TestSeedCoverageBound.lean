/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

private lemma follows {n : ℕ} (T : DecisionTree (Fin n)) (x y : Fin n → Bool)
    (h : ∀ i ∈ T.queried x, y i = x i) : T.eval y=T.eval x := by
  induction T with
  | leaf b => rfl
  | node i t f ht hf =>
    have e := h i (by simp [queried]); cases b : x i
    · have sub := hf (fun j hj => h j (by simp [queried,b,hj])); simp [eval,e,b,sub]
    · have sub := ht (fun j hj => h j (by simp [queried,b,hj])); simp [eval,e,b,sub]

private lemma ball_size {n : ℕ} (f : Fin n → Bool) (d : ℕ) :
    (univ.filter fun x : Fin n → Bool => (univ.filter fun i => x i ≠ f i).card ≤ d).card =
      ∑ j ∈ range (d + 1), n.choose j := by
  classical
  let diff (x : Fin n → Bool) := univ.filter fun i => x i ≠ f i
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := diff
      invFun := fun J i => if i ∈ J then !(f i) else f i
      left_inv := fun x => by funext i; cases a : x i <;> cases b : f i <;> simp [diff,a,b]
      right_inv := fun J => by ext i; cases b : f i <;> by_cases h : i ∈ J <;> simp [diff,h] }
  let low := (range (d + 1)).biUnion (fun j => (univ : Finset (Fin n)).powersetCard j)
  have eq : (univ.filter fun x => (diff x).card ≤ d).map e.toEmbedding = low := by
    ext J; simp only [mem_map,mem_filter,mem_univ,true_and,low,mem_biUnion,mem_range,
      mem_powersetCard,subset_univ]; constructor
    · rintro ⟨x,h,rfl⟩; exact ⟨(diff x).card,by omega,rfl⟩
    · rintro ⟨j,lt,card⟩; refine ⟨e.symm J,?_,e.apply_symm_apply _⟩
      change (e (e.symm J)).card ≤ d; rw [e.apply_symm_apply,card]; omega
  rw [← card_map (f := e.toEmbedding),eq,card_biUnion]; swap
  · intro a _ b _ ne; exact disjoint_left.mpr fun J ha hb => ne
      ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  simp

/-- **A seed-coverage obstruction for adaptive oracle testers.**
Let a finite family of deterministic Boolean query trees on $n$ input positions represent
the possible random seeds. Suppose they all accept the same reference word, and each uses
at most $q$ distinct positions on that word. For a finite target class $C$ and an integer
radius $d\ge0$, if $|C|\sum_{j=0}^{d}\binom nj<2^{\max\{n-q|R|,0\}}$, with $R$ the seed
set, some word is accepted by every seed yet differs from every member of $C$ in more than
$d$ positions. The bound needs no query budget on other inputs; repeated probes cost no
additional covered position. The tester need not use its seeds uniformly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.4, randomness observation before Theorem 6.44, p. 159; §7.1,
Definition 7.1, p. 174.
The book gives the randomness-versus-address-coverage observation for derandomized BLR;
the Hamming-ball criterion here applies to an arbitrary finite class. -/
theorem test_seed_coverage_bound {n q d : ℕ} {R : Type*} [Fintype R]
    (T : R → DecisionTree (Fin n)) (ref : Fin n → Bool) (yes : ∀ r, (T r).eval ref = true)
    (cost : ∀ r, ((T r).queried ref).card ≤ q) (C : Finset (Fin n → Bool))
    (gap : C.card * (∑ j ∈ range (d + 1), n.choose j) < 2 ^ (n - q * Fintype.card R)) :
    ∃ x : Fin n → Bool, (∀ r, (T r).eval x = true) ∧
      ∀ f ∈ C, d < (univ.filter fun i => x i ≠ f i).card := by
  classical
  let U := univ.biUnion fun r => (T r).queried ref
  let agree := Fintype.piFinset (fun i => if i ∈ U then {ref i} else univ)
  have used : U.card ≤ q*Fintype.card R := card_biUnion_le.trans (by
    have h := sum_le_sum (s := univ) fun r _ => cost r
    simpa [Nat.mul_comm] using h)
  have many : 2 ^ (n - q * Fintype.card R) ≤ agree.card := by
    have prod : agree.card = ∏ i : Fin n, if i ∈ Uᶜ then 2 else 1 := by
      simp only [agree,Fintype.card_piFinset]; apply prod_congr rfl; intro i _
      by_cases h : i ∈ U <;> simp [h]
    rw [prod, ← prod_filter,show univ.filter (fun i => i ∈ Uᶜ) = Uᶜ by ext; simp]
    simp only [prod_const,card_compl,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let near (f : Fin n → Bool) := univ.filter fun x : Fin n → Bool =>
    (univ.filter fun i => x i ≠ f i).card ≤ d
  have bound : (C.biUnion near).card ≤ C.card * ∑ j ∈ range (d + 1), n.choose j := calc
    _ ≤ ∑ f ∈ C, (near f).card := card_biUnion_le
    _ = _ := by simp [near,ball_size]
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt (gap.trans_le many))
  refine ⟨x,fun r => (follows (T r) ref x ?_).trans (yes r),?_⟩
  · intro i hi; have here : i ∈ U := mem_biUnion.mpr ⟨r,mem_univ _,hi⟩
    simpa [here] using Fintype.mem_piFinset.mp hx i
  · intro f hf; by_contra! small
    exact out (mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨mem_univ _,small⟩⟩)

end StatMech.OSSS.DecisionTree
