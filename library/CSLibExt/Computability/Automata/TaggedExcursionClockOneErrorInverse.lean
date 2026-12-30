/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Decoding a tagged return clock with a damaged frequency -/

@[expose] public section
namespace TourDeck
open Finset

/-- **The clock gives equal weight to all subsets of a chosen size.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the transition model. The sampling weights are local. Defined here. -/
def wt (n k : Nat) : ℚ := 1 / (((n+1:Nat) : ℚ)*(n.choose k : ℚ))

/-- **The frequency of an extra clock duration on the tagged tour.**
After the compulsory part, select a number of optional segments uniformly from
zero through their number, then a uniform subset of that size. Every selected
segment is traversed once; its length is positive in the decoding theorem.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
unary state moves. The randomized tour clock is local. Defined here. -/
def freq {n : Nat} (w : Fin n → Nat) (t : Nat) : ℚ :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, if (∑ i ∈ S,w i)=t then wt n S.card else 0

private theorem mass {n : Nat} (w : Fin n → Nat) (T : Nat) (total : ∑ i, w i = T) :
    (∑ t ∈ range (T+1),freq w t)=1 := by
  classical
  unfold freq; rw [sum_comm]; have col (S : Finset (Fin n)) :
      (∑ t ∈ range (T+1),if (∑ i ∈ S,w i)=t then wt n S.card else 0)=wt n S.card := by
    have le:=sum_le_sum_of_subset_of_nonneg (f:=w) (subset_univ S) (fun _ _ _ => Nat.zero_le _)
    rw [sum_ite_eq]; simp [mem_range,show (∑ i ∈ S,w i)<T+1 by omega]
  simp only [col]; rw [sum_powerset]; simp only [sum_powersetCard,card_univ,Fintype.card_fin]
  have unit k (m : k ∈ range (n+1)) : n.choose k • wt n k=1/((n+1:Nat):ℚ) := by
    have h:=Nat.choose_pos (by simpa only [mem_range,Nat.lt_succ_iff] using m)
    dsimp [wt]; rw [nsmul_eq_mul]; push_cast; field_simp
  rw [sum_congr rfl unit]; simp [nsmul_eq_mul,show (n:ℚ)+1≠0 by positivity]

private theorem flip {n : Nat} (w : Fin n → Nat) (T : Nat) (total : ∑ i, w i = T)
    (t : Nat) (le : t ≤ T) : freq w (T-t)=freq w t := by
  classical
  unfold freq; refine sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_powerset.mpr (subset_univ _)
  · intros; exact mem_powerset.mpr (subset_univ _)
  · intros; exact compl_compl _
  · intros; exact compl_compl _
  · intro S _; have sum:=sum_compl_add_sum S w
    have sz:=card_le_univ S; simp only [Fintype.card_fin] at sz
    have c : wt n Sᶜ.card=wt n S.card := by simp [wt,card_compl,Nat.choose_symm sz]
    have pair : (∑ i ∈ Sᶜ,w i)+(∑ i ∈ S,w i)=T := sum.trans total
    have eq : (∑ i ∈ S,w i)=T-t ↔ (∑ i ∈ Sᶜ,w i)=t := by omega
    simp only [eq,c]

private theorem first {n : Nat} (w : Fin n → Nat) (pos : ∀ i, 0 < w i) :
    freq w 0 = 1 / (n + 1 : ℚ) := by
  classical
  have test (S : Finset (Fin n)) : (∑ i ∈ S,w i)=0 ↔ S=∅ := by
    constructor
    · intro e; by_contra n; obtain ⟨i,im⟩:=nonempty_iff_ne_empty.mpr n
      have le:=single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) im; have :=pos i; omega
    · rintro rfl; simp
  simp [freq,test,wt]

private theorem triangular {n : Nat} (w W : Fin n → Nat) (sorted : Monotone W) (k : Fin n)
    (before : ∀ i < k, w i = W i) (lt : w k < W k) : freq W (w k) < freq w (w k) := by
  classical
  let term := fun (v : Fin n → Nat) (S : Finset (Fin n)) =>
    if (∑ i ∈ S,v i)=w k then wt n S.card else 0
  have positive (S : Finset (Fin n)) : 0<wt n S.card := by
    have m:=card_le_univ S; simp only [Fintype.card_fin] at m
    have :=Nat.choose_pos m; dsimp [wt]; positivity
  apply Finset.sum_lt_sum (f:=term W) (g:=term w)
  · intro S _; by_cases eq : (∑ i ∈ S,W i)=w k
    · have low i (im : i ∈ S) : i<k := by
        by_contra! rev; have h:=sorted rev
        have l:=single_le_sum (f:=W) (fun _ _ => Nat.zero_le _) im; omega
      have same : (∑ i ∈ S,w i)=w k := (sum_congr rfl (fun i im => before i (low i im))).trans eq
      simp [term,eq,same]
    · simp [term,eq]; split_ifs <;> linarith [positive S]
  · refine ⟨{k},by simp,?_⟩; simpa [term,lt.ne.symm] using positive {k}

private theorem correct (T : Nat) (f g : Nat → ℚ) (x y : Nat) (xb : x ≤ T) (yb : y ≤ T)
    (same : ∀ k ≤ T, k ≠ x → k ≠ y → f k = g k) (balance : (∑ k ∈ range (T + 1), (f k - g k)) = 0)
    (mirror : ∀ k ≤ T, f (T - k) - g (T - k) = f k - g k) : ∀ k ≤ T, f k = g k := by
  classical
  let d:=fun k => f k-g k
  have supp k (m : k ∈ range (T+1)) (ne : k ∉ ({x,y}:Finset Nat)) : d k=0 := by
    simp only [mem_insert,mem_singleton,not_or] at ne
    exact sub_eq_zero.mpr (same k (by simpa using m) ne.1 ne.2)
  have zero : (∑ k ∈ ({x,y}:Finset Nat),d k)=0 := by
    have sub : ({x,y}:Finset Nat)⊆range (T+1) := by
      intro i im; simp only [mem_insert,mem_singleton] at im
      rcases im with rfl|rfl <;> simp <;> omega
    rw [sum_subset sub supp]; exact balance
  by_cases xy : x=y
  · subst y; simp only [insert_eq_of_mem (mem_singleton_self _),sum_singleton] at zero
    intro k kb; by_cases e : k=x
    · subst k; exact sub_eq_zero.mp zero
    · exact same k kb e e
  rw [sum_pair xy] at zero
  have dx : d x=0 := by
    by_contra nz; have dy : d y≠0 := by intro h; rw [h,add_zero] at zero; exact nz zero
    have neq : d x≠d y := by intro eq; apply nz; linarith only [zero,eq]
    have pick k (kb : k≤T) (nn : d k≠0) : T-k=x ∨ T-k=y := by
      by_contra! miss; have s:=same (T-k) (by omega) miss.1 miss.2
      apply nn; change f k-g k=0; rw [←mirror k kb,s,sub_self]
    have xm:=mirror x xb; have ym:=mirror y yb; change d (T-x)=d x at xm; change d (T-y)=d y at ym
    rcases pick x xb nz with a|a <;> rcases pick y yb dy with b|b <;> grind
  intro k kb; rcases eq_or_ne k x with rfl|kx; · exact sub_eq_zero.mp dx
  rcases eq_or_ne k y with e|ky; · rw [e]; exact sub_eq_zero.mp (by simpa [dx] using zero : d y=0)
  exact same k kb kx ky

/-- **One wrong clock frequency cannot conceal the number or lengths of the excursions.**
The compulsory length is subtracted before reading the clock. The total optional
length is known, both profiles have strictly positive segment lengths, and the
reported histogram need not itself be normalized. Each fit may nominate its
own single unreliable bin. The recovered lengths are sorted; the data assign
no order or names to equally probable companion segments.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic moves. The frequency correction and length inversion are local. Proved
here. -/
theorem recover {n m : Nat} (w : Fin n → Nat) (W : Fin m → Nat) (T : Nat)
    (pw : ∀ i, 0 < w i) (pW : ∀ i, 0 < W i) (sw : Monotone w) (sW : Monotone W)
    (tw : ∑ i, w i = T) (tW : ∑ i, W i = T) (f : Nat → ℚ) (x y : Nat) (xb : x ≤ T) (yb : y ≤ T)
    (one : ∀ k ≤ T, k ≠ x → freq w k = f k) (two : ∀ k ≤ T, k ≠ y → freq W k = f k) :
    ∃ e : n = m, ∀ i, w i = W (Fin.cast e i) := by
  have fit:=correct T (freq w) (freq W) x y xb yb
    (fun k h a b => (one k h a).trans (two k h b).symm)
    (by rw [sum_sub_distrib,mass w T tw,mass W T tW,sub_self])
    (fun k h => by rw [flip w T tw k h,flip W T tW k h])
  have at0:=fit 0 (Nat.zero_le _); rw [first w pw,first W pW] at at0
  have nm : n=m := by
    have v : (n:ℚ)+1=(m:ℚ)+1 := by simpa using at0
    exact_mod_cast (add_right_cancel v)
  subst m; refine ⟨rfl,?_⟩; intro i; change w i=W i
  by_contra neq
  let bad:=(univ : Finset (Fin n)).filter (fun j => w j≠W j)
  have ne : bad.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,neq⟩⟩
  let j:=bad.min' ne; have jm:=bad.min'_mem ne
  have early k (kj : k<j) : w k=W k := by
    by_contra no; exact kj.not_ge (bad.min'_le k (mem_filter.mpr ⟨mem_univ _,no⟩))
  have diff:=(mem_filter.mp jm).2
  have lim (v : Fin n → Nat) (tot : ∑ i,v i=T) : v j≤T := by
    have h:=single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_univ j); omega
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact (triangular w W sW j early lt).ne (fit _ (lim w tw)).symm
  · exact (triangular W w sw j (fun k kj => (early k kj).symm) lt).ne (fit _ (lim W tW))

end TourDeck
