/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

namespace InformationTheory
open Finset

private theorem unique_threshold_traces {n : ℕ} (T : Fin (n + 1) → Finset (Fin (n + 1)))
    (sizes : ∀ r, (T r).card = r.val)
    (sharp : ∀ i j : Fin (n + 1), i≤j → (T i \ T j).card+(T j \ T i).card=j.val-i.val) :
    ∀ j : Fin (n + 1), (univ.filter (fun s => ∀ r, s∈T r ↔ j<r)).card=1 := by
  classical
  have chain {i j : Fin (n + 1)} (ij : i≤j) : T i ⊆ T j := by
    have e := sharp i j ij
    have a := card_sdiff_add_card_inter (T i) (T j)
    have b := card_sdiff_add_card_inter (T j) (T i)
    rw [inter_comm (T j)] at b; rw [sizes] at a b
    have ord : i.val≤j.val := ij
    have zero : (T i \ T j).card=0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
  intro j; by_cases last : j.val=n
  · have eq : univ.filter (fun s => ∀ r, s∈T r ↔ j<r)=univ \ T j := by
      ext s; simp only [mem_filter,mem_univ,true_and,mem_sdiff]
      constructor
      · intro h; exact fun yes => (lt_irrefl _) ((h j).mp yes)
      · intro no r; have le : r≤j := by have := r.isLt; change r.val≤j.val; omega
        exact ⟨fun yes => (no (chain le yes)).elim,fun gt => (not_lt_of_ge le gt).elim⟩
    rw [eq,card_sdiff_of_subset (subset_univ _),sizes,card_univ,Fintype.card_fin,last]; omega
  · have nextBound : j.val+1<n+1 := by have := j.isLt; omega
    let k : Fin (n + 1) := ⟨j.val+1,nextBound⟩
    have step : ∀ r : Fin (n + 1), j<r ↔ k≤r := fun r => Iff.rfl
    have eq : univ.filter (fun s => ∀ r, s∈T r ↔ j<r)=T k \ T j := by
      ext s; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; constructor
      · intro h; exact ⟨(h k).mpr ((step k).mpr le_rfl),fun yes => (lt_irrefl _) ((h j).mp yes)⟩
      · rintro ⟨yes,no⟩ r; exact ⟨fun incl => lt_of_not_ge fun le => no (chain le incl),
          fun gt => chain ((step r).mp gt) yes⟩
    rw [eq,card_sdiff_of_subset (chain (show j≤k from Nat.le_succ _)),sizes,sizes]
    exact Nat.add_sub_cancel_left j.val 1

/-- **One shared random phase minimizes every interval's count variance.**
Encode each cumulative quota as an integer block count plus a remainder on the same grid of
$M=n+1$ points, and draw one phase uniformly from these grid points. Round a boundary up if its
remainder exceeds the phase. For any two boundaries their rounded difference is unbiased and
takes only adjacent integers. If its mean is $k+f$, where $k$ is the floor of the mean, its
variance is $f(1-f)$, minimal among all unbiased integer readouts on the phase space. Equality
requires using only those same two integers. The phase is common to all boundaries, not a new
draw per interval. Conversely, take every grid remainder $r$ and consider the schedules
that round up exactly $r$ of the $M$ seeds at each remainder $r$. Among these, attaining the
minimum disagreement count on all pairs forces the entire joint threshold pattern: each possible
phase trace occurs exactly once.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.13, p. 268 (ordered masses and cumulative intervals).
Proved here: the shared-grid rounding law and simultaneous interval variance certificate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem systematic_interval_quota (n : ℕ) (L R : ℤ) (a b : Fin (n + 1)) :
    let M := (n+1:ℕ)
    let C := fun (q : ℤ) (r s : Fin (n + 1)) => q+if s<r then 1 else 0
    let X := fun s => C R b s-C L a s
    let k := R-L-(if b<a then (1:ℤ) else 0)
    let u := (R:ℝ)-L+((b.val:ℝ)-a.val)/M
    let f := u-k
    let avg := fun (v : Fin (n + 1) → ℝ) => (∑ s,v s)/M
    let risk := fun (Y : Fin (n + 1) → ℤ) => avg (fun s => ((Y s:ℝ)-u)^2)
    (∀ T : Fin (n + 1) → Finset (Fin (n + 1)), (∀ r,(T r).card=r.val) →
      (∀ i j : Fin (n + 1), i≤j → (T i \ T j).card+(T j \ T i).card=j.val-i.val) →
      ∀ j : Fin (n + 1), (univ.filter (fun s => ∀ r, s∈T r ↔ j<r)).card=1) ∧
    avg (fun s => (X s:ℝ))=u ∧ risk X=f*(1-f) ∧
      ∀ Y : Fin (n + 1) → ℤ,avg (fun s => (Y s:ℝ))=u → risk X≤risk Y ∧
        (risk X=risk Y ↔ ∀ s,Y s=k ∨ Y s=k+1) := by
  intro M C X k u f avg risk
  refine ⟨fun T size sharp => unique_threshold_traces T size sharp,?_⟩
  have mp : 0<(M:ℝ) := by dsimp [M]; positivity
  have count r : (∑ s : Fin (n + 1), if s<r then (1:ℝ) else 0)=(r.val:ℝ) := by
    rw [←sum_filter]; have set : univ.filter (fun s : Fin (n + 1) => s<r)=Iio r := by ext; simp
    rw [set]; simp [Fin.card_Iio]
  have csum q r : (∑ s,(C q r s:ℝ))=M*(q:ℝ)+r.val := by
    dsimp only [C]; push_cast; simp_rw [sum_add_distrib]; simp [count,M]
  have av : avg (fun s => (X s:ℝ))=u := by
    dsimp only [X,avg,u]; push_cast; rw [sum_sub_distrib,csum,csum]; field_simp [mp.ne']; ring
  have binary s : X s=k ∨ X s=k+1 := by
    dsimp only [X,k,C]; split_ifs <;> first | left; omega | right; omega
  let pen := fun (y : ℤ) => ((y:ℝ)-k)*((y:ℝ)-k-1)
  have non y : 0≤pen y := by
    rcases le_or_gt y k with lo|hi
    · have h : (y:ℝ)≤k := by exact_mod_cast lo
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h : (k:ℝ)+1≤y := by exact_mod_cast hi
      exact mul_nonneg (by linarith) (by linarith)
  have zeros y : pen y=0 ↔ y=k ∨ y=k+1 := by
    dsimp only [pen]; rw [mul_eq_zero]; constructor
    · rintro (z|z)
      · left; exact_mod_cast sub_eq_zero.mp z
      · right; exact_mod_cast (show (y:ℝ)=(k:ℝ)+1 by linarith only [z])
    · rintro (h|h) <;> simp [h]
  have gap Y (h : avg (fun s => (Y s:ℝ))=u) : risk Y-f*(1-f)=avg (fun s => pen (Y s)) := by
    have mean := (div_eq_iff mp.ne').mp h
    have pt s : ((Y s:ℝ)-u)^2=pen (Y s)+(2*k+1-2*u)*(Y s:ℝ)+(u^2-(k:ℝ)^2-k) := by
      dsimp only [pen]; ring
    dsimp only [risk,avg,f]; simp_rw [pt,sum_add_distrib,←mul_sum,mean,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin]
    change ((∑ s,pen (Y s))+(2*k+1-2*u)*(u*M)+M*(u^2-(k:ℝ)^2-k))/M-
      (u-k)*(1-(u-k))=(∑ s,pen (Y s))/M
    field_simp [mp.ne']; ring
  have optimal : risk X=f*(1-f) := by
    have eq s := (zeros _).mpr (binary s)
    apply sub_eq_zero.mp
    simpa [eq,avg] using gap X av
  refine ⟨av,optimal,?_⟩; intro Y h; have e := gap Y h; rw [←optimal] at e
  have nn := div_nonneg (sum_nonneg (s:=univ) fun s _ => non (Y s)) mp.le
  change 0≤avg (fun s => pen (Y s)) at nn
  refine ⟨by linarith only [e,nn],?_⟩
  rw [eq_comm,←sub_eq_zero,e]; dsimp only [avg]; rw [div_eq_zero_iff,or_iff_left mp.ne',
    sum_eq_zero_iff_of_nonneg (fun s _ => non (Y s))]; simp [zeros]

end InformationTheory
