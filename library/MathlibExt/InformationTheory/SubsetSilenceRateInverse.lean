/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

private noncomputable def peel {I : Type*} [DecidableEq I] (v : Finset I → ℝ) :
    ℕ → Finset I → ℝ
  | 0, _ => 0
  | n+1, s => v s-∑ t ∈ s.ssubsets,peel v n t

private theorem stable {I : Type*} [DecidableEq I] (v : Finset I → ℝ) (s : Finset I) :
    ∀ n,s.card<n → peel v n s=peel v (s.card+1) s := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  · rintro (_|n) h
    · omega
    · dsimp only [peel]; congr 1; apply sum_congr rfl; intro t mem
      have sub := mem_ssubsets.mp mem; have lt := card_lt_card sub
      exact (ih t sub n (by omega)).trans (ih t sub s.card lt).symm

/-- **Recovering common Poisson shock rates from silence probabilities.**
Each nonempty subset of a finite sensor array has its own independent Poisson shock stream; a shock
fires exactly those sensors. Over the same unit time interval, record for each set $A$ the
probability that no sensor outside $A$ fires. These numbers identify every shock rate. Subtracting
the rates already recovered for proper subsets from the log silence ratio gives the rate of $A$. A
strictly positive table normalized at the full array is attainable exactly when all recovered rates
are nonnegative. An empty-mask stream is fixed at rate zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (zero-count probability in the Poisson model).
Proved here: subset-rate recovery and the range of the silence table.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem subset_silence_rate_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (P : Finset I → ℝ) (pos : ∀ s, 0 < P s) (norm : P univ = 1) :
    let v := fun s => log (P s)-log (P ∅)
    let F : ℕ → Finset I → ℝ := Nat.rec (fun _ => 0)
      (fun _ prev s => v s-∑ t ∈ s.ssubsets,prev t)
    let r := fun s : Finset I => F (s.card+1) s
    let A := fun (z : Finset I → ℝ) (s : Finset I) => ∑ t ∈ s.powerset,z t
    let silent := fun z s => exp (A z s-A z univ)
    (∀ (z : Finset I → ℝ) s, silent z s=∏ t ∈ (univ.powerset \ s.powerset),exp (-z t)) ∧
    r ∅=0 ∧ (∀ z : Finset I → ℝ,z ∅=0 → ((∀ s,silent z s=P s) ↔ z=r)) ∧
      ((∃ z : Finset I → ℝ,(∀ s,0≤z s) ∧ z ∅=0 ∧ ∀ s,silent z s=P s) ↔ ∀ s,0≤r s) := by
  intro v F r A silent
  constructor
  · intro z s; dsimp only [silent,A]; rw [←exp_sum,sum_neg_distrib]
    congr 1
    have incl : s.powerset ⊆ (univ : Finset I).powerset := powerset_mono.mpr (subset_univ _)
    have sum := sum_sdiff (f:=z) incl; linarith only [sum]
  have eq (n : ℕ) (s : Finset I) : F n s=peel v n s := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => change v s-(∑ t ∈ s.ssubsets,F n t)=v s-_; simp_rw [ih]
  have split (z : Finset I → ℝ) s : A z s=z s+∑ t ∈ s.ssubsets,z t := by
    dsimp only [A,ssubsets]; exact (add_sum_erase _ _ (mem_powerset.mpr Subset.rfl)).symm
  have recu s : r s=v s-∑ t ∈ s.ssubsets,r t := by
    change F (s.card+1) s=_; rw [eq (s.card+1) s]; change v s-(∑ t ∈ s.ssubsets,peel v s.card t)=_
    congr 1; apply sum_congr rfl; intro t ht; change _=F (t.card+1) t
    rw [eq (t.card+1) t]; exact stable v t s.card (card_lt_card (mem_ssubsets.mp ht))
  have empty : r ∅=0 := by rw [recu]; simp [v,ssubsets]
  have law s : A r s=v s := by rw [split,recu s]; ring
  have fits s : silent r s=P s := by
    dsimp only [silent]; rw [law,law]; dsimp only [v]; rw [norm,log_one]
    convert exp_log (pos s) using 2; ring
  have inv (z : Finset I → ℝ) (emptyZ : z ∅=0) : (∀ s,silent z s=P s) ↔ z=r := by
    constructor
    · intro h; have cum s : A z s=v s := by
        dsimp only [v]; rw [←h s,←h ∅]; dsimp only [silent]
        rw [log_exp,log_exp,split z ∅]; simp [ssubsets,emptyZ]
      funext s; induction s using Finset.strongInductionOn
      rename_i s ih
      · have sumEq := sum_congr (rfl : s.ssubsets=s.ssubsets) fun t ht => ih t (mem_ssubsets.mp ht)
        have e := cum s; rw [split,sumEq] at e; rw [recu]; linarith only [e]
    · rintro rfl; exact fits
  refine ⟨empty,inv,⟨?_,fun h => ⟨r,h,empty,fits⟩⟩⟩
  rintro ⟨z,h,ez,fit⟩; rwa [←(inv z ez).mp fit]

end InformationTheory
