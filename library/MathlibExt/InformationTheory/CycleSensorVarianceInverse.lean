/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Which neighboring sensor contrasts can be explained by independent noise variances?**
For $n\ge2$ distinct sensors on a cycle with independent finite-variance errors, the
variance of each neighboring difference is the sum of its two sensor variances.
Take alternating prefix sums of the reported contrasts, with initial sign plus.
For an odd-length cycle the first variance is forced to be half the final alternating sum.
An even cycle requires that final sum to vanish, but then the first variance is free.
Subject to the preceding closure condition, a starting variance is feasible exactly when
it lies in the prefix band: at least every even prefix and at most every odd prefix.
It then determines every variance on the
cycle. This also gives a consistency test for reports that have not come from sensors.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear observation design).
Proved here: the circular inverse and the nonnegative feasibility interval.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cycle_sensor_variance_inverse (n : ℕ) (d : ℕ → ℝ) :
    let s := fun j : ℕ => (-1:ℝ)^j
    let P := fun j => ∑ i ∈ range j,s i*d i
    let X := fun (a : ℝ) j => s j*(a-P j)
    let ok := fun (x : ℕ → ℝ) => x n=x 0 ∧ (∀ i<n,x i+x (i+1)=d i) ∧ ∀ i≤n,0≤x i
    let band := fun a : ℝ => (∀ i≤n,Even i → P i≤a) ∧ (∀ i≤n,Odd i → a≤P i)
    (∀ a : ℝ,ok (X a) ↔ band a ∧ if Even n then P n=0 else a=P n/2) ∧
      (∀ x,ok x → ∀ i≤n,x i=X (x 0) i) ∧
      ((∃ x,ok x) ↔ if Even n then P n=0 ∧ ∃ a,band a else band (P n/2)) := by
  intro s P X ok band
  have sE {i : ℕ} (h : Even i) : s i=1 := by obtain ⟨k,rfl⟩ := h; simp [s,←two_mul,pow_mul]
  have sO {i : ℕ} (h : Odd i) : s i= -1 := by obtain ⟨k,rfl⟩ := h; simp [s,pow_succ,pow_mul]
  have init a : X a 0=a := by simp [X,s,P]
  have step a i : X a i+X a (i+1)=d i := by
    have pre : P (i+1)=P i+s i*d i := sum_range_succ _ _
    have sign : s (i+1)= -(s i) := by simp [s,pow_succ]
    dsimp only [X]; rw [pre,sign]; rcases Nat.even_or_odd i with h|h
    · rw [sE h]; ring
    · rw [sO h]; ring
  have nonneg a : (∀ i≤n,0≤X a i) ↔ band a := by
    constructor
    · intro h; constructor
      · intro i hi p; have z := h i hi; dsimp only [X] at z; rw [sE p] at z; linarith only [z]
      · intro i hi p; have z := h i hi; dsimp only [X] at z; rw [sO p] at z; linarith only [z]
    · intro h i hi; dsimp only [X]; rcases Nat.even_or_odd i with p|p
      · rw [sE p]; linarith only [h.1 i hi p]
      · rw [sO p]; linarith only [h.2 i hi p]
  have criterion a : ok (X a) ↔ band a ∧ if Even n then P n=0 else a=P n/2 := by
    dsimp only [ok]; rw [nonneg,init]; change (s n*(a-P n)=a ∧ _ ∧ _) ↔ _
    by_cases h : Even n
    · rw [sE h,ite_eq_left h]; exact ⟨fun ⟨z,_,b⟩ => ⟨b,by linarith only [z]⟩,
        fun ⟨b,z⟩ => ⟨by rw [z]; ring,fun i _ => step a i,b⟩⟩
    · rw [sO (Nat.not_even_iff_odd.mp h),ite_eq_right h]
      exact ⟨fun ⟨z,_,b⟩ => ⟨b,by linarith only [z]⟩,
        fun ⟨b,z⟩ => ⟨by linarith only [z],fun i _ => step a i,b⟩⟩
  have ident x (h : ok x) (i : ℕ) (hi : i≤n) : x i=X (x 0) i := by
    induction i with
    | zero => exact (init _).symm
    | succ i ih => linarith only [h.2.1 i (by omega),ih (by omega),step (x 0) i]
  refine ⟨criterion,ident,?_⟩; constructor
  · rintro ⟨x,h⟩; have hz : ok (X (x 0)) := by
      refine ⟨?_,fun i _ => step _ i,?_⟩
      · rw [init,←ident x h n le_rfl,h.1]
      · intro i hi; rw [←ident x h i hi]; exact h.2.2 i hi
    obtain ⟨bound,close⟩ := (criterion _).mp hz
    split_ifs at close ⊢ with e <;> first | exact ⟨close,_,bound⟩ | exact close ▸ bound
  · split_ifs with e
    · rintro ⟨z,a,b⟩; exact ⟨X a,(criterion _).mpr ⟨b,by simpa [e] using z⟩⟩
    · intro b; exact ⟨X (P n/2),(criterion _).mpr ⟨b,by simp [e]⟩⟩

end InformationTheory
