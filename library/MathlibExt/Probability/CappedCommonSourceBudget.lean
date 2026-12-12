/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A common mixture component with coordinate probability caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, min-entropy and bounded atom masses, pp. 171–174. Vadhan uses bounds on atom masses to
describe weak sources. The optimal shared mixture fraction with heterogeneous caps is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CappedCommonSourceBudget
open Finset

/-- **A capped common component of the prescribed fraction.** The common
probabilities sum to one and fit the per-label caps. Their scaled masses must lie below
the common envelope, the least available mass at each label across the observed laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, min-entropy and bounded atom masses, pp. 171–174. Vadhan describes sources via bounds on
atom probabilities. The shared component with heterogeneous caps is defined here. -/
def fits {I : Type*} [Fintype I] (m c : I → ℝ) (t : ℝ) :=
  ∃ r : I → ℝ,(∑ i,r i)=1 ∧ ∀ i,0 ≤ r i ∧ r i ≤ c i ∧ t*r i ≤ m i

/-- **The positive-denominator subset tests together give the sharp shared mixture budget.**
Assume the alphabet is finite, both envelopes are nonnegative and the caps cover one unit
of probability. A proposed fraction in $(0,1]$ is attainable exactly when it is at most
each of the cuts with positive denominator. The minimum of these finitely many ratios, capped at
one, is attained whenever positive. A zero value excludes every positive fraction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, min-entropy and bounded atom masses, pp. 171–174. Vadhan bounds atom probabilities for
weak sources. The weighted cut formula and simultaneous sufficiency for a common capped component
are proved here. -/
theorem budget {I : Type*} [Fintype I] [DecidableEq I] (m c : I → ℝ)
    (mn : ∀ i, 0 ≤ m i) (cn : ∀ i, 0 ≤ c i) (room : 1 ≤ ∑ i, c i) :
    let den := fun S : Finset I ↦ 1-∑ i ∈ univ\S,c i
    let cuts := univ.filter (fun S : Finset I ↦ 0 < den S)
    fits m c 0 ∧ ∃ best : ℝ,0 ≤ best ∧ best ≤ 1 ∧ (best=1 ∨ ∃ S∈cuts,best=(∑ i ∈ S,m i)/den S) ∧
      ∀ t,0 < t → t ≤ 1 → (fits m c t ↔ t ≤ best) := by
  classical
  intro den cuts
  constructor
  · let C := ∑ i,c i; have pC : 0 < C := lt_of_lt_of_le zero_lt_one room
    refine ⟨fun i ↦ c i/C,by rw [← sum_div,div_self pC.ne'],?_⟩
    intro i; refine ⟨div_nonneg (cn i) pC.le,(div_le_iff₀ pC).mpr ?_,by simpa using mn i⟩
    simpa using mul_le_mul_of_nonneg_left room (cn i)
  have full : (univ : Finset I)∈cuts := by simp [cuts,den]
  have ne : cuts.Nonempty := ⟨_,full⟩
  let ratio := fun S : Finset I ↦ (∑ i ∈ S,m i)/den S
  let B := cuts.inf' ne ratio
  obtain ⟨S,hS,att⟩ := exists_mem_eq_inf' ne ratio
  have posD {s : Finset I} (hs : s∈cuts) : 0 < den s := (mem_filter.mp hs).2
  have good : 0 ≤ B := by change 0 ≤ cuts.inf' ne ratio; rw [att]
                          exact div_nonneg (sum_nonneg (fun i _ ↦ mn i)) (posD hS).le
  refine ⟨min 1 B,le_min (by norm_num) good,min_le_left ..,?_,?_⟩
  · rcases le_total 1 B with e|e
    · left; exact min_eq_left e
    · right; exact ⟨S,hS,(min_eq_right e).trans att⟩
  · intro t pt top; rw [le_min_iff]; constructor
    · rintro ⟨r,one,h⟩; refine ⟨top,?_⟩; change t ≤ cuts.inf' ne ratio
      apply le_inf'; intro s hs; apply (le_div_iff₀ (posD hs)).mpr
      have inS := sum_le_sum (s := s) (fun i _ ↦ (h i).2.2)
      have out := sum_le_sum (s := univ\s) (fun i _ ↦ (h i).2.1)
      have fill := sum_sdiff (f := r) (subset_univ s); rw [one] at fill
      rw [← mul_sum] at inS; dsimp [den]
      have f := congrArg (fun a : ℝ ↦ t*a) fill
      nlinarith only [inS,f,mul_le_mul_of_nonneg_left out pt.le]
    · rintro ⟨_,le⟩; let z := fun i ↦ min (m i) (t*c i)
      let s := univ.filter (fun i ↦ m i ≤ t*c i)
      have sumZ : (∑ i,z i)=(∑ i ∈ s,m i)+t*(∑ i ∈ univ\s,c i) := by
        rw [← sum_sdiff (f := z) (subset_univ s),add_comm,mul_sum]
        congr 1 <;> apply sum_congr rfl <;> intro i hi
        · exact min_eq_left (mem_filter.mp hi).2
        · have e := (mem_sdiff.mp hi).2; simp [s] at e; exact min_eq_right e.le
      have enough : t ≤ ∑ i,z i := by
        rw [sumZ]; by_cases pp : 0 < den s
        · have hs : s∈cuts := mem_filter.mpr ⟨mem_univ _,pp⟩
          have cut := (le_div_iff₀ pp).mp (le.trans (inf'_le ratio hs))
          dsimp [den] at cut; linarith only [cut]
        · have mm := sum_nonneg (s := s) (fun i _ ↦ mn i); dsimp [den] at pp
          have out : 1 ≤ ∑ i ∈ univ\s,c i := by linarith
          nlinarith only [mm,mul_le_mul_of_nonneg_left out pt.le]
      let Z := ∑ i,z i; have Zp : 0 < Z := pt.trans_le enough
      refine ⟨fun i ↦ z i/Z,by rw [← sum_div,div_self Zp.ne'],?_⟩; intro i
      have nz : 0 ≤ z i := le_min (mn i) (mul_nonneg pt.le (cn i))
      have up := min_le_right (m i) (t*c i); have lo := min_le_left (m i) (t*c i)
      refine ⟨div_nonneg nz Zp.le,(div_le_iff₀ Zp).mpr ?_,?_⟩
      · change z i ≤ c i*Z; nlinarith only [up,mul_le_mul_of_nonneg_right enough (cn i)]
      · rw [← mul_div_assoc]; apply (div_le_iff₀ Zp).mpr
        exact (mul_le_mul_of_nonneg_right enough nz).trans
          (mul_le_mul_of_nonneg_left lo Zp.le) |>.trans_eq (mul_comm ..)

end MathlibExt.Probability.CappedCommonSourceBudget
