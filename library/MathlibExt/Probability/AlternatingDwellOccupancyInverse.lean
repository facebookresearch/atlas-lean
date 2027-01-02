/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Alternating holding-time laws from paired occupancy observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting times, pp. 35–37. Vadhan discusses walks and hitting times. The
alternating renewal readout and its finite-prefix inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AlternatingDwellOccupancyInverse
open Finset

/-- **Reconstructed mass at a positive duration.** The index $k$ stands for a stay
of $k+1$ ticks. The first curve is the chance to occupy one's own initial state at each time;
the second is the corresponding curve from a fresh start in the other state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting times, pp. 35–37. Vadhan considers finite walks and hitting
times. This inverse for the alternating holding-time experiment is defined here. -/
noncomputable def recover (u v : ℕ → ℝ) (k : ℕ) : ℝ :=
  1-u (k+1)-∑ i : Fin k,recover u v i.val*v (k-i.val)
termination_by k

/-- **The two occupancy prefixes determine exactly the two sojourn prefixes.** In a
process that alternates states after independent, state-specific, strictly positive integer
stays, the first-switch equations split at the end of the initial stay. Read the own-state
probabilities at times zero through $h$ from both fresh starting states. The two equations
hold exactly when the masses at durations one through $h$ equal the reconstructed vectors.
Thus these readings have finite probability-law completions precisely when both curves start
at one and each recovered prefix is nonnegative with total at most one. Any remaining mass
can be placed at duration $h+1$, and moving it farther into the tail cannot affect this test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting times, pp. 35–37. Vadhan models walks and their hitting times.
The alternating duration model and the two-curve inversion and feasibility tests are proved here.
-/
theorem prefixLaw (h : ℕ) (u v : ℕ → ℝ) :
    let recurs := fun (a b p : ℕ → ℝ) ↦ ∀ k < h,1-a (k+1)=∑ j ∈ range (k+1),p j*b (k-j)
    let fits := fun p q ↦ u 0=1 ∧ v 0=1 ∧ recurs u v p ∧ recurs v u q
    let law := fun p : ℕ → ℝ ↦ (∀ k,0 ≤ p k) ∧ (∑ k ∈ range (h+1),p k)=1 ∧ ∀ k,h < k → p k=0
    let partialOk := fun p : ℕ → ℝ ↦ (∀ k < h,0 ≤ p k) ∧ (∑ k ∈ range h,p k) ≤ 1
    (∀ p q,fits p q ↔ u 0=1 ∧ v 0=1 ∧ (∀ k < h,p k=recover u v k) ∧ ∀ k < h,q k=recover v u k) ∧
      ((∃ p q,law p ∧ law q ∧ fits p q) ↔ u 0=1 ∧ v 0=1 ∧
        partialOk (recover u v) ∧ partialOk (recover v u)) := by
  intro recurs fits law partialOk
  have one (a b p : ℕ → ℝ) (init : b 0=1) : recurs a b p ↔ ∀ k < h,p k=recover a b k := by
    have step k : recover a b k=1-a (k+1)-(∑ j ∈ range k,recover a b j*b (k-j)) := by
      rw [recover,Fin.sum_univ_eq_sum_range (fun i ↦ recover a b i*b (k-i))]
    constructor
    · intro ok k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk; have e := ok k hk; rw [sum_range_succ,Nat.sub_self,init,mul_one] at e
        have eq := sum_congr (s₁ := range k) rfl (fun j hj ↦
          congrArg (· * b (k-j)) (ih j (mem_range.mp hj) (by have t := mem_range.mp hj; omega)))
        rw [eq] at e; rw [step]; linarith only [e]
    · intro matchP k hk; rw [sum_range_succ,Nat.sub_self,init,mul_one,matchP k hk,step]
      have eq := sum_congr (s₁ := range k) rfl (fun j hj ↦
        congrArg (· * b (k-j)) (matchP j ((mem_range.mp hj).trans hk)))
      rw [eq]; ring
  have both p q : fits p q ↔ u 0=1 ∧ v 0=1 ∧ (∀ k < h,p k=recover u v k) ∧
      ∀ k < h,q k=recover v u k := by
    constructor <;> rintro ⟨a,b,c,d⟩
    · exact ⟨a,b,(one _ _ _ b).mp c,(one _ _ _ a).mp d⟩
    · exact ⟨a,b,(one _ _ _ b).mpr c,(one _ _ _ a).mpr d⟩
  have extend (p : ℕ → ℝ) : (∃ s,law s ∧ ∀ k < h,s k=p k) ↔ partialOk p := by
    constructor
    · rintro ⟨s,⟨nn,unit,_⟩,matchP⟩
      have eq := sum_congr (s₁ := range h) rfl (fun k hk ↦ matchP k (mem_range.mp hk))
      rw [sum_range_succ,eq] at unit
      exact ⟨fun k hk ↦ matchP k hk ▸ nn k,by linarith only [unit,nn h]⟩
    · rintro ⟨nn,sub⟩
      let s := fun k ↦ if k < h then p k else if k=h then 1-(∑ j ∈ range h,p j) else 0
      have matchP k (hk : k < h) : s k=p k := by simp [s,hk]
      refine ⟨s,⟨?_,?_,?_⟩,matchP⟩
      · intro k; dsimp [s]; split_ifs with lt <;> first | exact nn k lt | linarith only [sub]
      · rw [sum_range_succ,sum_congr rfl (fun k hk ↦ matchP k (mem_range.mp hk))]; simp [s]
      · intro k lt; simp [s,lt.not_gt,lt.ne.symm]
  refine ⟨both,?_⟩; constructor
  · rintro ⟨p,q,pl,ql,ok⟩; obtain ⟨a,b,c,d⟩ := (both _ _).mp ok
    exact ⟨a,b,(extend _).mp ⟨p,pl,c⟩,(extend _).mp ⟨q,ql,d⟩⟩
  · rintro ⟨a,b,c,d⟩; obtain ⟨p,pl,left⟩ := (extend _).mpr c
    obtain ⟨q,ql,right⟩ := (extend _).mpr d
    exact ⟨p,q,pl,ql,(both _ _).mpr ⟨a,b,left,right⟩⟩

end MathlibExt.Probability.AlternatingDwellOccupancyInverse
