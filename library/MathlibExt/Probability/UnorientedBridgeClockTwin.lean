/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Unoriented passage clocks along a path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes random-walk transitions. The delayed
unordered bridge readout and one-site ambiguity criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnorientedBridgeClockTwin
open Finset

/-- **Two delayed crossing times with the direction labels erased.** A bridge with
conductance $c$ separates stationary prefix mass $p$ from mass $1-p$. Its reduced
passage model has means $p/c$ and $(1-p)/c$; both incur the same readout delay.
Record their sum and the absolute difference, which specify their unordered pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes graph transitions. The delayed
unoriented passage readout on a path is defined here. -/
noncomputable def clock (b c p : ℝ) := (2*b+1/c,|2*p-1|/c)

/-- **A conductance budget fixes the delay and leaves at most one prefix reflection.**
On a finite nonempty ordered set of bridges the two models have positive edge
conductances with equal sums. Both prefix-mass profiles increase strictly. Equal
unoriented clocks force the same delay and conductances: the profiles either agree
or at one index only are complementary. For a reference profile obeying supplied
closed bands, a different strictly increasing profile within the bands giving the
same clocks exists exactly when, for some $i$, $1-p_i$ differs from $p_i$, lies in
$[\mathrm{lo}_i,\mathrm{hi}_i]$, and lies strictly above all earlier values and strictly
below all later values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents a walk using transitions. The global
delay calibration and the exact admissibility of an isolated prefix reflection are derived here.
-/
theorem classify {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I]
    (c d p q lo hi : I → ℝ) (b B : ℝ) (pos : ∀ i, 0 < c i ∧ 0 < d i)
    (budget : ∑ i, c i = ∑ i, d i) (inc : StrictMono p) (alt : StrictMono q)
    (band : ∀ i, p i ∈ Set.Icc (lo i) (hi i)) :
    let matchAt := fun b c p B d q ↦ ∀ i : I,clock b (c i) (p i)=clock B (d i) (q i)
    (matchAt b c p B d q ↔ b=B ∧ c=d ∧
      (p=q ∨ ∃ i,q=Function.update p i (1-p i))) ∧
      ((∃ s : I → ℝ,StrictMono s ∧ (∀ i,s i∈Set.Icc (lo i) (hi i)) ∧ s≠p ∧ matchAt b c p b c s) ↔
        ∃ i,1-p i≠p i ∧ 1-p i∈Set.Icc (lo i) (hi i) ∧
          (∀ j, j < i → p j < 1-p i) ∧ ∀ j, i < j → 1-p i < p j) := by
  classical
  intro matchAt
  have kernel (p q : I → ℝ) (inc : StrictMono p) (alt : StrictMono q) :
      (∀ i,|2*p i-1|=|2*q i-1|) ↔ p=q ∨ ∃ i,q=Function.update p i (1-p i) := by
    constructor
    · intro h; by_cases eq : p=q
      · exact .inl eq
      · obtain ⟨i,ne⟩ : ∃ i,p i≠q i := by by_contra! k; exact eq (funext k)
        have point j : p j=q j ∨ p j+q j=1 := by
          rcases abs_eq_abs.mp (h j) with e|e <;> first | left; linarith | right; linarith
        have pivot := (point i).resolve_left ne
        right; refine ⟨i,funext fun j ↦ ?_⟩
        by_cases z : j=i
        · subst j; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne z]; rcases point j with e|e
          · exact e.symm
          · rcases lt_or_gt_of_ne z with l|l <;> linarith [inc l,alt l]
    · rintro (rfl|⟨i,rfl⟩) j
      · rfl
      · by_cases z : j=i
        · subst j; rw [Function.update_self,show 2*(1-p i)-1= -(2*p i-1) by ring,abs_neg]
        · rw [Function.update_of_ne z]
  constructor
  · constructor
    · intro h; have sums i := congrArg Prod.fst (h i)
      change ∀ i,2*b+1/c i=2*B+1/d i at sums
      have slope (h : b<B) : False := by
        have ord i : c i<d i := (one_div_lt_one_div (pos i).2 (pos i).1).mp (by linarith [sums i])
        have less := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
            (fun i _ ↦ ord i)
        linarith only [less,budget]
      have delay : b=B := by
        rcases lt_trichotomy b B with l|l|l
        · exact (slope l).elim
        · exact l
        · have ord i : d i<c i := (one_div_lt_one_div (pos i).1 (pos i).2).mp (by linarith [sums i])
          have less := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
            (fun i _ ↦ ord i)
          linarith only [less,budget]
      subst B; have same : c=d := funext fun i ↦ by
        have e := add_left_cancel (sums i); simpa only [one_div,inv_inj] using e
      subst d; refine ⟨rfl,rfl,(kernel p q inc alt).mp ?_⟩; intro i
      exact (div_left_inj₀ (pos i).1.ne').mp (congrArg Prod.snd (h i))
    · rintro ⟨rfl,rfl,h⟩ i; have e := (kernel p q inc alt).mpr h i
      dsimp only [clock]; rw [e]
  · constructor
    · rintro ⟨s,ord,rng,ne,h⟩
      have sig i := (div_left_inj₀ (pos i).1.ne').mp (congrArg Prod.snd (h i))
      obtain ⟨i,rfl⟩ := ((kernel p s inc ord).mp sig).resolve_left (Ne.symm ne)
      refine ⟨i,?_,by simpa using rng i,?_,?_⟩
      · intro e; apply ne; rw [e,Function.update_eq_self]
      · intro j l; simpa only [Function.update_of_ne l.ne,Function.update_self] using ord l
      · intro j l; simpa only [Function.update_of_ne l.ne',Function.update_self] using ord l
    · rintro ⟨i,ne,rng,left,right⟩; let s := Function.update p i (1-p i)
      have ord : StrictMono s := by
        intro j k l; by_cases u : j=i
        · subst j; simpa only [s,Function.update_self,Function.update_of_ne l.ne'] using right k l
        · by_cases v : k=i
          · subst k; simpa only [s,Function.update_self,Function.update_of_ne u] using left j l
          · simpa only [s,Function.update_of_ne u,Function.update_of_ne v] using inc l
      refine ⟨s,ord,?_,?_,?_⟩
      · intro j; by_cases z : j=i
        · subst j; simpa only [s,Function.update_self] using rng
        · simpa only [s,Function.update_of_ne z] using band j
      · intro h; exact ne (by simpa [s] using congrFun h i)
      · intro j; have e := (kernel p s inc ord).mpr (.inr ⟨i,rfl⟩) j; dsimp [clock]; rw [e]

end MathlibExt.Probability.UnorientedBridgeClockTwin
