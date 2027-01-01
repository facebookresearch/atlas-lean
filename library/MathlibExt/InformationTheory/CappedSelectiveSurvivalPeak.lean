/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Simultaneous peak-normalized objectives under selective survival

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and flat sources, p. 173. Vadhan bounds the largest point probability of a
source. This pre-survival capped allocation and its comparison after selective thinning are
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CappedSelectiveSurvivalPeak
open Finset

/-- **Largest unnormalized surviving label mass.**
On a nonempty finite label set, the input puts mass $q_i$ at label $i$ and retains that label
with probability $s_i$. When the total survival probability $\sum_i s_iq_i$ is positive,
conditioning on survival divides the value below by it; this divisor depends on the input law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and flat sources, p. 173. Vadhan bounds individual atom probabilities of a
source. The peak after label-dependent selective retention is defined here. -/
noncomputable def peak {I : Type*} [Fintype I] [Nonempty I] (s q : I → ℝ) :=
  univ.sup' univ_nonempty (fun i ↦ s i*q i)

/-- **One allocation simultaneously maximizes every coordinate in units of its own peak.**
There are finitely many labels. The input caps are nonnegative with total greater than one;
survival rates are positive and at most one. There is a positive level $k$ such that allocating
$\min(u_i,k/s_i)$ exhausts the unit budget. Its surviving masses divided by its peak dominate
those of any admissible allocation divided by that allocation’s peak. Every strictly positively
weighted sum of these coordinates has equality only for the displayed allocation. In particular
it uniquely minimizes the peak after conditioning on survival, not just before that
conditioning.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and flat sources, p. 173. Vadhan uses an atom cap to model min-entropy.
This joint extremum and equality statement concerns a capped input law before unequal survival
rates are applied. -/
theorem optimal {I : Type*} [Fintype I] [Nonempty I] (s u : I → ℝ)
    (rates : ∀ i, s i ∈ Set.Ioc (0 : ℝ) 1) (caps : ∀ i, 0 ≤ u i) (room : 1 < ∑ i, u i) :
    ∃ k>0,let x := fun i ↦ min (u i) (k/s i)
      (∑ i,x i)=1 ∧ peak s x=k ∧ ∀ q : I → ℝ,(∑ i,q i)=1 → (∀ i,q i∈Set.Icc (0:ℝ) (u i)) →
        let m := peak s q
        (∀ i,s i*q i/m≤s i*x i/k) ∧
          (∀ w : I → ℝ,(∀ i,0<w i) → ((∑ i,w i*(s i*q i/m))=∑ i,w i*(s i*x i/k) ↔ q=x)) ∧
          (k/(∑ i,s i*x i)≤m/(∑ i,s i*q i)) ∧
            ((k/(∑ i,s i*x i)=m/(∑ i,s i*q i)) ↔ q=x) := by
  classical
  let K := peak s u; let alloc := fun (z : ℝ) i ↦ min (u i) (z/s i)
  let mass := fun z ↦ ∑ i,alloc z i
  have high i : s i*u i≤K := le_sup' (f:=fun i ↦ s i*u i) (mem_univ i)
  have cut : 0≤K :=
    le_trans (mul_nonneg (rates (Classical.choice ‹Nonempty I›)).1.le (caps _)) (high _)
  have at0 : mass 0=0 := by simp [mass,alloc,caps]
  have full : mass K=∑ i,u i := sum_congr rfl (fun i _ ↦ min_eq_left
    ((le_div_iff₀ (rates i).1).mpr (by simpa [mul_comm] using high i)))
  have cc : Continuous mass := by dsimp [mass,alloc]; fun_prop
  obtain ⟨k,hk,norm⟩ := intermediate_value_Icc cut cc.continuousOn
    (show 1∈Set.Icc (mass 0) (mass K) by rw [at0,full]; exact ⟨zero_le_one,room.le⟩)
  have pk : 0<k := lt_of_le_of_ne hk.1 (fun z ↦ by rw [←z,at0] at norm; norm_num at norm)
  let x := alloc k
  have xnn i : 0≤x i := le_min (caps i) (div_pos pk (rates i).1).le
  have bound i : s i*x i≤k := by
    rw [mul_comm]; exact (le_div_iff₀ (rates i).1).mp (min_le_right ..)
  have active : ∃ j,x j < u j := by
    by_contra! no; have le := sum_le_sum (fun i (_ : i∈(univ : Finset I)) ↦ no i)
    change ∑ i,x i=1 at norm; linarith only [le,norm,room]
  obtain ⟨j,slack⟩ := active
  have sat (i : I) (h : x i < u i) : s i*x i=k := by
    have h' : k/s i<u i := by simpa [x,alloc,min_lt_iff] using h
    change s i*min _ _=k; rw [min_eq_right h'.le,mul_div_cancel₀ _ (rates i).1.ne']
  have peakx : peak s x=k := le_antisymm (sup'_le _ _ (fun i _ ↦ bound i))
    ((sat j slack) ▸ le_sup' (f:=fun i ↦ s i*x i) (mem_univ j))
  refine ⟨k,pk,norm,peakx,?_⟩; intro q total good m
  have attain i : s i*q i≤m := le_sup' (f:=fun i ↦ s i*q i) (mem_univ i)
  have km : k≤m := by
    by_contra! small
    have le i : q i≤x i := le_min (good i).2 ((le_div_iff₀ (rates i).1).mpr
      (by rw [mul_comm]; exact (attain i).trans small.le))
    have zeros : ∑ i,(x i-q i)=0 := by
      rw [sum_sub_distrib,show (∑ i,x i)=1 from norm,total,sub_self]
    have eq := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (le i))).mp zeros j (mem_univ j)
    have e := attain j; rw [←sub_eq_zero.mp eq,sat j slack] at e; linarith
  have pm := lt_of_lt_of_le pk km
  have dominates i : s i*q i/m≤s i*x i/k := by
    apply (div_le_div_iff₀ pm pk).mpr
    by_cases a : x i < u i
    · rw [sat i a]; nlinarith only [mul_le_mul_of_nonneg_right (attain i) pk.le]
    · have ex : x i=u i := le_antisymm (min_le_left ..) (le_of_not_gt a)
      rw [ex]; exact mul_le_mul (mul_le_mul_of_nonneg_left (good i).2 (rates i).1.le) km pk.le
        (mul_nonneg (rates i).1.le (caps i))
  have unique (w : I → ℝ) (pw : ∀ i,0<w i) :
      ((∑ i,w i*(s i*q i/m))=∑ i,w i*(s i*x i/k)) ↔ q=x := by
    constructor
    · intro h
      have z : ∑ i,(w i*(s i*x i/k)-w i*(s i*q i/m))=0 := by rw [sum_sub_distrib,h,sub_self]
      have e i := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (dominates i) (pw i).le))).mp z i (mem_univ i)
      have scale i : q i*k=x i*m := by
        have v := (div_eq_div_iff pk.ne' pm.ne').mp
          (mul_left_cancel₀ (pw i).ne' (sub_eq_zero.mp (e i)))
        apply mul_left_cancel₀ (rates i).1.ne'; linear_combination -v
      have z := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ scale i)
      rw [←sum_mul,←sum_mul,total,show (∑ i,x i)=1 from norm,one_mul,one_mul] at z
      exact funext (fun i ↦ mul_right_cancel₀ pk.ne' (z ▸ scale i))
    · intro h; change q=x at h; subst q; dsimp only [m]; rw [peakx]
  have psum (v : I → ℝ) (nn : ∀ i,0≤v i) (sv : (∑ i,v i)=1) : 0<∑ i,s i*v i := by
    obtain ⟨i,hi⟩ : ∃ i,0<v i := by
      by_contra! no
      have z : (∑ i,v i)≤0 := sum_nonpos (fun i _ ↦ no i)
      linarith only [sv,z]
    exact lt_of_lt_of_le (mul_pos (rates i).1 hi)
      (single_le_sum (fun j _ ↦ mul_nonneg (rates j).1.le (nn j)) (mem_univ i))
  have px := psum x xnn norm; have pq := psum q (fun i ↦ (good i).1) total
  have cmp := sum_le_sum (fun i (_ : i∈(univ : Finset I)) ↦ dominates i)
  rw [←sum_div,←sum_div] at cmp
  have eq := unique (fun _ ↦ 1) (by norm_num); simp only [one_mul,←sum_div] at eq
  refine ⟨dominates,unique,(div_le_div_iff₀ px pq).mpr
    (by linear_combination (div_le_div_iff₀ pm pk).mp cmp),?_⟩
  rw [←eq,div_eq_div_iff px.ne' pq.ne',div_eq_div_iff pm.ne' pk.ne']; ring_nf

end MathlibExt.InformationTheory.CappedSelectiveSurvivalPeak
