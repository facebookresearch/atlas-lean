/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Only equal masses at the middle quantiles attain the best $k$-atom CDF approximation.**
Take a strictly increasing real distribution function whose image is the open unit interval.
For $k>0$ ordered distinct atoms with positive masses summing to one, the uniform CDF error
is at most $e\ge0$ exactly when the target CDF at each atom lies within $e$ of both the
pre-jump and post-jump cumulative masses. The least possible error is $1/(2k)$. It is
attained exactly when every mass equals $1/k$ and the atom with zero-based index $i$ is at
the quantile $(i+1/2)/k$. Both one-sided values at a jump count in the uniform bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, introduces the standard normal distribution
function. The finite atomic approximation and equality characterization are proved here. -/
theorem optimal_atomic_cdf_approximation (k : ℕ) (pk : 0 < k) (F : ℝ → ℝ) (inc : StrictMono F)
    (rangeF : Set.range F = Set.Ioo 0 1) :
    let valid := fun (x : ℕ → ℝ) (c : ℕ → ℝ) => (∀ i j,i<j → j<k → x i<x j) ∧
      c 0=0 ∧ c k=1 ∧ ∀ i<k,c i<c (i+1)
    let fits := fun (x c : ℕ → ℝ) (e : ℝ) => ∀ j≤k,∀ z : ℝ,(0<j → x (j-1)≤z) →
      (j<k → z≤x j) → |F z-c j|≤e
    let opt := 1/(2*(k:ℝ))
    (∀ x c,valid x c → ∀ e : ℝ,0≤e → (fits x c e ↔ ∀ i<k,
      |F (x i)-c i|≤e ∧ |F (x i)-c (i+1)|≤e)) ∧
      (∃ x c,valid x c ∧ fits x c opt) ∧ ∀ x c,valid x c →
        (∀ e,fits x c e → opt≤e) ∧ (fits x c opt ↔
          ∀ i<k,c (i+1)-c i=1/(k:ℝ) ∧ F (x i)=((i:ℝ)+1/2)/k) := by
  classical
  intro valid fits opt
  have K : 0<(k:ℝ) := by exact_mod_cast pk
  have half : 0≤opt := by dsimp only [opt]; positivity
  have unit : 2*opt=1/(k:ℝ) := by dsimp only [opt]; ring
  have image z : F z∈Set.Ioo 0 1 := by rw [←rangeF]; exact Set.mem_range_self z
  have crit x c (h : valid x c) e (nn : 0≤e) : fits x c e ↔
      ∀ i<k,|F (x i)-c i|≤e ∧ |F (x i)-c (i+1)|≤e := by
    obtain ⟨order,c0,cK,_⟩ := h; constructor
    · intro fit i hi; constructor
      · exact fit i hi.le (x i) (fun p => (order _ _ (by omega) hi).le) (fun _ => le_rfl)
      · exact fit (i+1) (by omega) (x i) (fun _ => by simp) (fun j => (order _ _ (by omega) j).le)
    · intro good j hj z lo hi; apply abs_le.mpr; constructor
      · by_cases eq : j=0
        · subst j; rw [c0]; linarith only [(image z).1,nn]
        · have t := (abs_le.mp (good (j-1) (by omega)).2).1
          rw [show j-1+1=j by omega] at t; linarith only [inc.monotone (lo (by omega)),t]
      · rcases lt_or_eq_of_le hj with lt|eq
        · have t := (abs_le.mp (good j lt).1).2; linarith only [inc.monotone (hi lt),t]
        · subst j; rw [cK]; linarith only [(image z).2,nn]
  have partialSum (c : ℕ → ℝ) n : (∑ j∈Finset.range n,(c (j+1)-c j))=c n-c 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have bound x c (h : valid x c) e (fit : fits x c e) : opt≤e := by
    have nn : 0≤e := (abs_nonneg _).trans (fit 0 (by omega) (x 0) (by omega) (fun _ => le_rfl))
    have good := (crit x c h e nn).mp fit
    have t := sum_le_sum (s := Finset.range k) (g := fun _ => 2*e) (f := fun i => c (i+1)-c i)
      (fun i hi => by
      obtain ⟨l,r⟩ := good i (mem_range.mp hi); linarith only [(abs_le.mp l).2,(abs_le.mp r).1])
    rw [partialSum,h.2.1,h.2.2.1] at t; simp only [sum_const,card_range,nsmul_eq_mul] at t
    exact (div_le_iff₀ (mul_pos (by norm_num) K)).mpr (by linarith only [t])
  have eqfit x c (h : valid x c) : fits x c opt ↔
      ∀ i<k,c (i+1)-c i=1/(k:ℝ) ∧ F (x i)=((i:ℝ)+1/2)/k := by
    have pc (steps : ∀ j<k,c (j+1)-c j=1/(k:ℝ)) i (hi : i≤k) : c i=(i:ℝ)/k := by
      have s := partialSum c i
      rw [sum_congr rfl (fun j hj => steps j (lt_of_lt_of_le (mem_range.mp hj) hi)),
        h.2.1] at s
      simpa [div_eq_mul_inv] using s.symm
    rw [crit x c h opt half]; constructor
    · intro good; have nn i (hi : i<k) : 0≤2*opt-(c (i+1)-c i) := by
        obtain ⟨l,r⟩ := good i hi; linarith only [(abs_le.mp l).2,(abs_le.mp r).1]
      have zero : (∑ i∈Finset.range k,(2*opt-(c (i+1)-c i)))=0 := by
        rw [sum_sub_distrib,partialSum,h.2.1,h.2.2.1,unit]; simp [K.ne']
      have steps i (hi : i<k) : c (i+1)-c i=1/(k:ℝ) := by
        have ez := sum_eq_zero_iff_of_nonneg (fun i hi => nn i (mem_range.mp hi))
        have e := ez.mp zero i (mem_range.mpr hi)
        linarith only [e,unit]
      intro i hi; obtain ⟨l,r⟩ := good i hi; refine ⟨steps i hi,?_⟩
      have a := pc steps i hi.le; have b := steps i hi
      have id : ((i:ℝ)+1/2)/k=(i:ℝ)/k+opt := by dsimp only [opt]; ring
      linarith only [(abs_le.mp l).2,(abs_le.mp r).1,a,b,unit,id]
    · intro sharp i hi; have steps := fun j (h : j<k) => (sharp j h).1
      rw [(sharp i hi).2,pc steps i hi.le,pc steps (i+1) (by omega),Nat.cast_add,Nat.cast_one]
      constructor <;> apply abs_le.mpr <;> dsimp only [opt] <;> constructor
        <;> field_simp <;> linarith
  refine ⟨crit,?_,fun x c h => ⟨bound x c h,eqfit x c h⟩⟩
  let c := fun i : ℕ => (i:ℝ)/k
  have ex i (hi : i<k) : ∃ z,F z=((i:ℝ)+1/2)/k := by
    change _∈Set.range F; rw [rangeF]; refine ⟨by positivity,(div_lt_one K).mpr ?_⟩
    have t : (i:ℝ)+1≤k := by exact_mod_cast hi
    linarith
  let x := fun i => if hi : i<k then (ex i hi).choose else 0
  have atX i (hi : i<k) : F (x i)=((i:ℝ)+1/2)/k := by
    simp only [x,dite_eq_left hi]; exact (ex i hi).choose_spec
  have validX : valid x c := by
    refine ⟨fun i j le hj => inc.lt_iff_lt.mp ?_,by simp [c],by simp [c,K.ne'],?_⟩
    · rw [atX _ (le.trans hj),atX _ hj]
      exact div_lt_div_of_pos_right (by have e : (i:ℝ)<j := by exact_mod_cast le
                                        linarith only [e]) K
    · intro i _; exact div_lt_div_of_pos_right (by exact_mod_cast (Nat.lt_succ_self i)) K
  refine ⟨x,c,validX,(eqfit x c validX).mpr fun i hi => ⟨?_,atX i hi⟩⟩
  dsimp only [c]; push_cast; ring

end MathlibExt.Probability
