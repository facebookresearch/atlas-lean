/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- Shared-phase stratification gives the two adjacent integer counts, with upper-count
probability equal to the fractional part. This is their mean squared error in count units. -/
noncomputable def phaseCountLoss (x z : ℝ) : ℝ :=
  let k : ℝ := ⌊x⌋; let a := x-k
  (1-a)*(k-z)^2+a*(k+1-z)^2

private theorem phaseCell (z x : ℝ) :
    let n : ℤ := ⌊z+1/2⌋
    ((n:ℝ)-z)^2≤phaseCountLoss x z ∧ (phaseCountLoss x z=((n:ℝ)-z)^2 ↔
      if z=(n:ℝ)-1/2 then x∈Icc ((n:ℝ)-1) n else x=n) := by
  intro n; let k := ⌊x⌋; let a : ℝ := x-k
  have fl : (n:ℝ)≤z+1/2 := Int.floor_le _
  have fu : z+1/2<(n:ℝ)+1 := Int.lt_floor_add_one _
  have lk : (k:ℝ)≤x := Int.floor_le _
  have uk : x<(k:ℝ)+1 := Int.lt_floor_add_one _
  have pa : 0≤a := sub_nonneg.mpr lk
  have qa : 0<1-a := by dsimp only [a]; linarith only [uk]
  let E := fun j : ℤ => ((j:ℝ)-z)^2
  have cmp j : E n≤E j ∧ (E j=E n ↔ j=n ∨ (z=(n:ℝ)-1/2 ∧ j=n-1)) := by
    dsimp only [E]; rcases lt_trichotomy j n with lt|eq|gt
    · have l : (j:ℝ)+1≤n := by exact_mod_cast (show j+1≤n by omega)
      have neq : (j:ℝ)-(n:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne)
      have gap : 0≤((n:ℝ)-j)*(2*z-(n:ℝ)-j) := mul_nonneg (by linarith) (by linarith only [l,fl])
      refine ⟨by nlinarith only [gap],⟨fun same => ?_,?_⟩⟩
      · have h0 : ((j:ℝ)-n)*(j+n-2*z)=0 := by linear_combination same
        have v := (mul_eq_zero.mp h0).resolve_left neq
        have h : (j:ℝ)=(n:ℝ)-1 := by linarith only [v,fl,l]
        exact .inr ⟨by linarith only [v,h],by exact_mod_cast h⟩
      · rintro (rfl|⟨h,rfl⟩); · rfl
        rw [h]; push_cast; ring
    · subst j; simp
    · have g : (n:ℝ)+1≤j := by exact_mod_cast (show n+1≤j by omega)
      have gap := mul_pos (show 0<(j:ℝ)-n by linarith) (show 0<(j:ℝ)+n-2*z by linarith)
      have strict : ((n:ℝ)-z)^2<((j:ℝ)-z)^2 := by linarith only [gap]
      refine ⟨strict.le,⟨fun e => False.elim (strict.ne e.symm),?_⟩⟩
      rintro (h|⟨_,h⟩) <;> omega
  have loss : phaseCountLoss x z-E n=(1-a)*(E k-E n)+a*(E (k+1)-E n) := by
    dsimp only [phaseCountLoss,E,k,a]; push_cast; ring
  have g1 := sub_nonneg.mpr (cmp k).1; have g2 := sub_nonneg.mpr (cmp (k+1)).1
  have tie : phaseCountLoss x z=E n ↔ E k=E n ∧ (a=0 ∨ E (k+1)=E n) := by
    have zero (c d : ℝ) (pc : 0≤c) (pd : 0≤d) : c+d=0 ↔ c=0 ∧ d=0 := by
      constructor
      · intro e; constructor <;> linarith
      · rintro ⟨rfl,rfl⟩; norm_num
    rw [←sub_eq_zero,loss,zero _ _ (mul_nonneg qa.le g1) (mul_nonneg pa g2),
      mul_eq_zero,or_iff_right qa.ne',sub_eq_zero,mul_eq_zero,sub_eq_zero]
    simp only [sub_eq_zero]
  refine ⟨sub_nonneg.mp (loss ▸ add_nonneg (mul_nonneg qa.le g1) (mul_nonneg pa g2)),?_⟩
  change phaseCountLoss x z=E n ↔ _; rw [tie,(cmp k).2,(cmp (k+1)).2]
  have xa : x=(k:ℝ)+a := by dsimp only [a]; ring
  by_cases h : z=(n:ℝ)-1/2
  · simp only [h,ite_true,true_and]; constructor
    · rintro ⟨v,b⟩; rcases v with kn|kn
      · have az : a=0 := b.resolve_right (by omega); rw [xa,kn,az]; constructor <;> linarith
      · rw [xa,kn]; push_cast; constructor <;> linarith
    · rintro ⟨lo,hi⟩; have kr : k≤n := by exact_mod_cast lk.trans hi
      have kl : n-1≤k := by
        by_contra! bad
        have b : (k:ℝ)+1≤(n:ℝ)-1 := by exact_mod_cast (show k+1≤n-1 by omega)
        linarith only [b,lo,uk]
      refine ⟨by omega,?_⟩; by_cases kn : k=n
      · left; rw [kn] at xa; linarith only [pa,xa,hi]
      · right; left; omega
  · simp only [h,ite_false,false_and,or_false]; constructor
    · rintro ⟨kn,rest⟩; have az : a=0 := rest.resolve_right (by omega); rw [xa,kn,az,add_zero]
    · intro e; have kn : k=n := by dsimp only [k]; rw [e,Int.floor_intCast]
      exact ⟨kn,.inl (by dsimp only [a]; rw [kn,e,sub_self])⟩

/-- **All optimal CDF reports for an ensemble with stratified quantile levels.**
Place one member at each of $m$ equally spaced quantile levels with a common uniform
phase independent of the verifying observation. Minimize the expected score. At a reported
CDF ordinate $u$, the count is either $\lfloor mu\rfloor$ or the next integer. The cumulative
binary score averages squared errors at ordered thresholds with positive weights. In count
units its forecast-dependent part in expectation is `phaseCountLoss`.
Rounding each true ordinate to the nearest grid point minimizes the total expected score. All
other minimizers differ only at exact halfway targets, where any point between the two
neighboring grid points is allowed, provided the report remains a valid CDF.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
complete optimal-report characterization for shared-phase stratified finite ensembles under an
integrated binary score is proved here. -/
theorem stratified_ensemble_brier {I : Type*} [Fintype I] [LinearOrder I] (m : ℕ) (hm : 2 ≤ m)
    (w p : I → ℝ) (pw : ∀ i, 0 < w i) (hp : Monotone p) (box : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    let n := fun i => ⌊(m:ℝ)*p i+1/2⌋; let r := fun i => (n i:ℝ)/m
    let ok := fun u : I → ℝ => Monotone u ∧ ∀ i,u i∈Icc (0:ℝ) 1
    let risk := fun u : I → ℝ => ∑ i,w i*phaseCountLoss (m*u i) (m*p i)
    ok r ∧ (∀ i,phaseCountLoss (m*r i) (m*p i)=((n i:ℝ)-m*p i)^2) ∧
      ∀ u,ok u → ((∀ v,ok v → risk u≤risk v) ↔ ∀ i,if m*p i=(n i:ℝ)-1/2
        then m*u i∈Icc ((n i:ℝ)-1) (n i) else m*u i=n i) := by
  classical
  intro n r ok risk
  have pm : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have grid i : (m:ℝ)*r i=(n i:ℝ) := by dsimp only [r]; field_simp
  have rok : ok r := by
    refine ⟨fun i j ij => div_le_div_of_nonneg_right ?_ pm.le,fun i => ?_⟩
    · exact_mod_cast Int.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left (hp ij) pm.le) _)
    · have l : 0≤n i := Int.floor_nonneg.mpr (by linarith only [mul_nonneg pm.le (box i).1])
      have h : n i≤(m:ℤ) := by
        have u := Int.floor_le ((m:ℝ)*p i+1/2)
        have b : (m:ℝ)*p i≤m := by simpa using mul_le_mul_of_nonneg_left (box i).2 pm.le
        by_contra! bad; have v : (m:ℝ)+1≤n i := by exact_mod_cast (show (m:ℤ)+1≤n i by omega)
        change (n i:ℝ)≤_ at u; linarith only [u,v,b]
      exact ⟨div_nonneg (by exact_mod_cast l) pm.le,(div_le_one pm).mpr (by exact_mod_cast h)⟩
  have val i : phaseCountLoss (m*r i) (m*p i)=((n i:ℝ)-m*p i)^2 := by
    apply (phaseCell _ _).2.mpr; split_ifs <;> rw [grid]
    constructor <;> linarith
  refine ⟨rok,val,fun u _ => ?_⟩
  have bound v : risk r≤risk v := by
    apply sum_le_sum; intro i _; rw [val]
    exact mul_le_mul_of_nonneg_left (phaseCell _ _).1 (pw i).le
  constructor
  · intro best i; apply (phaseCell _ _).2.mp
    have gap := le_antisymm (best r rok) (bound u); have zero :
        (∑ j,w j*(phaseCountLoss (m*u j) (m*p j)-phaseCountLoss (m*r j) (m*p j)))=0 := by
      simp_rw [mul_sub,sum_sub_distrib]; exact sub_eq_zero.mpr gap
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pw j).le (sub_nonneg.mpr
      ((val j).trans_le (phaseCell _ _).1)))).mp zero i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pw i).ne')).trans (val i)
  · intro fit v _; apply le_trans _ (bound v); apply sum_le_sum; intro i _; rw [val]
    exact mul_le_mul_of_nonneg_left ((phaseCell _ _).2.mpr (fit i)).le (pw i).le

end MathlibExt.Probability
