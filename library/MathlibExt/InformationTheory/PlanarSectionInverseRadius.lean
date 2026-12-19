/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Inverse apparent radii of planar sphere sections have divergent second moments.**
A plane meets radius class $i$ with probability proportional to its frequency times $r_i$.
Within a hit sphere the absolute offset as a fraction of radius is uniform on $[0,1]$.
For $0\le k<1$, keep absolute offset fractions at most $k$, counting discarded sections as zero. The
mean inverse
section radius is $\arcsin(k)$ divided by the mean sphere radius. The second moment is the
mean inverse sphere radius divided by twice the mean sphere radius, times the log odds
$\log((1+k)/(1-k))$. Its values are unbounded although the first moments have a finite cap.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (uniform coordinates).
Proved here: both sliced inverse-radius moments and their different behavior at grazing hits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem planar_section_inverse_radius {ι : Type*} [Fintype ι] (w r : ι → ℝ)
    (wn : ∑ i, w i = 1) (nonneg : ∀ i, 0 ≤ w i) (rp : ∀ i, 0 < r i) :
    let R := ∑ i,w i*r i; let H := ∑ i,w i/r i
    let obs := fun (j : ℕ) (k : ℝ) => ∑ i,(w i*r i/R)*
      (∫ u in (0:ℝ)..k, (1/(r i*sqrt (1-u^2)))^j)
    (∀ k∈Ico (0:ℝ) 1,obs 1 k=arcsin k/R ∧ obs 2 k=H/(2*R)*log ((1+k)/(1-k))) ∧
      (∀ k∈Ico (0:ℝ) 1,obs 1 k≤π/(2*R)) ∧ ∀ y>0,∃ k∈Ioo (0:ℝ) 1,obs 2 k=y := by
  intro R H obs
  have somePos : ∃ i,w i>0 := by
    by_contra! no
    have eq : ∑ i,w i=0 := by
      apply Finset.sum_eq_zero; intro i _; exact le_antisymm (no i) (nonneg i)
    linarith only [eq,wn]
  obtain ⟨j,wp⟩ := somePos
  have posR : 0<R := Finset.sum_pos' (fun i _ => mul_nonneg (nonneg i) (rp i).le)
    ⟨j,Finset.mem_univ _,mul_pos wp (rp j)⟩
  have posH : 0<H := Finset.sum_pos' (fun i _ => div_nonneg (nonneg i) (rp i).le)
    ⟨j,Finset.mem_univ _,div_pos wp (rp j)⟩
  have calcM k (hk : k∈Ico (0:ℝ) 1) : obs 1 k=arcsin k/R ∧
      obs 2 k=H/(2*R)*log ((1+k)/(1-k)) := by
    have dom u (hu : u∈uIcc 0 k) : 0≤u ∧ u<1 := by
      rw [uIcc_of_le hk.1] at hu; exact ⟨hu.1,hu.2.trans_lt hk.2⟩
    have sqp u (hu : u∈uIcc 0 k) : 0<1-u^2 := by
      obtain ⟨l,r⟩ := dom u hu
      nlinarith only [mul_pos (sub_pos.mpr r) (by linarith only [l] : 0<1+u)]
    have arc : (∫ u in (0:ℝ)..k,1/sqrt (1-u^2))=arcsin k := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=arcsin) (fun u hu => by
        obtain ⟨l,r⟩ := dom u hu
        simpa only [one_div] using hasDerivAt_arcsin (by linarith only [l]) r.ne)
        (by apply ContinuousOn.intervalIntegrable; apply continuousOn_const.div (by fun_prop)
            exact fun u hu => (sqrt_pos.mpr (sqp u hu)).ne'),arcsin_zero,sub_zero]
    let f := fun u : ℝ => (log (1+u)-log (1-u))/2
    have d u (hu : u∈uIcc 0 k) : HasDerivAt f (1/(1-u^2)) u := by
      obtain ⟨l,r⟩ := dom u hu; have p : 0<1+u := by linarith
      convert ((((hasDerivAt_id u).const_add 1).log p.ne').sub
        (((hasDerivAt_id u).const_sub 1).log (sub_pos.mpr r).ne')).div_const 2 using 1
      · rfl
      · simp; field_simp [(sqp u hu).ne']; ring
    have logI : (∫ u in (0:ℝ)..k,1/(1-u^2))=log ((1+k)/(1-k))/2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_const.div (by fun_prop); exact fun u hu => (sqp u hu).ne')]
      dsimp only [f]; rw [log_div (by linarith only [hk.1]) (sub_pos.mpr hk.2).ne']; simp
    constructor
    · dsimp only [obs]; calc
        _ = ∑ i,w i*(arcsin k/R) := by
          apply Finset.sum_congr rfl; intro i _
          simp_rw [pow_one,show ∀ u : ℝ,1/(r i*sqrt (1-u^2))=(1/r i)*(1/sqrt (1-u^2)) by
            intro u; ring]; rw [intervalIntegral.integral_const_mul,arc]; field_simp [(rp i).ne']
        _ = _ := by rw [←Finset.sum_mul,wn,one_mul]
    · dsimp only [obs]; calc
        _ = ∑ i,(w i/r i)*(log ((1+k)/(1-k))/(2*R)) := by
          apply Finset.sum_congr rfl; intro i _
          have e : (∫ u in (0:ℝ)..k,(1/(r i*sqrt (1-u^2)))^2)=
              (1/r i^2)*(∫ u in (0:ℝ)..k,1/(1-u^2)) := by
            rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
            intro u hu; dsimp only; rw [div_pow,mul_pow,sq_sqrt (sqp u hu).le]
            field_simp [(rp i).ne',(sqp u hu).ne']
          rw [e,logI]; field_simp
        _ = _ := by rw [←Finset.sum_mul]; dsimp only [H]; ring
  refine ⟨calcM,?_,?_⟩
  · intro k hk; rw [(calcM k hk).1]; have z := arcsin_le_pi_div_two k
    field_simp; linarith only [z]
  · intro y yp; let t := 2*R*y/H; let e := exp t
    have ep : 1<e := one_lt_exp_iff.mpr (by positivity)
    let k := (e-1)/(e+1); have den : 0<e+1 := by linarith
    have kl : 0<k := div_pos (sub_pos.mpr ep) den
    have ku : k<1 := (div_lt_one den).mpr (by linarith)
    refine ⟨k,⟨kl,ku⟩,?_⟩; rw [(calcM k ⟨kl.le,ku⟩).2]
    have odds : (1+k)/(1-k)=e := by
      apply (div_eq_iff (sub_pos.mpr ku).ne').mpr
      dsimp only [k]; field_simp; ring
    rw [odds,log_exp]; dsimp only [t]; field_simp

end InformationTheory
