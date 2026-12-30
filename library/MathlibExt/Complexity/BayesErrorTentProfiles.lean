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

private theorem boundedTentProfiles {I : Type*} [Fintype I] (c h d : I → ℝ) (pos : ∀ i, 0 < h i)
    (lt : ∀ i, h i < c i) (amp : ∀ i, |d i| < 1) :
    let O := Option (I × Fin 3)
    let law := fun p : O → ℝ => (∀ j,0<p j) ∧ (∑ j,p j)=1
    let risk := fun (p q : O → ℝ) (t : ℝ) => ∑ j,min (t*p j) (q j)
    ∃ (p q P Q : O → ℝ) (k : ℝ),0<k ∧ law p ∧ law q ∧ law P ∧ law Q ∧
      (∀ j,q j/p j=Q j/P j) ∧ ∀ t>0,risk p q t-risk P Q t=k*∑ i,d i*max 0 (h i-|t-c i|) := by
  classical
  intro O law risk
  let r (i : I) : Fin 3 → ℝ := ![c i-h i,c i,c i+h i]
  let w (x : ℝ) : Fin 3 → ℝ := ![1+x,2-2*x,1+x]
  have wp x (hx : |x|<1) (j : Fin 3) : 0<w x j := by
    obtain ⟨l,u⟩ := abs_lt.mp hx; fin_cases j <;> norm_num [w] <;> linarith
  have rp i (j : Fin 3) : 0<r i j := by
    have l := lt i; have u := pos i; fin_cases j <;> norm_num [r] <;> linarith
  let n : ℝ := ∑ _ : I,(4:ℝ); let m := ∑ i,4*c i; let Z := 1+n+m
  have nn : 0≤n := sum_nonneg fun _ _ => by norm_num
  have nm : 0≤m := sum_nonneg fun i _ => mul_nonneg (by norm_num) (le_trans (pos i).le (lt i).le)
  have pz : 0<Z := by dsimp only [Z]; linarith
  let raw (v : I → ℝ) : O → ℝ := fun o => match o with
    | none => Z-n
    | some (i,j) => w (v i) j
  let mult : O → ℝ := fun o => match o with
    | none => (Z-m)/(Z-n)
    | some (i,j) => r i j
  let A := fun (v : I → ℝ) j => raw v j/Z
  let B := fun (v : I → ℝ) j => raw v j*mult j/Z
  have dn : 0<Z-n := by dsimp only [Z]; linarith
  have dm : 0<Z-m := by dsimp only [Z]; linarith
  have mr (o : O) : 0<mult o := by cases o with
                                    | none => exact div_pos dm dn
                                    | some a => exact rp a.1 a.2
  have laws v (hv : ∀ i,|v i|<1) : law (A v) ∧ law (B v) := by
    have rawpos (o : O) : 0<raw v o := by cases o with
                                         | none => exact dn
                                         | some a => exact wp _ (hv a.1) a.2
    have mass i : ∑ j,w (v i) j=4 := by rw [Fin.sum_univ_three]; dsimp [w]; ring
    have tilted i : ∑ j,w (v i) j*r i j=4*c i := by rw [Fin.sum_univ_three]; dsimp [w,r]; ring
    refine ⟨⟨fun j => div_pos (rawpos j) pz,?_⟩,
      ⟨fun j => div_pos (mul_pos (rawpos j) (mr j)) pz,?_⟩⟩
    · dsimp only [A]
      rw [←sum_div,(div_eq_iff pz.ne'),Fintype.sum_option,Fintype.sum_prod_type]
      dsimp only [raw]
      simp_rw [mass]; dsimp only [n]; ring
    · dsimp only [B]
      rw [←sum_div,(div_eq_iff pz.ne'),Fintype.sum_option,Fintype.sum_prod_type]
      dsimp only [raw,mult]
      simp_rw [tilted]; field_simp [dn.ne']; dsimp only [m]; ring
  let zero := fun _ : I => (0:ℝ)
  have base := laws zero (fun _ => by norm_num [zero]); have alt := laws d amp
  refine ⟨A zero,B zero,A d,B d,1/Z,by positivity,base.1,base.2,alt.1,alt.2,?_,?_⟩
  · intro j; have eql v (p : 0<A v j) : B v j/A v j=mult j := by
      apply (div_eq_iff p.ne').mpr; dsimp only [A,B]; ring
    rw [eql _ (base.1.1 _),eql _ (alt.1.1 _)]
  · intro t pt
    have expr v (hv : law (A v)) : risk (A v) (B v) t=∑ j,raw v j*min t (mult j)/Z := by
      apply sum_congr rfl; intro j _; have nn := (hv.1 j).le
      change min (t*(raw v j/Z)) (raw v j*mult j/Z)=_
      rw [show raw v j*mult j/Z=(mult j)*(raw v j/Z) by ring,←min_mul_of_nonneg _ _ nn]; ring
    rw [expr _ base.1,expr _ alt.1,←sum_div,←sum_div,←sub_div,one_div,mul_comm,←div_eq_mul_inv]
    congr 1; rw [←sum_sub_distrib,Fintype.sum_option,Fintype.sum_prod_type]
    dsimp only [raw,mult,zero]
    rw [sub_self,zero_add]; apply sum_congr rfl; intro i _
    rw [Fin.sum_univ_three]; dsimp [w,r]; have hp := pos i
    by_cases l : t<c i-h i
    · rw [min_eq_left l.le,min_eq_left (by linarith : t≤c i),min_eq_left (by linarith : t≤c i+h i),
        abs_of_nonpos (by linarith),max_eq_left (by linarith)]; ring
    · by_cases b : t<c i
      · rw [min_eq_right (le_of_not_gt l),min_eq_left b.le,min_eq_left (by linarith : t≤c i+h i),
          abs_of_nonpos (by linarith),max_eq_right (by linarith)]; ring
      · by_cases u : t<c i+h i
        · rw [min_eq_right (le_of_not_gt l),min_eq_right (le_of_not_gt b),min_eq_left u.le,
            abs_of_nonneg (by linarith),max_eq_right (by linarith)]; ring
        · rw [min_eq_right (le_of_not_gt l),min_eq_right (le_of_not_gt b),
            min_eq_right (le_of_not_gt u),
            abs_of_nonneg (by linarith),max_eq_left (by linarith)]; ring

/-- **Binary experiments with shared likelihood ratios realize signed peaks of prior odds.**
Prescribe finitely many odds intervals of centers $c_i$ and half-widths $h_i<c_i$,
with signed amplitudes. Two binary experiments can have the same strictly positive
likelihood ratio on every named outcome but exhibit the prescribed sum of triangular
advantages, up to one positive scale. At prior odds $t$, Bayes error before division
by $1+t$ is the sum of the smaller of the two weighted conditional outcome masses.
The construction works even when the prescribed intervals overlap.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks for a variation formula on finite
laws. The construction of locally varying testing advantages is proved here. -/
theorem bayes_error_tent_profiles {I : Type*} [Fintype I] (c h d : I → ℝ) (pos : ∀ i, 0 < h i)
    (lt : ∀ i, h i < c i) :
    let O := Option (I × Fin 3)
    let law := fun p : O → ℝ => (∀ j,0<p j) ∧ (∑ j,p j)=1
    let risk := fun (p q : O → ℝ) (t : ℝ) => ∑ j,min (t*p j) (q j)
    ∃ (p q P Q : O → ℝ) (k : ℝ),0<k ∧ law p ∧ law q ∧ law P ∧ law Q ∧
      (∀ j,q j/p j=Q j/P j) ∧ ∀ t>0,risk p q t-risk P Q t=k*∑ i,d i*max 0 (h i-|t-c i|) := by
  classical
  intro O law risk
  let G := 1+∑ i,|d i|
  have pG : 0<G := by dsimp only [G]; positivity
  let v := fun i => d i/G
  have small i : |v i|<1 := by
    dsimp only [v]; rw [abs_div,abs_of_pos pG,div_lt_one pG]
    have le := single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg (d j)) (mem_univ i)
    dsimp only [G]; linarith only [le]
  obtain ⟨p,q,P,Q,k,pk,l,m,n,o,same,eq⟩ := boundedTentProfiles c h v pos lt small
  refine ⟨p,q,P,Q,k/G,div_pos pk pG,l,m,n,o,same,?_⟩
  intro t pt; rw [show risk p q t-risk P Q t=_ from eq t pt]
  dsimp only [v]; simp_rw [div_mul_eq_mul_div]; rw [←sum_div]; ring

end MathlibExt.Probability
