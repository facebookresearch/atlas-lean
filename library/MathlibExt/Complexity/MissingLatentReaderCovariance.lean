/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset

/-- **Two observed binary-reader covariances give a sharp interval for the third.**
Three binary readers have independent responses within each of two latent classes.
All conditional response differences point in the same direction. Write $m_i$ for
their marginal means and $A,B$ for the positive covariances of reader zero with the
other two. No prevalence or third-order moment is observed. For the missing covariance
$C$, the lower endpoint is $AB/[m_0(1-m_0)]$. The two remaining single-reader variance
bounds and the two cross-cell nonnegativity bounds give four upper limits. All bounds
are simultaneous and all intermediate covariances are attained.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214, relates coordinate resampling to a variance
conditional on the other coordinates. The completion test for a missing covariance of three
binary readers is proved here. -/
theorem missing_latent_reader_covariance (m : Fin 3 → ℝ) (hm : ∀ i, m i ∈ Set.Ioo (0 : ℝ) 1)
    (A B : ℝ) (pa : 0 < A) (pb : 0 < B)
    (ha : A ≤ min (m 0 * (1 - m 1)) (m 1 * (1 - m 0)))
    (hb : B ≤ min (m 0 * (1 - m 2)) (m 2 * (1 - m 0))) (C : ℝ) :
    let V := fun i => m i*(1-m i)
    let fit := ∃ (p : ℝ) (l h : Fin 3 → ℝ),p∈Set.Ioo (0:ℝ) 1 ∧
      (∀ i,0≤l i ∧ l i<h i ∧ h i≤1 ∧ (1-p)*l i+p*h i=m i) ∧
      (let cov := fun i j => p*(1-p)*(h i-l i)*(h j-l j)
       cov 0 1=A ∧ cov 0 2=B ∧ cov 1 2=C)
    fit ↔ C∈Set.Icc (A*B/V 0) (min (min (V 1*B/A) (V 2*A/B))
      (min (m 1*(1-m 2)) (m 2*(1-m 1)))) := by
  classical
  intro V fit; have pv i : 0<V i := mul_pos (hm i).1 (sub_pos.mpr (hm i).2)
  constructor
  · rintro ⟨p,l,h,pP,box,a,b,c⟩
    let k := p*(1-p); let d := fun i => h i-l i
    have pos i : 0<d i := sub_pos.mpr (box i).2.1
    have pk : 0<k := mul_pos pP.1 (sub_pos.mpr pP.2)
    change k*d 0*d 1=A at a; change k*d 0*d 2=B at b; change k*d 1*d 2=C at c
    have pc : 0<C := c ▸ mul_pos (mul_pos pk (pos 1)) (pos 2)
    have bound i j : k*d i*d j≤m i*(1-m j) := by
      have lo i : p*d i≤m i := by dsimp only [d]; linarith only [(box i).1,(box i).2.2.2]
      have hi i : (1-p)*d i≤1-m i := by dsimp only [d]; linarith only [(box i).2.2.1,(box i).2.2.2]
      have e := mul_le_mul (lo i) (hi j) (mul_nonneg (sub_pos.mpr pP.2).le (pos j).le) (hm i).1.le
      dsimp only [k]; linarith only [e]
    rw [Set.mem_Icc,le_min_iff,le_min_iff,le_min_iff]; refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
    · apply (div_le_iff₀ (pv 0)).mpr; have z := mul_le_mul_of_nonneg_right (bound 0 0) pc.le
      rw [←a,←b,←c]; rw [←c] at z; dsimp only [V]; linarith only [z]
    · apply (le_div_iff₀ pa).mpr; have z := mul_le_mul_of_nonneg_right (bound 1 1) pb.le
      rw [←a,←b,←c]; rw [←b] at z; dsimp only [V]; linarith only [z]
    · apply (le_div_iff₀ pb).mpr; have z := mul_le_mul_of_nonneg_right (bound 2 2) pa.le
      rw [←a,←b,←c]; rw [←a] at z; dsimp only [V]; linarith only [z]
    · exact c ▸ bound 1 2
    · simpa only [mul_right_comm k (d 1) (d 2),←c] using bound 2 1
  · intro bounds; rcases bounds with ⟨low,hi⟩
    rw [le_min_iff,le_min_iff,le_min_iff] at hi
    have pc : 0<C := (div_pos (mul_pos pa pb) (pv 0)).trans_le low
    let x := sqrt (A*B/C); have px : 0<x := sqrt_pos.mpr (div_pos (mul_pos pa pb) pc)
    have x2 : x^2*C=A*B := (eq_div_iff pc.ne').mp (sq_sqrt (div_pos (mul_pos pa pb) pc).le)
    let r := (![x,A/x,B/x] : Fin 3 → ℝ)
    have a : r 0*r 1=A := by change x*(A/x)=A; field_simp [px.ne']
    have b : r 0*r 2=B := by change x*(B/x)=B; field_simp [px.ne']
    have c : r 1*r 2=C := by change A/x*(B/x)=C; field_simp [px.ne']; linear_combination -x2
    have pos i : 0<r i := by
      fin_cases i <;> first | exact px | exact div_pos pa px | exact div_pos pb px
    have d0 : r 0*r 0≤V 0 := by
      apply (mul_le_mul_iff_left₀ pc).mp; change x*x*C≤V 0*C
      nlinarith only [x2,(div_le_iff₀ (pv 0)).mp low]
    have d1 : r 1*r 1≤V 1 := by
      apply (mul_le_mul_iff_left₀ pb).mp; have z := (le_div_iff₀ pa).mp hi.1.1
      rw [←a,←b,←c] at z; rw [←b]; linarith only [z]
    have d2 : r 2*r 2≤V 2 := by
      apply (mul_le_mul_iff_left₀ pa).mp; have z := (le_div_iff₀ pb).mp hi.1.2
      rw [←a,←b,←c] at z; rw [←a]; linarith only [z]
    have every (i j : Fin 3) : r i*r j≤m i*(1-m j) := by
      have hA := le_min_iff.mp ha; have hB := le_min_iff.mp hb
      fin_cases i <;> fin_cases j
      · exact d0
      · change r 0*r 1≤_; rw [a]; exact hA.1
      · change r 0*r 2≤_; rw [b]; exact hB.1
      · change r 1*r 0≤_; rw [mul_comm,a]; exact hA.2
      · exact d1
      · change r 1*r 2≤_; rw [c]; exact hi.2.1
      · change r 2*r 0≤_; rw [mul_comm,b]; exact hB.2
      · change r 2*r 1≤_; rw [mul_comm,c]; exact hi.2.2
      · exact d2
    let s := univ.sup' univ_nonempty (fun i => r i/(1-m i))
    have L i : r i/(1-m i)≤s := le_sup' (fun i => r i/(1-m i)) (mem_univ i)
    have ps : 0<s := (div_pos (pos 0) (sub_pos.mpr (hm 0).2)).trans_le (L 0)
    have U i : s*r i≤m i := by
      obtain ⟨j,_,eq⟩ := exists_mem_eq_sup' univ_nonempty (fun j => r j/(1-m j)); change s=_ at eq
      rw [eq,div_mul_eq_mul_div]; apply (div_le_iff₀ (sub_pos.mpr (hm j).2)).mpr
      simpa only [mul_comm (r j)] using every i j
    let p := s^2/(1+s^2); let l := fun i => m i-s*r i; let h := fun i => m i+r i/s
    have den : 0<1+s^2 := by positivity
    have age : 1-p=1/(1+s^2) := by dsimp only [p]; field_simp [den.ne']; ring
    have joint i j : p*(1-p)*(h i-l i)*(h j-l j)=r i*r j := by
      rw [age]; dsimp only [p,h,l]; field_simp [ps.ne',den.ne']; ring
    refine ⟨p,l,h,⟨div_pos (sq_pos_of_pos ps) den,(div_lt_one den).mpr (by linarith)⟩,
      fun i => ?_,?_,?_,?_⟩
    · refine ⟨sub_nonneg.mpr (U i),?_,?_,?_⟩
      · dsimp only [l,h]; linarith only [mul_pos ps (pos i),div_pos (pos i) ps]
      · have z := (div_le_iff₀ (sub_pos.mpr (hm i).2)).mp (L i)
        have t : r i/s≤1-m i := (div_le_iff₀ ps).mpr (by linarith only [z])
        dsimp only [h]; linarith
      · rw [age]; dsimp only [p,h,l]; field_simp [den.ne',ps.ne']; ring
    · exact (joint 0 1).trans a
    · exact (joint 0 2).trans b
    · exact (joint 1 2).trans c

end MathlibExt.Probability
