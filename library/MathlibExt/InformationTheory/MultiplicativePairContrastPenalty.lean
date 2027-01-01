/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **The geometric midpoint eliminates all contrast noise in unbiased equivariant pooling.**
A pair of positive readings has the form $(AD,A/D)$, where the strictly positive
amplitude $A$ is independent of the strictly positive ratio factor $D$. Both laws
have finite nonempty supports with positive weights.
Normalize the target to one. For any degree-one homogeneous rule,
unbiasedness fixes the average of its values at $(D,1/D)$. Its squared risk exceeds that of
the normalized geometric midpoint by the amplitude second moment times the contrast variance.
The excess vanishes only for agreement with that midpoint throughout the support. In particular
an unbiased rescaling of the arithmetic mean is just as good precisely when $D+1/D$ is constant.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662, poses squared-loss estimation of a coin bias. The
multiplicative repeat model here uses squared loss on the scale of the target, not the coin
model.
Proved here: the risk identity and equality cases for positive multiplicative repeat readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem multiplicative_pair_contrast_penalty {ι η : Type*} [Fintype ι] [Fintype η]
    [Nonempty ι] [Nonempty η] (w a : ι → ℝ) (v d : η → ℝ) (wp : ∀ i, 0 < w i)
    (vp : ∀ j, 0 < v j) (ap : ∀ i, 0 < a i) (dp : ∀ j, 0 < d j)
    (wn : ∑ i, w i = 1) (vn : ∑ j, v j = 1) :
    let m := ∑ i,w i*a i; let s := ∑ i,w i*(a i)^2
    let E := fun f : ℝ → ℝ → ℝ => ∑ i,∑ j,w i*v j*f (a i*d j) (a i/d j)
    let U := fun f : ℝ → ℝ → ℝ => E (fun x y => (f x y-1)^2)
    let G := fun x y : ℝ => sqrt (x*y)/m
    let H := fun j => d j+1/d j; let n := ∑ j,v j*H j; let L := fun x y : ℝ => (x+y)/(m*n)
    E G=1 ∧ E L=1 ∧ U G=s/m^2-1 ∧
      (∀ f : ℝ → ℝ → ℝ,(∀ t>0,∀ x y,f (t*x) (t*y)=t*f x y) → E f=1 →
        U f-U G=s*(∑ j,v j*(f (d j) (1/d j)-1/m)^2) ∧ U G≤U f ∧
          (U G=U f ↔ ∀ i j,f (a i*d j) (a i/d j)=G (a i*d j) (a i/d j))) ∧
      (U G=U L ↔ ∀ j,H j=n) := by
  intro m s E U G H n L
  have mp : 0<m := sum_pos (fun i _ => mul_pos (wp i) (ap i)) univ_nonempty
  have sp : 0<s := sum_pos (fun i _ => mul_pos (wp i) (sq_pos_of_pos (ap i))) univ_nonempty
  have hp j : 0<H j := add_pos (dp j) (one_div_pos.mpr (dp j))
  have np : 0<n := sum_pos (fun j _ => mul_pos (vp j) (hp j)) univ_nonempty
  have geo i j : G (a i*d j) (a i/d j)=a i/m := by
    dsimp only [G]; rw [show a i*d j*(a i/d j)=(a i)^2 by field_simp [(dp j).ne'],sqrt_sq (ap i).le]
  have sep (f : ι → ℝ) (g : η → ℝ) : (∑ i,∑ j,w i*v j*(f i*g j))=(∑ i,w i*f i)*(∑ j,v j*g j) := by
    rw [sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  have prod (f : ℝ → ℝ → ℝ) (g : η → ℝ) (rep : ∀ i j,f (a i*d j) (a i/d j)=a i*g j) :
      E f=m*(∑ j,v j*g j) ∧ U f=s*(∑ j,v j*g j^2)-2*E f+1 := by
    have ex : E f=m*(∑ j,v j*g j) := by dsimp only [E]; simp_rw [rep]; exact sep a g
    refine ⟨ex,?_⟩; dsimp only [U,E]; simp_rw [rep]; have row i j : w i*v j*(a i*g j-1)^2=
        w i*v j*((a i)^2*(g j)^2)-2*(w i*v j*(a i*g j))+w i*v j := by ring
    simp_rw [row,sum_add_distrib,sum_sub_distrib,←mul_sum]
    rw [sep,sep,←sum_mul,wn,vn]
    dsimp only [s,m]
    ring
  have geom := prod G (fun _ => 1/m) (fun i j => by rw [geo]; ring)
  have eg : E G=1 := by rw [geom.1,←sum_mul,vn]; field_simp
  have ug : U G=s/m^2-1 := by rw [geom.2,eg,←sum_mul,vn]; ring
  have add i j : L (a i*d j) (a i/d j)=a i*(H j/(m*n)) := by dsimp only [L,H]; ring
  have ar := prod L (fun j => H j/(m*n)) add
  have el : E L=1 := by
    rw [ar.1]; simp_rw [←mul_div_assoc]; rw [←sum_div]; change m*(n/(m*n))=1; field_simp
  have general (f : ℝ → ℝ → ℝ) (hom : ∀ t>0,∀ x y,f (t*x) (t*y)=t*f x y) (un : E f=1) :
      U f-U G=s*(∑ j,v j*(f (d j) (1/d j)-1/m)^2) ∧ U G≤U f ∧
        (U G=U f ↔ ∀ i j,f (a i*d j) (a i/d j)=G (a i*d j) (a i/d j)) := by
    let z := fun j => f (d j) (1/d j)
    have rep i j : f (a i*d j) (a i/d j)=a i*z j := by
      rw [show a i/d j=a i*(1/d j) by ring]; exact hom _ (ap i) _ _
    obtain ⟨avg,risk⟩ := prod f z rep; rw [un] at avg risk
    have em : ∑ j,v j*z j=1/m := (eq_div_iff mp.ne').mpr (by linarith only [avg])
    have row j : v j*(z j-1/m)^2=v j*(z j)^2-(2/m)*(v j*z j)+(1/m^2)*v j := by ring
    have gap : U f-U G=s*(∑ j,v j*(z j-1/m)^2) := by
      simp_rw [row]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,em,vn,ug,risk]; ring
    have nn j : 0≤v j*(z j-1/m)^2 := mul_nonneg (vp j).le (sq_nonneg _)
    refine ⟨gap,sub_nonneg.mp (gap ▸ mul_nonneg sp.le (sum_nonneg (fun j _ => nn j))),⟨?_,?_⟩⟩
    · intro eq i j; rw [eq,sub_self] at gap
      have zero := (mul_eq_zero.mp gap.symm).resolve_left sp.ne'
      have e := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp zero j (mem_univ _)
      have e' := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (vp j).ne'))
      rw [rep,geo,e']; ring
    · intro same
      dsimp only [U,E]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [same]
  refine ⟨eg,el,ug,general,?_⟩; rw [(general L (by intro t _ x y; dsimp only [L]; ring) el).2.2]
  constructor
  · intro eq j; let i : ι := Classical.choice inferInstance; have e := eq i j; rw [add,geo] at e
    field_simp [mp.ne',np.ne',(ap i).ne'] at e; linarith only [e]
  · intro same i j; rw [add,geo,same]; field_simp

end InformationTheory
