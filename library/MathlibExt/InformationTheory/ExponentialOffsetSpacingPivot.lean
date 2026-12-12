/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Real Finset Set MeasureTheory

/-- **Scale-free offset intervals from exponential spacings.** In an exponential-spacing model with
$n+1$ observations ($n\ge1$), the minimum exceeds the unknown offset by $Z_0/(n+1)$. The subsequent
spacings are $Z_j$ divided by their respective numbers at risk, where the $Z_j$ are independent
exponentials of the same unknown rate. The minimum excess times $n+1$, divided by the sum of the
weighted later spacings, has survival $(1+t)^{-n}$ for $t\ge0$. Among intervals of equal positive
width on this pivot starting at a nonnegative coordinate, starting at zero uniquely maximizes
coverage.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential density) and Exercise I.19,
p. 178 (order statistics).
Proved here: the offset pivot under the spacing model and its interval comparison.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_offset_spacing_pivot (k : ℕ) (l : ℝ) (hl : 0 < l) :
    let n := k+1
    let L := fun t : ℝ => Nat.rec (fun z : ℝ => exp (-l*t*z))
      (fun _ prior z => ∫ x : ℝ in Ioi 0,l*exp (-l*x)*prior (z+x)) n 0
    (∀ (d z₀ : ℝ) (z : Fin n → ℝ),let low := d+z₀/(n+1:ℕ)
      let gap := fun i : Fin n => z i/(n-i.val:ℕ)
      ((n+1:ℕ):ℝ)*(low-d)/(∑ i,(n-i.val:ℕ)*gap i)=z₀/(∑ i,z i)) ∧
      (∀ t≥0,L t=1/(1+t)^n) ∧ ∀ a w : ℝ,0≤a → 0<w →
        L a-L (a+w)≤L 0-L w ∧ (L a-L (a+w)=L 0-L w ↔ a=0) := by
  intro n L
  have eval (t : ℝ) (ht : 0≤t) : L t=1/(1+t)^n := by
    let R := Nat.rec (motive:=fun _ => ℝ → ℝ) (fun z : ℝ => exp (-l*t*z))
      (fun _ prior z => ∫ x : ℝ in Ioi 0,l*exp (-l*x)*prior (z+x))
    have id j z : R j z=exp (-l*t*z)/(1+t)^j := by
      induction j generalizing z with
      | zero => simp [R]
      | succ j ih =>
        change (∫ x : ℝ in Ioi 0,l*exp (-l*x)*R j (z+x))=_
        have pt x : l*exp (-l*x)*R j (z+x)=(l*exp (-l*t*z)/(1+t)^j)*exp (-(l*(1+t))*x) := by
          rw [ih,show -l*t*(z+x)= -l*t*z+(-l*t*x) by ring,exp_add,
            show -(l*(1+t))*x= -l*x+(-l*t*x) by ring,exp_add]; ring
        have pos : 0<1+t := by linarith only [ht]
        simp_rw [pt]
        rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hl pos))]
        simp only [mul_zero,exp_zero]; rw [pow_succ]; field_simp [hl.ne',pos.ne']
    change R n 0=_; simpa only [mul_zero,exp_zero] using id n 0
  refine ⟨?_,eval,?_⟩
  · intro d z₀ z low gap
    have eq i : ((n-i.val:ℕ):ℝ)*gap i=z i := by
      have nz : ((n-i.val:ℕ):ℝ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt i.isLt).ne'
      dsimp only [gap]; rw [mul_comm,div_mul_cancel₀ _ nz]
    simp_rw [eq]; dsimp only [low]; congr 1; field_simp; ring
  · intro a w ha hw; rw [eval a ha,eval (a+w) (add_nonneg ha hw.le),eval 0 le_rfl,eval w hw.le]
    simp only [add_zero,one_pow,div_one]; by_cases az : a=0
    · simp [az]
    · have ap := lt_of_le_of_ne ha (Ne.symm az)
      have pa : 0<1+a := by linarith
      have pw : 0<1+w := by linarith
      have small : 1<1+a := by linarith
      have den : 1<(1+a)^n := one_lt_pow₀ small (Nat.succ_ne_zero _)
      have shift : 0<1+w/(1+a) := by positivity
      have less : 1+w/(1+a)≤1+w := by have h := div_le_self hw.le small.le; linarith
      have fac : 1/(1+a)^n-1/(1+(a+w))^n=(1/(1+a)^n)*(1-1/(1+w/(1+a))^n) := by
        have eq : 1+(a+w)=(1+a)*(1+w/(1+a)) := by field_simp [pa.ne']; ring
        rw [eq,mul_pow]; field_simp [(pow_pos pa n).ne',(pow_pos shift n).ne']
      have b : 0<1-1/(1+w)^n := sub_pos.mpr ((div_lt_one (pow_pos pw _)).mpr
        (one_lt_pow₀ (by linarith : 1<1+w) (Nat.succ_ne_zero _)))
      have le : 1-1/(1+w/(1+a))^n≤1-1/(1+w)^n := by
        apply sub_le_sub_left
        exact one_div_le_one_div_of_le (pow_pos shift _) (pow_le_pow_left₀ shift.le less _)
      have lt : (1/(1+a)^n)*(1-1/(1+w/(1+a))^n)<1-1/(1+w)^n :=
        (mul_le_mul_of_nonneg_left le (one_div_pos.mpr (pow_pos pa _)).le).trans_lt
          (mul_lt_of_lt_one_left b ((div_lt_one (pow_pos pa _)).mpr den))
      rw [fac]; exact ⟨lt.le,iff_of_false lt.ne az⟩

end InformationTheory
