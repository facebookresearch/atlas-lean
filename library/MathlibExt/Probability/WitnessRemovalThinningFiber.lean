/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Missed detections versus silent scans after witness removal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, pp. 29–30. Vadhan counts satisfying assignments using clause
witnesses. The deletion control, binomial retention and dropout identifiability are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.WitnessRemovalThinningFiber
open Polynomial

/-- **Paired count-generating polynomials with one genuine witness removed in arm two.**
The coefficient of degree $j$ in $P$ is the probability of $j+1$ witnesses. The
remaining probability is an empty input. Conditional on each input, a scan is live with probability
$g$; given that input and a live scan, retain the available witnesses independently,
each with probability $a$. A silent scan
outputs zero. Remove a witness from each nonempty input in the second arm before
detection. Inverse assertions below extend algebraically to arbitrary real coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, pp. 29–30. Vadhan represents DNF satisfaction by clause
witnesses. The deletion-control and whole-scan dropout generating polynomials are defined here.
-/
noncomputable def scans (P : ℝ[X]) (a g : ℝ) :=
  let u : ℝ[X] := 1+C a*(X-1); let H := C g*P; let M := H.comp u
  (1+u*M-C (H.eval 1),1+M-C (H.eval 1))

private theorem undo (a : ℝ) (pa : a ≠ 0) (p q : ℝ[X])
    (e : p.comp (1 + C a * (X - 1)) = q.comp (1 + C a * (X - 1))) : p=q := by
  let inv : ℝ[X] := 1+C a⁻¹*(X-1)
  have one : (1+C a*(X-1) : ℝ[X]).comp inv=X := by
    simp only [add_comp,one_comp,mul_comp,C_comp,sub_comp,X_comp,inv];
    rw [add_sub_cancel_left,←mul_assoc,←C_mul,mul_inv_cancel₀ pa,C_1,one_mul]; ring
  have h := congrArg (fun z : ℝ[X] ↦ z.comp inv) e
  simpa only [comp_assoc,one,comp_X] using h

/-- **Deletion controls separate per-witness sensitivity from the effective nonempty law.**
When positive input mass occurs at some multiplicity above one, $P$ is nonconstant.
Assume both sensitivities and the reference scan-live weight nonzero. The two arm curves
agree precisely when sensitivities agree and *all live-weighted positive masses*
agree. The observations identify $gP$, not in general the live weight $g$ and the law
$P$ separately. For singleton-only inputs they identify the product of sensitivity,
live probability and original singleton mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, pp. 29–30. Vadhan's satisfying assignments can have multiple
clause witnesses. The exact dropout fiber for the two count curves and singleton exception are
derived here. -/
theorem fiber (p q : ℝ[X]) (a b g h : ℝ) (pa : a ≠ 0) (pb : b ≠ 0) (pg : g ≠ 0)
    (nonconst : 0 < p.natDegree) :
    (scans p a g=scans q b h ↔ a=b ∧ C g*p=C h*q) ∧
      ∀ r s : ℝ,scans (C r) a g=scans (C s) b h ↔ a*g*r=b*h*s := by
  let U : ℝ[X] := 1+C a*(X-1); let V : ℝ[X] := 1+C b*(X-1)
  let P := C g*p; let Q := C h*q; let M := P.comp U; let N := Q.comp V
  have inject (z : ℝ[X]) (e : M=C (z.eval 1)) : False := by
    have ec : P=C (z.eval 1) := undo a pa _ _ (by simpa only [C_comp] using e)
    have pdeg : P.natDegree=p.natDegree := natDegree_C_mul pg
    rw [ec,natDegree_C] at pdeg; omega
  constructor
  · constructor
    · intro e; have u := congrArg Prod.fst e; have v := congrArg Prod.snd e
      change 1+U*M-C (P.eval 1)=1+V*N-C (Q.eval 1) at u
      change 1+M-C (P.eval 1)=1+N-C (Q.eval 1) at v
      have diff : (X-1)*(C a*M-C b*N)=0 := by dsimp only [U,V] at u; linear_combination u-v
      have xm : (X-1 : ℝ[X])≠0 := X_sub_C_ne_zero 1
      have mass := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left xm)
      have ae : a=b := by
        by_contra ne
        let z := b*(Q.eval 1-P.eval 1)/(a-b)
        have ce : C (a-b)*M=C (b*(Q.eval 1-P.eval 1)) := by
          simp only [map_sub,map_mul]; linear_combination mass-C b*v
        have inverse : C (a-b)*C z=C (b*(Q.eval 1-P.eval 1)) := by
          rw [←C_mul]; congr 1; dsimp only [z]; field_simp
        have m := mul_left_cancel₀ (C_ne_zero.mpr (sub_ne_zero.mpr ne)) (ce.trans inverse.symm)
        exact inject (C z) (by simpa only [eval_C] using m)
      subst b; have m := mul_left_cancel₀ (C_ne_zero.mpr pa) mass
      exact ⟨rfl,undo a pa _ _ m⟩
    · rintro ⟨rfl,e⟩; dsimp only [scans]; rw [e]
  · intro r s; have constant x t w : scans (C x) t w=(1+C (t*w*x)*(X-1),1) := by
      dsimp only [scans]; rw [←C_mul,C_comp,eval_C]; simp only [map_mul]; congr 1 <;> ring
    rw [constant,constant,Prod.mk.injEq]; constructor
    · rintro ⟨e,_⟩; have d : (C (a*g*r)-C (b*h*s))*(X-1)=0 := by linear_combination e
      have xm : (X-1 : ℝ[X])≠0 := X_sub_C_ne_zero 1
      exact C_injective (sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right xm))
    · intro eq; simp [eq]

end MathlibExt.Probability.WitnessRemovalThinningFiber
