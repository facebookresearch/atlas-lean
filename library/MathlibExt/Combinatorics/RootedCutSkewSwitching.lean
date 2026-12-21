/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering signed weights from rooted random-cut observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan chooses independent vertex sides for
MaxCut. The rooted two- and three-site inverse for signed weights is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RootedCutSkewSwitching

/-- **Third sign moment for one rooted triangle.** Scale and center fair binary
cut scores so that an edge contributes its weight times the product of its endpoint signs.
By simultaneous sign symmetry fix the root sign positive and average over the four equally
likely remaining assignments, with root weights $a,b$ and outer weight $c$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan draws fair independent vertex sides.
The scaled centered score reading is defined here. -/
noncomputable def skew (a b c : ℝ) := ((a+b+c)^3+(a-b-c)^3+(-a+b-c)^3+(-a-b+c)^3)/4

/-- **Root-star variances and rooted skews identify every edge up to vertex signs.**
On a signed graph with a distinguished root, assume its weight to every outer vertex is
nonzero. On root edges observe squared weights; on pairs of distinct outer vertices observe
the third sign moment of their rooted triangle. Symmetric outer-edge tables have zero
diagonal and may contain missing edges. Equality of all these local readings is equivalent
to a simultaneous choice of vertex signs, taking the root sign positive. Without the root
nonvanishing condition a rooted edge product may conceal even the magnitude of an outer edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan analyzes a random cut in an unweighted
graph. The local signed-weight inverse with only one triangle family is proved here. -/
theorem identify {I : Type*} (a b : I → ℝ) (C D : I → I → ℝ) (full : ∀ i, a i ≠ 0)
    (diag : ∀ i, C i i = 0 ∧ D i i = 0) :
    (∀ x y z,skew x y z=6*x*y*z) ∧
      (((∀ i,(a i)^2=(b i)^2) ∧
        (∀ i j,i≠j → skew (a i) (a j) (C i j)=skew (b i) (b j) (D i j))) ↔
        ∃ s : I → ℝ,(∀ i,s i=1 ∨ s i= -1) ∧ (∀ i,b i=s i*a i) ∧ ∀ i j,D i j=s i*s j*C i j) ∧
      (skew 0 1 2=skew 0 1 3 ∧ (2:ℝ)≠3 ∧ (2:ℝ)≠ -3) := by
  classical
  have eval x y z : skew x y z=6*x*y*z := by dsimp [skew]; ring
  refine ⟨eval,⟨?_,?_⟩,by norm_num [skew]⟩
  · rintro ⟨square,triangle⟩; let s := fun i ↦ b i/a i
    have base i : b i=s i*a i := by dsimp [s]; field_simp [full i]
    have unit i : s i=1 ∨ s i= -1 := by
      have z : (b i-a i)*(b i+a i)=0 := by linear_combination -square i
      rcases mul_eq_zero.mp z with z|z
      · left; exact (div_eq_iff (full i)).mpr (by linarith)
      · right; exact (div_eq_iff (full i)).mpr (by linarith)
    refine ⟨s,unit,base,?_⟩; intro i j; by_cases eq : i=j
    · subst j; rw [(diag i).1,(diag i).2,mul_zero]
    · have h := triangle i j eq; rw [eval,eval,base i,base j] at h
      have scale : s i*s i=1 ∧ s j*s j=1 := by
        rcases unit i with hi|hi <;> rcases unit j with hj|hj <;> norm_num [hi,hj]
      apply mul_left_cancel₀ (mul_ne_zero (full i) (full j))
      calc
        a i*a j*D i j = (s i*s i)*(s j*s j)*(a i*a j*D i j) := by rw [scale.1,scale.2]; ring
        _ = a i*a j*(s i*s j*C i j) := by linear_combination -(s i*s j)*h/6
  · rintro ⟨s,unit,base,edge⟩; constructor
    · intro i; rw [base]; rcases unit i with e|e <;> rw [e] <;> ring
    · intro i j _; rw [eval,eval,base,base,edge]
      rcases unit i with hi|hi <;> rcases unit j with hj|hj <;> rw [hi,hj] <;> ring

end MathlibExt.Combinatorics.RootedCutSkewSwitching
