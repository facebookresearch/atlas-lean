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
# Product endpoints on a line through two observed populations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.1–3.5.2, pairwise independence, pp. 62–64; §6.1.2, mixtures of sources, pp. 173–174. Vadhan
discusses independence and finite mixtures. This two-population observation, quadratic test and
component identification are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoPopulationProductEndpointTest

/-- **Binary-pair mixture moments.** For $a,b,c,d,t$ in the unit interval the three coordinates are
the two positive marginals and the probability of two positives, for a mixture of two components
within which the bits are independent; the second component has weight $t$. For other real values
they are affine coordinates, not probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.1–3.5.2, pairwise independence, pp. 62–64; §6.1.2, mixtures of sources, pp. 173–174. Vadhan
discusses independence and mixing finite distributions. This binary-pair population table is
defined here. -/
def mix (a b c d t : ℝ) : ℝ × ℝ × ℝ :=
  ((1-t)*a+t*c,(1-t)*b+t*d,(1-t)*(a*b)+t*(c*d))

/-- **Two differently mixed populations identify both product tables if both marginals differ
between the components.** Let two binary product components differ in each marginal, and let the
second component's weight increase strictly from the first observed population to the second. Along
the observed line there are exactly two points at which the joint positive mass is the product of
the two positive marginals. These points recover both components and both weights uniquely in the
specified orientation. If either marginal is the same in both components, the independence test
instead vanishes everywhere on the line. The identities hold on affine extensions of the probability
model and require no exclusive output label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.1–3.5.2, pairwise independence, pp. 62–64; §6.1.2, mixtures of sources, pp. 173–174. Vadhan
treats independent random variables and mixtures. The quadratic line test and the oriented
two-population inverse are proved here. -/
theorem identify (a b c d s t : ℝ) (st : s < t) :
    let P := mix a b c d s; let Q := mix a b c d t
    let X := fun u : ℝ ↦ P.1+u*(Q.1-P.1); let Y := fun u : ℝ ↦ P.2.1+u*(Q.2.1-P.2.1)
    let J := fun u : ℝ ↦ P.2.2+u*(Q.2.2-P.2.2); let D := fun u ↦ J u-X u*Y u
    let L := -s/(t-s); let H := (1-s)/(t-s)
    (∀ u,D u=(s+u*(t-s))*(1-(s+u*(t-s)))*(a-c)*(b-d)) ∧
      ((a=c ∨ b=d) → ∀ u,D u=0) ∧ ((a≠c ∧ b≠d) →
        (∀ u,D u=0 ↔ u=L ∨ u=H) ∧ (X L,Y L,X H,Y H)=(a,b,c,d) ∧
        ∀ A B C E m n : ℝ,m < n → mix A B C E m=P → mix A B C E n=Q →
          (A,B,C,E,m,n)=(a,b,c,d,s,t)) := by
  intro P Q X Y J D L H; have den := (sub_pos.mpr st).ne'
  have defect u : D u=(s+u*(t-s))*(1-(s+u*(t-s)))*(a-c)*(b-d) := by dsimp [D,J,X,Y,P,Q,mix]; ring
  refine ⟨defect,?_,?_⟩
  · rintro (rfl|rfl) u <;> simp [defect]
  · rintro ⟨ac,bd⟩; have roots u : D u=0 ↔ u=L ∨ u=H := by
      rw [defect]; simp only [mul_eq_zero,sub_ne_zero.mpr ac,sub_ne_zero.mpr bd,or_false]
      dsimp [L,H]; rw [eq_div_iff den,eq_div_iff den]
      constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
    have ends : (X L,Y L,X H,Y H)=(a,b,c,d) := by
      dsimp [X,Y,L,H,P,Q,mix]; ext <;> field_simp [den] <;> ring
    refine ⟨roots,ends,?_⟩; intro A B C E m n mn one two
    let l := -m/(n-m); let h := (1-m)/(n-m); have nd := (sub_pos.mpr mn).ne'
    have comp u : (X u,Y u,J u)=mix A B C E (m+u*(n-m)) := by
      dsimp only [X,Y,J]; rw [← one,← two]; dsimp [mix]; ext <;> ring
    have z1 : m+l*(n-m)=0 := by dsimp [l]; field_simp [nd]; ring
    have z2 : m+h*(n-m)=1 := by dsimp [h]; field_simp [nd]; ring
    have low := comp l; have high := comp h; rw [z1] at low; rw [z2] at high
    have el : (X l,Y l,J l)=(A,B,A*B) := by simpa [mix] using low
    have eh : (X h,Y h,J h)=(C,E,C*E) := by simpa [mix] using high
    have rl : D l=0 := by
      dsimp [D]; simp only [Prod.mk.injEq] at el; rw [el.1,el.2.1,el.2.2,sub_self]
    have rh : D h=0 := by
      dsimp [D]; simp only [Prod.mk.injEq] at eh; rw [eh.1,eh.2.1,eh.2.2,sub_self]
    have lh : l < h := (div_lt_div_iff_of_pos_right (sub_pos.mpr mn)).mpr (by linarith)
    have order : L < H := (div_lt_div_iff_of_pos_right (sub_pos.mpr st)).mpr (by linarith)
    have pair : l=L ∧ h=H := by
      rcases (roots _).mp rl with e|e <;> rcases (roots _).mp rh with f|f <;>
        constructor <;> linarith only [e,f,lh,order]
    rw [pair.1] at el z1; rw [pair.2] at eh z2
    have scale : n-m=t-s := by
      have e1 : L*(t-s)= -s := div_mul_cancel₀ _ den
      have e2 : H*(t-s)=1-s := div_mul_cancel₀ _ den
      have z : (H-L)*((n-m)-(t-s))=0 := by linarith only [z1,z2,e1,e2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr order).ne')
    simp only [Prod.mk.injEq] at el eh ends ⊢
    have es : L*(t-s)= -s := div_mul_cancel₀ _ den
    have em : m=s := by rw [scale] at z1; linarith only [z1,es]
    exact ⟨el.1.symm.trans ends.1,el.2.1.symm.trans ends.2.1,eh.1.symm.trans ends.2.2.1,
      eh.2.1.symm.trans ends.2.2.2,em,by linarith only [scale,em]⟩

end MathlibExt.Probability.TwoPopulationProductEndpointTest
