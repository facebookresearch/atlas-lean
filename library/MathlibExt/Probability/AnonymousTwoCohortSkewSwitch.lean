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
# Anonymous cumulant changes at binary forks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional branch choices, pp. 59–60. Vadhan uses conditional scores at a binary prefix.
The two-cohort cumulant experiment and ambiguity at complementary branch probabilities are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.AnonymousTwoCohortSkewSwitch

/-- **Changes in the first three cumulants across two binary fork laws.** The
branch values differ by $x$; the two visit probabilities are $p<q$. A common
site offset and additive noise with finite third absolute moment, independent of the fork and of
the same law in both cohorts, disappear in the subtraction. The triple keeps its internal sign
alignment even when its entire direction is subsequently erased.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional branch choices, pp. 59–60. Vadhan conditions on binary branch choices. These
anonymous contrasts between two cohort laws are defined here. -/
def shift (p q x : ℝ) :=
  ((q-p)*x,(q*(1-q)-p*(1-p))*x^2,
    (q*(1-q)*(1-2*q)-p*(1-p)*(1-2*p))*x^3)

private def blind (a b : ℝ × ℝ × ℝ) := a=b ∨ a= -b

private theorem form (p q x : ℝ) : shift p q x=
    ((q-p)*x,(q-p)*(1-p-q)*x^2,(q-p)*(3*(1-p-q)^2+(q-p)^2-1)*x^3/2) := by
  dsimp [shift]; congr 1; ring

private theorem gap (p q P Q x y : ℝ) (pq : p < q) (PQ : P < Q) (nx : x ≠ 0)
    (obs : blind (shift p q x) (shift P Q y)) : q-p=Q-P := by
  let inv := fun (z : ℝ × ℝ × ℝ) ↦ 1+3*(z.2.1/z.1^2)^2-2*(z.2.2/z.1^3)
  have value (a b t : ℝ) (ab : a < b) (nz : t≠0) : inv (shift a b t)=1/(b-a)^2 := by
    dsimp only [inv]; rw [form]; dsimp only; field_simp [(sub_pos.mpr ab).ne',nz]; ring
  have ny : y≠0 := by
    intro e; rcases obs with h|h <;> have z := congrArg Prod.fst h <;>
      simp [e,shift] at z <;> exact (z.elim (sub_pos.mpr pq).ne' nx)
  have equal : inv (shift p q x)=inv (shift P Q y) := by
    rcases obs with h|h
    · rw [h]
    · rw [h]; dsimp [inv]; ring
  rw [value _ _ _ pq nx,value _ _ _ PQ ny] at equal
  field_simp [(sub_pos.mpr pq).ne',(sub_pos.mpr PQ).ne'] at equal
  exact (pow_left_inj₀ (sub_pos.mpr pq).le (sub_pos.mpr PQ).le (by decide : 2≠0)).mp equal.symm

/-- **Unrecorded cohort directions leave local signs free only at complementary biases.**
At least one site has nonzero score difference. The two probabilities are ordered
in both models. Equality of unoriented triples identifies the probability gap.
Away from a complementary pair, either every score difference agrees, or they
all reverse and the probability pair is reflected. At a complementary pair the
probabilities themselves agree, but the sign of each site's difference is free.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional branch choices, pp. 59–60. Vadhan's conditional branch scores motivate these
changes of binary-fork observations. The anonymous two-cohort ambiguity and its symmetry boundary
are derived here. -/
theorem identify {I : Type*} (p q P Q : ℝ) (x y : I → ℝ) (o : I) (live : x o ≠ 0)
    (ordered : p < q ∧ P < Q) :
    (∀ i,shift p q (x i)=shift P Q (y i) ∨ shift p q (x i)= -shift P Q (y i)) ↔
      (p=P ∧ q=Q ∧ x=y) ∨ (P=1-q ∧ Q=1-p ∧ ∀ i,y i= -x i) ∨
      (p=P ∧ q=Q ∧ p+q=1 ∧ ∀ i,y i=x i ∨ y i= -x i) := by
  constructor
  · intro obs; have g := gap _ _ _ _ _ _ ordered.1 ordered.2 live (obs o)
    have nz := (sub_pos.mpr ordered.1).ne'
    have casesAt i : (y i=x i ∧ (x i=0 ∨ p+q=P+Q)) ∨
        (y i= -x i ∧ (x i=0 ∨ p+q+P+Q=2)) := by
      rcases obs i with h|h <;> rw [form,form,←g] at h
      · have a := mul_left_cancel₀ nz (congrArg Prod.fst h)
        refine .inl ⟨a.symm,?_⟩; by_cases z : x i=0
        · exact .inl z
        · right; have v := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.1) h; dsimp only at v; rw [←a] at v
          apply mul_left_cancel₀ (mul_ne_zero nz (pow_ne_zero 2 z)); linear_combination -v
      · have a := congrArg Prod.fst h; have b : y i= -x i := by
          apply mul_left_cancel₀ nz; change (q-p)*x i= -((q-p)*y i) at a; linear_combination a
        refine .inr ⟨b,?_⟩; by_cases z : x i=0
        · exact .inl z
        · right; have v := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.1) h
          change (q-p)*(1-p-q)*(x i)^2= -((q-p)*(1-P-Q)*(y i)^2) at v
          rw [b] at v
          apply mul_left_cancel₀ (mul_ne_zero nz (pow_ne_zero 2 z)); linear_combination -v
    have anchor := casesAt o; rcases anchor with ⟨_,s⟩|⟨_,s⟩ <;> have ss := s.resolve_left live
    · have pp : p=P := by linarith only [ss,g]
      have qq : q=Q := by linarith only [ss,g]
      by_cases mid : p+q=1
      · exact .inr (.inr ⟨pp,qq,mid,fun i ↦ (casesAt i).imp And.left And.left⟩)
      · refine .inl ⟨pp,qq,?_⟩; funext i; rcases casesAt i with h|⟨e,z|z⟩
        · exact h.1.symm
        · linarith only [e,z]
        · exact (mid (by linarith only [z,ss])).elim
    · have pp : P=1-q := by linarith only [ss,g]
      have qq : Q=1-p := by linarith only [ss,g]
      by_cases mid : p+q=1
      · exact .inr (.inr ⟨by linarith only [pp,mid],by linarith only [qq,mid],mid,
          fun i ↦ (casesAt i).imp And.left And.left⟩)
      · refine .inr (.inl ⟨pp,qq,?_⟩); intro i; rcases casesAt i with ⟨e,z|z⟩|h
        · linarith only [e,z]
        · exact (mid (by linarith only [z,ss])).elim
        · exact h.1
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,m,h⟩) i
    · exact .inl rfl
    · right; rw [h,form,form]; ext <;> dsimp <;> ring
    · rcases h i with a|a
      · left; rw [a]
      · right; rw [a,form,form,show 1-p-q=0 by linarith only [m]]; ext <;> dsimp <;> ring

end MathlibExt.Probability.AnonymousTwoCohortSkewSwitch
