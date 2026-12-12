/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Feedback from changing one walk transition row

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition rows and random walks, pp. 35–37. Vadhan introduces walk transitions and
hitting times. The one-row reward response and resonant classification for a supplied inverse are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleRowPassageRewardFeedback
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **An outgoing-row change applied to a continuation value.** At the modified state,
add the scalar product of the signed change of transition weights with the continuation vector;
other states receive no correction. Missing transition mass has zero continuation reward.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition rows and random walks, pp. 35–37. Vadhan uses finite transition rows to evolve
a walk. This correction permits a different row at one specified state. -/
noncomputable def feedback (s : I) (u h : I → ℝ) : I → ℝ :=
  fun i ↦ if i = s then ∑ j, u j * h j else 0

/-- **Passage-reward response to one changed row.** Assume a two-sided inverse $G$ for the
old reward-balance matrix. Write $h=Gr$ for the old potential, $v=Ge_s$ for the occupation column
of the modified state, $a=u\cdot h$ and $b=u\cdot v$. With an arbitrary signed row increment $u$,
every solution of the new balance equation lies on the line through $h$ in the direction $v$. Off
resonance, $b\ne1$, the solution is unique. At resonance, $b=1$, a solution exists exactly when
$a=0$, and then the solutions are the distinct vectors $h+tv$ for all real $t$. This is a
balance-equation statement, not an assumption that the modified walk is transient.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition rows and random walks, pp. 35–37. Vadhan treats finite transition matrices and
hitting times. The feedback formula and the singular compatibility alternative are proved here.
-/
theorem response (P G : Matrix I I ℝ) (left : G * (1 - P) = 1) (right : (1 - P) * G = 1)
    (s : I) (u r : I → ℝ) :
    let M := 1-P; let h := G *ᵥ r; let e : I → ℝ := Pi.single s 1; let v := G *ᵥ e
    let dot := fun x : I → ℝ ↦ ∑ i,u i*x i; let a := dot h; let b := dot v
    let line := fun t : ℝ ↦ h+t • v; let fit := fun x ↦ M *ᵥ x=r+feedback s u x
    (∀ x,fit x ↔ ∃ t,x=line t ∧ (1-b)*t=a) ∧ Function.Injective line ∧
      (b≠1 → ∀ x,fit x ↔ x=line (a/(1-b))) ∧
      (b=1 → ((∃ x,fit x) ↔ a=0) ∧ (a=0 → ∀ t,fit (line t))) := by
  intro M h e v dot a b line fit
  have base : M *ᵥ h=r := by dsimp [M,h]; rw [mulVec_mulVec,right,one_mulVec]
  have col : M *ᵥ v=e := by dsimp [M,v]; rw [mulVec_mulVec,right,one_mulVec]
  have fb x : feedback s u x=dot x • e := by
    funext i; by_cases eq : i=s <;> simp [feedback,e,dot,eq]
  have atLine t : dot (line t)=a+t*b := by
    change (∑ i,u i*(h i+t*v i))=_; simp_rw [mul_add,sum_add_distrib]
    congr 1; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  have evalLine t : M *ᵥ line t=r+t • e := by rw [mulVec_add,mulVec_smul,base,col]
  have inj : Function.Injective line := by
    intro t w eq; have same := congrFun (congrArg (M *ᵥ ·) eq) s
    rw [evalLine,evalLine] at same; simpa [e] using same
  have main x : fit x ↔ ∃ t,x=line t ∧ (1-b)*t=a := by
    constructor
    · intro hx; change M *ᵥ x=_ at hx; rw [fb] at hx
      have eq := congrArg (G *ᵥ ·) hx
      rw [mulVec_mulVec,left,one_mulVec,mulVec_add,mulVec_smul] at eq
      change x=line (dot x) at eq; refine ⟨_,eq,?_⟩
      have scalar := congrArg dot eq; rw [atLine] at scalar; linarith only [scalar]
    · rintro ⟨t,rfl,eq⟩; change M *ᵥ line t=_; rw [evalLine,fb,atLine]
      rw [show a+t*b=t by linarith only [eq]]
  refine ⟨main,inj,?_,?_⟩
  · intro ne x; rw [main]; constructor
    · rintro ⟨t,rfl,eq⟩
      rw [show t=a/(1-b) from (eq_div_iff (sub_ne_zero.mpr ne.symm)).mpr
        (by linarith only [eq])]
    · intro eq; exact ⟨_,eq,by field_simp [sub_ne_zero.mpr ne.symm]⟩
  · intro eq; have all (t : ℝ) : (1-b)*t=0 := by simp [eq]
    refine ⟨⟨fun ⟨x,fx⟩ ↦ by obtain ⟨t,_,et⟩ := (main _).mp fx; exact et.symm.trans (all t),
      fun z ↦ ⟨_,(main _).mpr ⟨0,rfl,(all 0).trans z.symm⟩⟩⟩,?_⟩
    intro z t; exact (main _).mpr ⟨t,rfl,(all t).trans z.symm⟩

end MathlibExt.Probability.SingleRowPassageRewardFeedback
