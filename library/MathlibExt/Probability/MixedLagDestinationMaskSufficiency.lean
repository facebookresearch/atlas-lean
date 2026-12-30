/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Destination masks under arbitrary mode schedules

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan describes walks by stochastic transitions. These
experiments retain only the final state through an unknown destination mask, with prescribed modes
along the walk.
-/

@[expose] public section
namespace MathlibExt.Probability.MixedLagDestinationMaskSufficiency
open Finset Matrix
variable {I M : Type*} [Fintype I] [DecidableEq I]

/-- **Detected endpoint table after a nonempty schedule of walk modes.**
The one-step observed table on the finite state set for mode $m$ is $A_m$. An entry in column
$j$ has already been multiplied by the probability of recording $j$. Its reciprocal $d_j$ must
therefore be restored at every interior tick, but not at the last observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan uses a walk matrix to propagate a distribution. The
common terminal detector and mode schedule used here are a separate observation model. -/
def report (A : M → Matrix I I ℝ) (d : I → ℝ) (m : M) : List M → Matrix I I ℝ
  | [] => A m
  | n::w => A m * diagonal d * report A d n w

private theorem factor (A : M → Matrix I I ℝ) (d : I → ℝ) (m : M) (w : List M) :
    ∃ K : Matrix I I ℝ, report A d m w = A m * K := by
  cases w with
  | nil => exact ⟨1,by simp [report]⟩
  | cons n w => exact ⟨diagonal d * report A d n w,Matrix.mul_assoc ..⟩

private theorem extend (A : M → Matrix I I ℝ) (d D : I → ℝ) (m n : M) (w : List M)
    (pair : A m * diagonal d * A n = A m * diagonal D * A n)
    (tail : report A d n w = report A D n w) :
    report A d m (n::w)=report A D m (n::w) := by
  obtain ⟨K,h⟩ := factor A d n w
  simp only [report,←tail,h,←Matrix.mul_assoc,pair]

/-- **Row constraints and all mixed two-step sandwiches describe the complete fiber.**
On a finite state set, for a common detected table in each mode assume one reciprocal mask
restores unit row sums. A second candidate at least one everywhere is admissible and agrees on
every finite schedule exactly under the two displayed homogeneous constraints on its change. In
the four-state example each restore vector gives stochastic kernels and all pure-mode horizons
agree, but one mixed pair differs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan treats finite walks and their transitions. This
comparison allows unknown destination efficiencies, singular tables, and a prescribed sequence of
transition modes. -/
theorem fiber (A : M → Matrix I I ℝ) (d D : I → ℝ)
    (row : ∀ m i, (∑ j, A m i j * d j) = 1) :
    let admiss := fun u : I → ℝ ↦ (∀ i,1≤u i) ∧ ∀ m i,(∑ j,A m i j*u j)=1
    ((admiss D ∧ ∀ m w,report A d m w=report A D m w) ↔
      (∀ i,1≤D i) ∧ (∀ m i,(∑ j,A m i j*(D j-d j))=0) ∧
        ∀ m n,A m*diagonal (D-d)*A n=0) ∧
      (let a : Bool → Matrix (Fin 4) (Fin 4) ℝ := fun b i j ↦ if b then
          (if j=(if i=0 then 2 else 3) then 1 else 0) else (if j.val<2 then 1/4 else 0)
       let u : Fin 4 → ℝ := ![2,2,1,1]; let v : Fin 4 → ℝ := ![3,1,1,1]
       (∀ b i,(∑ j,a b i j*u j)=1 ∧ (∑ j,a b i j*v j)=1) ∧
         (∀ b n,report a u b (List.replicate n b)=report a v b (List.replicate n b)) ∧
           report a u false [true]≠report a v false [true]) := by
  classical
  intro admiss; constructor
  · have diag : diagonal (D-d)=diagonal D-diagonal d := by
      ext i j; simp [diagonal_apply]; split <;> simp_all
    have e m n : A m*diagonal (D-d)*A n=A m*diagonal D*A n-A m*diagonal d*A n := by
      rw [diag,mul_sub,sub_mul]
    constructor
    · rintro ⟨⟨pos,h⟩,obs⟩; refine ⟨pos,?_,?_⟩
      · intro m i; simp only [mul_sub,sum_sub_distrib,h,row,sub_self]
      · intro m n; rw [e,sub_eq_zero]; exact (obs m [n]).symm
    · rintro ⟨pos,h,zero⟩; constructor
      · refine ⟨pos,?_⟩; intro m i; have z := h m i
        simpa only [mul_sub,sum_sub_distrib,row,sub_eq_zero] using z
      · intro m w; induction w generalizing m with
        | nil => rfl
        | cons n w ih =>
          exact extend _ _ _ _ _ _ (sub_eq_zero.mp ((e m n).symm.trans (zero m n))).symm (ih n)
  · intro a u v; have pure b : a b*diagonal u*a b=a b*diagonal v*a b := by
      ext i j; rw [Matrix.mul_apply,Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      cases b <;> fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four,a,u,v]
    refine ⟨?_,?_,?_⟩
    · intro b i; cases b <;> fin_cases i <;> norm_num [Fin.sum_univ_four,a,u,v]
    · intro b n; induction n with
      | zero => rfl
      | succ n ih => simpa only [List.replicate_succ] using extend a u v b b _ (pure b) ih
    · intro eq; have z := congrFun (congrFun eq 0) 2
      change ((a false*diagonal u)*a true) 0 2=((a false*diagonal v)*a true) 0 2 at z
      rw [Matrix.mul_apply,Matrix.mul_apply] at z; simp_rw [Matrix.mul_diagonal] at z
      norm_num [Fin.sum_univ_four,a,u,v] at z

end MathlibExt.Probability.MixedLagDestinationMaskSufficiency
