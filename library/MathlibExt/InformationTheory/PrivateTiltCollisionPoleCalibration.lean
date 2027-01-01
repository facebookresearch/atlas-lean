/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Private calibration of single-label collision tilts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan measures coincidences of independent draws. Here the
sample law is tilted at one label and both the tilt strength and reported collision units are
unknown for each label.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrivateTiltCollisionPoleCalibration
open Finset

/-- **Private detector reading when the mass of a single bucket is tilted.** Its
reference probability is $p$ and the reference total collision is $q$. Multiply
the mass at that bucket by $1+ht$ and renormalize. The scalar collision detector
has its own gain $g$ and additive background $f$. At each label the tilt speed
$h$ and detector gain $g$ are strictly positive; compare the same five doses
$t=0,1,2,3,4$. In the quotient below the tilt has effective speed $k=hp$. The
displayed form separates the constant, simple- and double-pole terms while
remaining defined at every nonnegative test dose.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan analyzes collisions of independent draws. The
detector and dosing axes for individual bucket tilts are defined here. -/
noncomputable def meter (q p h g f t : ℝ) :=
  let z := 1+h*p*t
  ((f+g)*z^2+(-2*g*(1-p))*z+g*(1-2*p+q))/z^2

private def num (a b c k t : ℝ) := a*(1+k*t)^2+b*(1+k*t)+c

private theorem shape (a b c k A B C K : ℝ) (pk : 0 < k) (pK : 0 < K) (pc : c ≠ 0)
    (obs : ∀ t ∈ [(0 : ℝ), 1, 2, 3, 4],
      num a b c k t / (1 + k * t) ^ 2 = num A B C K t / (1 + K * t) ^ 2) :
    k=K ∧ a=A ∧ b=B ∧ c=C := by
  let E := fun t ↦ num a b c k t*(1+K*t)^2-num A B C K t*(1+k*t)^2
  have z t (m : t∈[(0:ℝ),1,2,3,4]) : E t=0 := by
    have nn : 0≤t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with h|h|h|h|h <;> linarith
    exact sub_eq_zero.mpr ((div_eq_div_iff (by positivity) (by positivity)).mp (obs t m))
  have u := z 0 (by simp); have v := z 1 (by simp); have w := z 2 (by simp)
  have x := z 3 (by simp); have y := z 4 (by simp)
  have all t : E t=0 := by
    dsimp only [E,num] at u v w x y ⊢
    linear_combination (t-1)*(t-2)*(t-3)*(t-4)/24*u - t*(t-2)*(t-3)*(t-4)/6*v +
      t*(t-1)*(t-3)*(t-4)/4*w - t*(t-1)*(t-2)*(t-4)/6*x + t*(t-1)*(t-2)*(t-3)/24*y
  have pole := all (-1/k); dsimp only [E,num] at pole
  have atK : 1+k*(-1/k)=0 := by field_simp; ring
  rw [atK] at pole; norm_num at pole; have eq : K=k := by
    have l : 1+K*(-1/k)=0 := by rcases pole with h|h <;> grind
    field_simp at l; linarith only [l]
  subst K
  have coeff t (m : t∈[(0:ℝ),1,2,3,4]) (nn : 0≤t) : num a b c k t=num A B C k t :=
    (div_left_inj₀ (by positivity : (1+k*t)^2≠0)).mp (obs t m)
  have q := coeff 0 (by simp) le_rfl; have r := coeff 1 (by simp) (by norm_num)
  have s := coeff 2 (by simp) (by norm_num); dsimp only [num] at q r s
  have e : a=A := by apply mul_right_cancel₀ (pow_ne_zero 2 pk.ne'); linear_combination (s-2*r+q)/2
  subst A; have h : b=B := by apply mul_right_cancel₀ pk.ne'; linear_combination r-q
  subst B; exact ⟨rfl,rfl,rfl,by linear_combination q⟩

/-- **Five common doses identify every private dial, gain and offset.** Compare
positive normalized label laws with all probabilities below one. At each label
the tilt speed $h$ and detector gain $g$ are strictly positive; compare the same
five doses $t=0,1,2,3,4$. The common collision baseline is not measured, and
detector units need not agree even between two labels on the same device. These
five doses at each label suffice to identify both the source and all its private
calibration parameters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan relates squared probability mass to collision. The
five-dose identification with per-label unknown affine detectors and tilt speeds is derived here.
-/
theorem recover {I : Type*} [Fintype I] (o : I) (p P h H g G f F : I → ℝ)
    (box : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ P i ∈ Set.Ioo (0 : ℝ) 1)
    (gain : ∀ i, 0 < h i ∧ 0 < H i ∧ 0 < g i ∧ 0 < G i)
    (unit : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1) :
    let q := ∑ i,(p i)^2; let Q := ∑ i,(P i)^2
    (∀ i,∀ t∈[(0:ℝ),1,2,3,4],meter q (p i) (h i) (g i) (f i) t=meter Q (P i) (H i) (G i) (F i) t) ↔
      p=P ∧ h=H ∧ g=G ∧ f=F := by
  classical
  intro q Q; constructor
  · intro obs
    have lq : q<1 := unit.1 ▸ sum_lt_sum (fun i _ ↦ by
        nlinarith only [mul_nonneg (box i).1.1.le (sub_nonneg.mpr (box i).1.2.le)])
      ⟨o,mem_univ _,by nlinarith only [mul_pos (box o).1.1 (sub_pos.mpr (box o).1.2)]⟩
    have eq i := shape (f i+g i) (-2*g i*(1-p i)) (g i*(1-2*p i+q)) (h i*p i)
      (F i+G i) (-2*G i*(1-P i)) (G i*(1-2*P i+Q)) (H i*P i) (mul_pos (gain i).1 (box i).1.1)
      (mul_pos (gain i).2.1 (box i).2.1) (show g i*(1-2*p i+q)≠0 by
        have le : (p i)^2≤q := single_le_sum (fun j _ ↦ sq_nonneg (p j)) (mem_univ i)
        exact (mul_pos (gain i).2.2.1 (by
          nlinarith only [le,sq_pos_of_ne_zero (sub_ne_zero.mpr (box i).1.2.ne)])).ne')
      (fun t m ↦ by simpa only [num,meter,sub_eq_add_neg,neg_mul] using obs i t m)
    have signal i : g i*(1-q)=G i*(1-Q) := by linear_combination -((eq i).2.2.1)-(eq i).2.2.2
    have ratio i : (1-p i)*(1-Q)=(1-P i)*(1-q) := by
      apply mul_left_cancel₀ (gain i).2.2.1.ne'
      linear_combination -(1-Q)/2*(eq i).2.2.1-(1-P i)*signal i
    have sum := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ ratio i)
    simp only [←sum_mul,sum_sub_distrib,unit.1,unit.2] at sum
    have big : 1<(∑ _ : I,(1:ℝ)) := by
      calc 1 = ∑ i,p i := unit.1.symm
           _ < _ := sum_lt_sum (fun i _ ↦ (box i).1.2.le) ⟨o,mem_univ _,(box o).1.2⟩
    have e : Q=q := by apply mul_left_cancel₀ (sub_pos.mpr big).ne'; linear_combination -sum
    have pEq i : p i=P i := by
      have r := ratio i; rw [e] at r
      apply mul_right_cancel₀ (sub_pos.mpr lq).ne'; linear_combination -r
    have gEq i : g i=G i := by have r := signal i; rwa [e,mul_left_inj' (sub_pos.mpr lq).ne'] at r
    refine ⟨funext pEq,funext fun i ↦ ?_,funext gEq,funext fun i ↦ ?_⟩
    · have r := (eq i).1; rw [←pEq] at r; exact mul_right_cancel₀ (box i).1.1.ne' r
    · have r := (eq i).2.1; rw [←gEq] at r; linarith only [r]
  · rintro ⟨rfl,rfl,rfl,rfl⟩; intros; rfl

end MathlibExt.InformationTheory.PrivateTiltCollisionPoleCalibration
