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
# Supplemental nominations in a bank of noisy hit tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address membership tests, p. 67. Vadhan uses address checks in hashing. The hidden
nomination laws and two noisy occupancy cohorts form a separate inverse problem.
-/

@[expose] public section
namespace MathlibExt.Probability.SupplementalNominationSensorInverse

/-- **Two mean and covariance registers for baseline and supplemental nominations.**
The first draw has masses $p_i$ and an optional second, independent draw has
effective masses $q_i$ (the remaining mass makes no nomination). A label's hit
bit is read in units of gain $g_i$ and offset $b_i$. For distinct labels the
registers are the first mean, the negative covariance, and their counterparts
after adding the second draw. Negative covariance is unchanged by centered readout noise
that is independent across labels and independent of the hit vector. The expressions also
extend to real inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address membership tests, p. 67. Vadhan checks whether an address is occupied. The two
nomination cohorts and private readout units are defined here. -/
noncomputable def readings {I : Type*} (p q g b : I → ℝ) (i j : I) :=
  let m := fun i ↦ b i+g i*p i
  let cov := g i*g j*p i*p j
  let miss := fun i ↦ (1-p i)*(1-q i)
  (m i,cov,b i+g i*(1-miss i),g i*g j*(miss i*miss j-(1-p i-p j)*(1-q i-q j)))

private theorem others {I : Type*} (a b c i : I) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    ∃ j k,i≠j ∧ j≠k ∧ i≠k := by
  by_cases l : i=a
  · exact ⟨b,c,l ▸ ab,bc,l ▸ ac⟩
  by_cases r : i=b
  · exact ⟨a,c,l,ac,r ▸ bc⟩
  exact ⟨a,b,l,ab,r⟩

/-- **Two nomination cohorts identify private gains as well as both source profiles.**
There are at least three named labels. In both fits every first-draw mass and
readout gain is positive, and all reference supplemental masses are positive.
Equality of the means and pair covariances for every distinct pair identifies
all four profiles. No gain, offset or total extra nomination rate is needed as
an input. Conversely with no supplement the gain at a label can compensate a
change in its first-draw probability, even if the first law must sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address membership tests, p. 67. Vadhan considers address occupancy. Recovery from two
cohorts with uncalibrated sensors and the zero-supplement ambiguity are proved here. -/
theorem identify {I : Type*} (a b c : I) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (p q g f P Q G F : I → ℝ) (pos : ∀ i, 0 < p i ∧ 0 < P i ∧ 0 < g i ∧ 0 < G i ∧ 0 < q i) :
    ((∀ i j,i≠j → readings p q g f i j=readings P Q G F i j) ↔
      p=P ∧ q=Q ∧ g=G ∧ f=F) ∧
    ∀ (x y : I → ℝ), (∀ i,x i≠0 ∧ y i≠0) → ∀ i j,
      readings x (fun _ ↦ 0) (fun i ↦ 1/x i) f i j=
        readings y (fun _ ↦ 0) (fun i ↦ 1/y i) f i j := by
  let u := fun i ↦ g i*p i; let U := fun i ↦ G i*P i
  let d := fun i ↦ g i*(1-p i)*q i; let D := fun i ↦ G i*(1-P i)*Q i
  have cov (p q g : I → ℝ) i j :
      (readings p q g f i j).2.2.2=g i*p i*(g j*p j)*(1-q i-q j)+
        (g i*(1-p i)*q i)*(g j*(1-p j)*q j) := by dsimp [readings]; ring
  constructor
  · refine ⟨?_,by rintro ⟨rfl,rfl,rfl,rfl⟩; simp⟩; intro h
    have pair i j (ij : i≠j) : u i*u j=U i*U j := by
      have e := congrArg (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.1) (h i j ij)
      dsimp only [readings] at e; dsimp only [u,U]; linear_combination e
    have pu i : 0<u i := mul_pos (pos i).2.2.1 (pos i).1
    have pU i : 0<U i := mul_pos (pos i).2.2.2.1 (pos i).2.1
    have eq i : u i=U i := by
      obtain ⟨j,k,ij,jk,ik⟩ := others a b c i ab bc ac
      have eqsq : (u i)^2=(U i)^2 := by
        apply mul_right_cancel₀ (mul_pos (pu j) (pu k)).ne'
        linear_combination (u i*u k)*(pair i j ij)+(U i*U j)*(pair i k ik)-(U i)^2*(pair j k jk)
      nlinarith only [eqsq,pu i,pU i]
    have mean i : f i+u i=F i+U i := by
      obtain ⟨j,_,ij,_,_⟩ := others a b c i ab bc ac; exact congrArg Prod.fst (h i j ij)
    have shift i : d i=D i := by
      obtain ⟨j,_,ij,_,_⟩ := others a b c i ab bc ac
      have e := congrArg (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.2.1) (h i j ij)
      have m := mean i
      dsimp only [readings] at e
      dsimp only [d,D,u,U] at *
      linear_combination e-m
    have sums i j (ij : i≠j) : q i+q j=Q i+Q j := by
      have e := congrArg (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.2.2) (h i j ij)
      change (readings p q g f i j).2.2.2=(readings P Q G F i j).2.2.2 at e
      have cov' : (readings P Q G F i j).2.2.2=U i*U j*(1-Q i-Q j)+D i*D j := by
        dsimp [readings,U,D]; ring
      rw [cov,cov'] at e; change u i*u j*(1-q i-q j)+d i*d j=_ at e
      rw [eq,eq,shift,shift] at e
      apply mul_left_cancel₀ (mul_pos (pU i) (pU j)).ne'
      linear_combination -e
    have qs i : q i=Q i := by
      obtain ⟨j,k,ij,jk,ik⟩ := others a b c i ab bc ac
      linarith only [sums i j ij,sums i k ik,sums j k jk]
    have gs i : g i=G i := by
      have t := shift i; have e := eq i; dsimp only [d,D] at t; rw [←qs] at t
      dsimp only [u,U] at e; apply mul_right_cancel₀ (pos i).2.2.2.2.ne'; linear_combination t+q i*e
    refine ⟨funext fun i ↦ ?_,funext qs,funext gs,funext fun i ↦ ?_⟩
    · have e := eq i
      dsimp only [u,U] at e
      rw [gs] at e
      exact mul_left_cancel₀ (pos i).2.2.2.1.ne' e
    · have e := mean i; rw [eq] at e; exact add_right_cancel e
  · intro x y nz i j
    dsimp [readings]
    ext <;> field_simp [(nz i).1,(nz j).1,(nz i).2,(nz j).2] <;> ring

end MathlibExt.Probability.SupplementalNominationSensorInverse
