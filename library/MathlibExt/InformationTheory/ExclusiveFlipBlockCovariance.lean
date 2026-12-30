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
# Exclusive block perturbations of symbol readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of differing symbols.
The exclusive block perturbation and its unknown-amplitude covariance inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ExclusiveFlipBlockCovariance

/-- **Covariance of gain-weighted indicators for an exclusive symbol-block activation.**
Site $i$ has a block label $h_i$ and a signed nonzero response $s_i$. Activating
one random block gives site response $s_i$ precisely when its block was selected.
The named-site probability $p_i$ is constant within a block. A covariance table is
unchanged by a simultaneous reversal of the signs of all sensor responses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures relative distance by the fraction of disagreeing
coordinates. The exclusive block perturbation and its covariance data are defined here. -/
def cov {I A : Type*} [DecidableEq A] (h : I → A) (p s : I → ℝ) (i j : I) :=
  s i*s j*((if h i=h j then p i else 0)-p i*p j)

private theorem classify {I A : Type*} [DecidableEq A] (h : I → A) (p s : I → ℝ)
    (nn : ∀ i, 0 < p i ∧ s i ≠ 0) (same : ∀ i j, h i = h j → p i = p j)
    (sep : ∀ i j, h i ≠ h j → p i + p j < 1) (i j : I) :
    (cov h p s i j)^2=cov h p s i i*cov h p s j j ↔ h i=h j := by
  by_cases e : h i=h j
  · simp only [e,iff_true]; dsimp [cov]; rw [same i j e]; simp [e]; ring
  · simp only [e,iff_false]; dsimp [cov]; simp only [e,ite_false,ite_true,zero_sub]
    have pos := mul_pos (mul_pos (sq_pos_of_ne_zero (nn i).2) (sq_pos_of_ne_zero (nn j).2))
      (mul_pos (mul_pos (nn i).1 (nn j).1) (sub_pos.mpr (sep i j e)))
    intro z; nlinarith only [z,pos]

/-- **Three occupied flip blocks recover probabilities and signed gains from covariance.**
Assume positive site probabilities constant on each block, nonzero signed gains,
and pairwise probability sums below one across different blocks in both candidate
models. Every site has witnesses in two further distinct reference blocks. The full
covariance table forces the same partition, the same site probabilities, and equal
gains up to global sign. With only two complementary blocks the two displayed
parameter settings instead give exactly equal tables and different probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts discrepancies by coordinate. The unknown-scale,
exclusive-block inverse and its two-block obstruction are derived here. -/
theorem identify {I A B : Type*} [DecidableEq A] [DecidableEq B] (h : I → A) (g : I → B)
    (p q s t : I → ℝ) (nn : ∀ i, (0 < p i ∧ s i ≠ 0) ∧ (0 < q i ∧ t i ≠ 0))
    (same : ∀ i j, (h i = h j → p i = p j) ∧ (g i = g j → q i = q j))
    (sep : ∀ i j, (h i ≠ h j → p i + p j < 1) ∧ (g i ≠ g j → q i + q j < 1))
    (o : I) (three : ∀ i, ∃ j k, h i ≠ h j ∧ h i ≠ h k ∧ h j ≠ h k) :
    ((∀ i j,cov h p s i j=cov g q t i j) ↔ (∀ i j,h i=h j ↔ g i=g j) ∧ p=q ∧
        (s=t ∨ ∀ i,s i= -t i)) ∧
      (let P := fun i : Bool ↦ if i then (1/5:ℝ) else 4/5
       let Q := fun i : Bool ↦ if i then (1/2:ℝ) else 1/2
       ∀ i j,cov id P (fun _ ↦ 5) i j=cov id Q (fun _ ↦ 4) i j) := by
  classical
  constructor
  · constructor
    · intro obs
      have parts i j := (classify h p s (fun i ↦ (nn i).1) (fun i j ↦ (same i j).1)
        (fun i j ↦ (sep i j).1) i j).symm.trans (by
          simp only [obs]; exact classify g q t (fun i ↦ (nn i).2) (fun i j ↦ (same i j).2)
            (fun i j ↦ (sep i j).2) i j)
      let x := fun i ↦ s i*p i; let y := fun i ↦ t i*q i
      have px i : x i≠0 := mul_ne_zero (nn i).1.2 (nn i).1.1.ne'
      have py i : y i≠0 := mul_ne_zero (nn i).2.2 (nn i).2.1.ne'
      have pair i j (e : h i≠h j) : x i*x j=y i*y j := by
        have z := obs i j
        dsimp only [cov] at z
        rw [ite_eq_right e,ite_eq_right (mt (parts i j).mpr e)] at z
        dsimp only [x,y]; linear_combination -z
      have square i : (x i)^2=(y i)^2 := by
        obtain ⟨j,k,a,b,c⟩ := three i; apply mul_right_cancel₀ (mul_ne_zero (px j) (px k))
        calc (x i)^2*(x j*x k)=(x i*x j)*(x i*x k) := by ring
             _=(y i*y j)*(y i*y k) := by rw [pair i j a,pair i k b]
             _=(y i)^2*(x j*x k) := by rw [pair j k c]; ring
      have prob : p=q := by
        funext i; have z := obs i i; simp only [cov,ite_true] at z
        have sq := square i; dsimp only [x,y] at sq
        have a : (s i)^2*p i=(t i)^2*q i := by linear_combination z+sq
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (nn i).1.2) (nn i).1.1.ne')
        linear_combination sq-q i*a
      subst q; have gains i j : s i*s j=t i*t j := by
        have v := obs i j; dsimp only [cov] at v; by_cases e : h i=h j
        · rw [ite_eq_left e,ite_eq_left ((parts i j).mp e)] at v; obtain ⟨k,_,ne,_,_⟩ := three j
          have pos := (nn k).1.1; have small := (sep j k).1 ne
          apply mul_right_cancel₀ _ v
          have pp := (nn i).1.1
          nlinarith only [mul_pos pp (show 0<1-p j by linarith)]
        · rw [ite_eq_right e,ite_eq_right (mt (parts i j).mpr e)] at v
          exact mul_right_cancel₀ (by have pos := mul_pos (nn i).1.1 (nn j).1.1; linarith) v
      refine ⟨parts,rfl,?_⟩
      have sq : s o^2=t o^2 := by simpa only [sq] using gains o o
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
      · left
        funext i
        apply mul_left_cancel₀ (nn o).2.2
        rw [←e]
        exact (gains o i).trans (by rw [e])
      · right
        intro i
        apply mul_left_cancel₀ (nn o).1.2
        have z := gains o i
        rw [e] at z ⊢
        linarith only [z]
    · rintro ⟨part,rfl,eq|eq⟩ i j
      · subst t; simp only [cov,←part i j]
      · simp only [cov,←part i j,eq i,eq j,neg_mul_neg]
  · intro P Q i j; cases i <;> cases j <;> norm_num [cov,P,Q]

end MathlibExt.InformationTheory.ExclusiveFlipBlockCovariance
