/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Interior sign-crossing loss in midpoint threshold surveys

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite laws through event
probabilities. The sign-crossing penalty for a weighted ordered survey is local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.RankedMidpointSeparationBudget
open Finset

private def pre {n : ℕ} (d : Fin n → ℝ) (k : ℕ) := ∑ i, if i.val<k then d i else 0

/-- **Twice the cumulative discrepancy halfway through a ranked label.**
Order the labels of two equal-mass laws. Let $d_i$ be their mass difference at rank $i$.
A fractional threshold accepts earlier labels and accepts the current label with chance
one half. The reported quantity is twice the resulting signed difference.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical difference with event
probabilities. This half-label threshold survey is defined here. -/
def midpoint {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :=
  2*(∑ j : Fin n, if j.val < i.val then d j else 0)+d i

private def signAt {n : ℕ} (k : ℕ) (i j : Fin n) : ℝ :=
  (if i < j then 1 else if j < i then -1 else 0) - (if i.val<k then 2 else 0) +
  (if j.val<k then 2 else 0)

private theorem scale {n : ℕ} (d : Fin n → ℝ) (bal : ∑ i, d i = 0) (k : ℕ) (j : Fin n) :
    ∑ i, signAt k i j*d i = midpoint d j - 2*pre d k := by
  have cell (i : Fin n) : signAt k i j*d i = (2*(if i.val < j.val then d i else 0) +
      (if j=i then d j else 0) - d i) - 2*(if i.val<k then d i else 0) +
      (if j.val<k then 2 else 0)*d i := by
    dsimp [signAt]; rcases lt_trichotomy i j with e|e|e
    · simp [e,e.ne.symm,show i.val < j.val from e]; split_ifs <;> ring
    · subst i; simp
    · simp [e,e.not_gt,e.ne,show ¬ i.val < j.val from e.not_gt]; split_ifs <;> ring
  simp only [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,bal,mul_zero,add_zero,sub_zero]
  simp [midpoint,pre]

/-- **A survey crossing its zero level loses a quantified part of the pair budget.**
Rank finitely many labels of two equal-mass laws, with signed differences $d_i$ and
positive read weights $w_i$. Let $x_i$ be twice the midpoint probability difference.
Choose two prefix cuts of doubled heights $l<0<h$ bracketing every $x_i$. Write $G$
for the sum of $|d_i w_j-d_j w_i|$ over ordered pairs. After charging twice each
weighted absolute reading against $G$, the unspent budget times $h-l$ is at least
four times the smaller of $-l,h$ times the weighted sum of the midpoint distances
to the nearer bracket. Unlike a signed ranking score, the statistic takes an absolute
value separately at every midpoint. The two bracketing heights must be actual cut values.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical difference through event
masses. The loss from an interior zero crossing in a weighted survey is proved here. -/
theorem budget {n : ℕ} (d w : Fin n → ℝ) (bal : ∑ i, d i = 0) (pos : ∀ i, 0 < w i)
    (L H : ℕ) :
    let l := 2*(∑ i : Fin n, if i.val < L then d i else 0)
    let h := 2*(∑ i : Fin n, if i.val < H then d i else 0)
    let G := ∑ j,∑ i,|d i*w j-d j*w i|; let x := midpoint d
    l<0 → 0<h → (∀ i,l≤x i ∧ x i≤h) →
      4*min (-l) h*(∑ i,w i*min (x i-l) (h-x i)) ≤
        (h-l)*(G-2*(∑ i,w i*|x i|)) := by
  classical
  intro l h G x lm hm box
  let D := fun i j ↦ d i*w j-d j*w i
  let signed := fun k ↦ ∑ j,w j*(midpoint d j-2*pre d k)
  have odd (k : ℕ) (i j : Fin n) : signAt k i j = -signAt k j i := by
    dsimp [signAt]; split_ifs <;> ring <;> omega
  have unit (k : ℕ) (i j : Fin n) : |signAt k i j|≤1 := by
    dsimp [signAt]; split_ifs <;> norm_num <;> omega
  have refl (k) : 2*signed k = ∑ j,∑ i,signAt k i j*D i j := by
    have form : signed k = ∑ j,∑ i,signAt k i j*d i*w j := by
      dsimp only [signed]; apply sum_congr rfl; intro j _; rw [← scale d bal,← sum_mul]; ring
    have swap : (∑ j,∑ i,signAt k i j*d j*w i) = -signed k := by
      rw [sum_comm,form,← sum_neg_distrib]; apply sum_congr rfl; intro i _
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; rw [odd k j i]; ring
    simp only [D,mul_sub,sum_sub_distrib,← mul_assoc]; linarith only [form,swap]
  have lim (k) : |2*signed k| ≤ G := by
    rw [refl]; calc
      _ ≤ ∑ j,|∑ i,signAt k i j*D i j| := abs_sum_le_sum_abs ..
      _ ≤ ∑ j,∑ i,|signAt k i j*D i j| := sum_le_sum (fun _ _ ↦ abs_sum_le_sum_abs ..)
      _ ≤ G := by
        apply sum_le_sum
        intro j _
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (unit k i j)
  let z := min (-l) h
  let R := fun i ↦ min (x i-l) (h-x i)
  have pay (i) : (h-l)*|x i|+2*z*R i ≤ h*(x i-l)+(-l)*(h-x i) := by
    have zero : 0≤z := le_min (by linarith) hm.le
    have a := (box i).1; have b := (box i).2
    rcases le_total 0 (x i) with e|e
    · rw [abs_of_nonneg e]
      have f := mul_le_mul (show z ≤ -l from min_le_left ..) (show R i ≤ h-x i from min_le_right ..)
        (le_min (sub_nonneg.mpr a) (sub_nonneg.mpr b)) (by linarith : 0 ≤ -l)
      nlinarith only [f]
    · rw [abs_of_nonpos e]
      have f := mul_le_mul (show z ≤ h from min_le_right ..) (show R i ≤ x i-l from min_le_left ..)
        (le_min (sub_nonneg.mpr a) (sub_nonneg.mpr b)) hm.le
      nlinarith only [f]
  have algebra (i) := mul_le_mul_of_nonneg_left (pay i) (pos i).le
  have clean (i) : (h-l)*(w i*|x i|)+2*z*(w i*R i) ≤
      h*(w i*(x i-l))+(-l)*(w i*(h-x i)) := by linarith only [algebra i]
  have acc := sum_le_sum (s := univ) (fun i _ ↦ clean i)
  simp only [sum_add_distrib,←mul_sum] at acc
  have lower : (∑ i,w i*(x i-l))=signed L := rfl
  have upper : (∑ i,w i*(h-x i))= -signed H := by
    dsimp only [signed]; rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _
    change w i*(2*pre d H-midpoint d i)=_; ring
  rw [lower,upper] at acc
  have bl := (abs_le.mp (lim L)).2; have bh := (abs_le.mp (lim H)).1
  change 4*z*(∑ i,w i*R i)≤_
  linarith only [acc,mul_le_mul_of_nonneg_left bl hm.le,
    mul_le_mul_of_nonneg_left bh (neg_nonneg.mpr lm.le)]

end MathlibExt.InformationTheory.RankedMidpointSeparationBudget
