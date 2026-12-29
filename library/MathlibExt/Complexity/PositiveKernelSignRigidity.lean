/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Analysis
open Finset Real

private lemma row_abs {I : Type*} [Fintype I] (z : I → ℝ) :
    |∑ i, z i| = ∑ i, |z i| ↔ (∀ i, 0 ≤ z i) ∨ (∀ i, z i ≤ 0) := by
  constructor
  · intro eq; rcases le_total 0 (∑ i, z i) with h|h
    · left; rw [abs_of_nonneg h] at eq
      have s : (∑ i, (|z i| - z i)) = 0 := by rw [sum_sub_distrib, eq, sub_self]
      intro i
      have a := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (le_abs_self _)).mp s i
        (mem_univ i)
      linarith only [a,abs_nonneg (z i)]
    · right; rw [abs_of_nonpos h] at eq
      have s : (∑ i, (|z i| + z i)) = 0 := by rw [sum_add_distrib, ← eq, neg_add_cancel]
      intro i
      have a := (sum_eq_zero_iff_of_nonneg fun j _ => by linarith only [neg_le_abs (z j)]).mp s i
        (mem_univ i)
      linarith only [a,abs_nonneg (z i)]
  · rintro (h|h)
    · simp_rw [abs_of_nonneg (h _)]; exact abs_of_nonneg (sum_nonneg fun i _ => h i)
    · simp_rw [abs_of_nonpos (h _), sum_neg_distrib]
      exact abs_of_nonpos (sum_nonpos fun i _ => h i)

/-- **Equality under a positive kernel is a rowwise sign condition.**
Let a finite matrix $K$ with at least one row have nonnegative entries and assign a positive
weight to each row. For every $q>0$, replacing a real input by its absolute value can only
increase the sum of weighted output magnitudes to power $q$. The sums agree exactly when each
row's positive entries see inputs of one weak sign. With every entry positive, equality
requires the whole input to have one weak sign, and this condition suffices.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §2.6, Exercise 2.34, p. 63, gives the pointwise inequality
$|T_\rho f|\le T_\rho|f|$ and, for $-1<\rho<1$, its equality exactly for inputs of constant
sign; Exercise 9.7, p. 271, uses it to reduce a cube-noise norm inequality to nonnegative
inputs. Arbitrary nonnegative finite kernels with positive row weights, every $q>0$, the
rowwise equality criterion and general strictly positive kernels are derived here. -/
theorem positive_kernel_sign_rigidity {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (K : J → I → ℝ) (hk : ∀ j i, 0 ≤ K j i) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (f : I → ℝ) (q : ℝ) (hq : 0 < q) :
    let mass := fun g : I → ℝ => ∑ j, w j * |∑ i, K j i * g i| ^ q
    let absf := fun i => |f i|
    mass f ≤ mass absf ∧ (mass f = mass absf ↔ ∀ j,
      (∀ i, 0 < K j i → 0 ≤ f i) ∨ (∀ i, 0 < K j i → f i ≤ 0)) ∧
      ((∀ j i, 0 < K j i) → (mass f = mass absf ↔ (∀ i, 0 ≤ f i) ∨ (∀ i, f i ≤ 0))) := by
  classical
  intro mass absf
  let x j := |∑ i, K j i * f i|
  let y j := ∑ i, K j i * |f i|
  have ypos j : 0 ≤ y j := sum_nonneg fun i _ => mul_nonneg (hk j i) (abs_nonneg _)
  have xy j : x j ≤ y j := by
    simpa [x,y,abs_mul, abs_of_nonneg (hk j _)] using abs_sum_le_sum_abs (fun i => K j i * f i) univ
  have my : mass absf = ∑ j, w j * (y j)^q := by
    dsimp only [mass]
    simp_rw [show ∀ j, |∑ i, K j i * absf i| = y j from fun j => abs_of_nonneg (ypos j)]
  have z j : 0 ≤ w j * ((y j)^q - (x j)^q) := mul_nonneg (hw j).le
    (sub_nonneg.mpr (rpow_le_rpow (abs_nonneg _) (xy j) hq.le))
  have diff : mass absf - mass f = ∑ j, w j * ((y j)^q - (x j)^q) := by
    rw [my]; dsimp only [mass,x]; rw [← sum_sub_distrib]; simp_rw [mul_sub]
  have bound := sub_nonneg.mp (diff ▸ sum_nonneg (s := univ) fun j _ => z j)
  have eqv : mass f = mass absf ↔ ∀ j, x j = y j := by
    rw [eq_comm, ← sub_eq_zero, diff, sum_eq_zero_iff_of_nonneg fun j _ => z j]
    simp only [mem_univ,true_implies,mul_eq_zero,(hw _).ne',false_or, sub_eq_zero]
    exact forall_congr' fun j => (rpow_left_inj (ypos j) (abs_nonneg _) hq.ne').trans eq_comm
  have row j : x j = y j ↔ (∀ i, 0 < K j i → 0 ≤ f i) ∨ (∀ i, 0 < K j i → f i ≤ 0) := by
    have rule := row_abs (fun i => K j i * f i)
    simp only [abs_mul,abs_of_nonneg (hk j _)] at rule
    refine rule.trans (or_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_))
    all_goals rcases (hk j i).eq_or_lt with h|h
    · simp [← h]
    · simp [h, mul_nonneg_iff_of_pos_left]
    · simp [← h]
    · rw [imp_iff_right h]; simpa using
        (mul_le_mul_iff_right₀ h : K j i * f i ≤ K j i * 0 ↔ f i ≤ 0)
  have crit := eqv.trans (forall_congr' row)
  refine ⟨bound,crit,?_⟩
  intro full; rw [crit]; constructor
  · intro all; obtain ⟨j⟩ := ‹Nonempty J›; simpa [full] using all j
  · rintro (h|h) j
    · exact Or.inl fun i _ => h i
    · exact Or.inr fun i _ => h i

end MathlibExt.Analysis
