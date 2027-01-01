/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.WeightMixture
import MathlibExt.NumberTheory.GapCover.ProductCut
import Mathlib.Tactic

/-!
# Separating the scales of different shifts

Each shift has its own cutoff for the logarithm of the modulus. In a pair of
rows an ordinary shift contributes up to the smaller cutoff. A missing root
contributes separately up to each cutoff. This separates the mass into a
product over shifts and the cost into a sum of first moments.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {I L : Type} [Fintype I] {k : ℕ} (r : I → ℕ) (c a : L → ℝ)

/-- For a scale vector `u`, activate a shift when its cutoff is at least
the logarithm of the modulus. -/
@[expose] public def active (u : Fin k → L) (i : I) : Finset (Fin k) :=
  {j | log (r i) ≤ c (u j)}

/-- The product of the coefficients at the scales selected by `u`. -/
@[expose] public def scaleCoeff (u : Fin k → L) : ℝ :=
  ∏ j, a (u j)

/-- Sum of `f i / r i` over moduli with logarithm at most `t`. -/
@[expose] public def scaleSum (f : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if log (r i) ≤ t then f i / r i else 0

/-- Use the two separate cutoffs for a missing root and the smaller cutoff otherwise. -/
@[expose] public def scalePair (F : ℝ → ℝ) (missing : Bool) (t : L × L) : ℝ :=
  if missing then F (c t.1) + F (c t.2) else F (min (c t.1) (c t.2))

/-- Local mass of a pair of scales including their two coefficients. -/
@[expose] public def scaleWeight (missing : Bool) (t : L × L) : ℝ :=
  a t.1 * a t.2 * exp (scalePair c (scaleSum r (fun _ => 1)) missing t)

/-- Logarithmic cost for a pair of scales. -/
@[expose] public def scaleCost (missing : Bool) (t : L × L) : ℝ :=
  scalePair c (scaleSum r (fun i => log (r i))) missing t

private lemma load_sum (B : Finset (Fin k)) (u v : Fin k → L) (f : I → ℝ) :
    (∑ i, shiftLoad (r i) B (active r c u i) (active r c v i) * f i) =
      ∑ j, scalePair c (scaleSum r f) (decide (j ∈ B)) (u j, v j) := by
  unfold shiftLoad active scalePair scaleSum
  simp only [sum_filter, mem_filter, mem_univ, true_and, add_mul, sum_mul,
    ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ B
  · simp only [hj, decide_true, ite_true, not_true_eq_false, and_false, ite_false]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  · simp only [hj, decide_false, Bool.false_eq_true, ite_false, not_false_eq_true,
      and_true, le_min_iff]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | ring1 | tauto

private lemma mass_factor (B : Finset (Fin k)) (s : Fin k → L × L) :
    scaleCoeff a (fun j => (s j).1) * scaleCoeff a (fun j => (s j).2) *
      shiftMass r B (active r c (fun j => (s j).1)) (active r c (fun j => (s j).2)) =
    ∏ j, scaleWeight r c a (decide (j ∈ B)) (s j) := by
  have h := load_sum r c B (fun j => (s j).1) (fun j => (s j).2) (fun _ => 1)
  simp only [mul_one, Prod.mk.eta] at h
  simp only [shiftMass, h, exp_sum, scaleWeight, prod_mul_distrib, scaleCoeff]

variable [Fintype L]

private lemma pair_sum (f : (Fin k → L) → (Fin k → L) → ℝ) :
    (∑ u, ∑ v, f u v) = ∑ s : Fin k → L × L, f (fun j => (s j).1) (fun j => (s j).2) := by
  rw [← Fintype.sum_prod_type' f]
  exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => L) (fun _ => L))
    (fun z => f z.1 z.2)).symm

/-- The mixture mass with independent scale choices factors as a product of
the sums of local masses, using the missing-root factor just on `B`. -/
public theorem mixMass_eq_prod (B : Finset (Fin k)) :
    mixMass r (scaleCoeff a) (active r c) B =
      ∏ j, ∑ t, scaleWeight r c a (decide (j ∈ B)) t := by
  rw [mixMass, pair_sum, Fintype.prod_sum]
  exact sum_congr rfl fun s _ => mass_factor r c a B s

/-- For a single missing root, the mixture mass is the product of the
missing-root mass and `k - 1` copies of the ordinary mass. -/
public theorem mixMass_singleton (j : Fin k) :
    mixMass r (scaleCoeff a) (active r c) {j} =
      (∑ t, scaleWeight r c a true t) * (∑ t, scaleWeight r c a false t) ^ (k - 1) := by
  rw [mixMass_eq_prod, ← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · simp
  · calc
      _ = ∏ _i ∈ univ.erase j, ∑ t, scaleWeight r c a false t := by
        exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
      _ = _ := by simp

/-- For nonnegative coefficients, if the cost moment at each coordinate
is at most `d j` times its mass, the mixture cost is at most the sum of
the `d j` times the mixture mass. The local factor for `j` uses the
missing-root rule exactly when `j ∈ B`. -/
public theorem mixCost_le (B : Finset (Fin k)) (ha : ∀ t, 0 ≤ a t)
    (d : Fin k → ℝ) (hd : ∀ j, (∑ t, scaleWeight r c a (decide (j ∈ B)) t *
      scaleCost r c (decide (j ∈ B)) t) ≤
        d j * ∑ t, scaleWeight r c a (decide (j ∈ B)) t) :
    mixCost r (scaleCoeff a) (active r c) B ≤
      (∑ j, d j) * mixMass r (scaleCoeff a) (active r c) B := by
  let w := fun j t => scaleWeight r c a (decide (j ∈ B)) t
  let g := fun j t => scaleCost r c (decide (j ∈ B)) t
  have hw (j : Fin k) (t : L × L) : 0 ≤ w j t :=
    mul_nonneg (mul_nonneg (ha _) (ha _)) (exp_pos _).le
  have he : mixCost r (scaleCoeff a) (active r c) B =
      ∑ s : Fin k → L × L, (∏ j, w j (s j)) * ∑ j, g j (s j) := by
    rw [mixCost, pair_sum]
    apply sum_congr rfl
    intro s _
    rw [← mul_assoc, mass_factor r c a B s, shiftCost, load_sum]
    rfl
  rw [he, product_first_moment w g, mixMass_eq_prod, sum_mul]
  apply sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_right (hd j) (prod_nonneg fun i _ =>
    sum_nonneg fun t _ => hw i t)).trans_eq ?_
  rw [mul_assoc]
  exact congrArg (d j * ·) (mul_prod_erase univ (fun i => ∑ t, w i t) (mem_univ j))

end

end MathlibExt.NumberTheory.GapCover
