/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Ring

@[expose] public section

section
open scoped BigOperators

namespace MetaMathlibExt

/-- The auxiliary series `q = 1 - x + x * y` appearing in the denominator factors. -/
private noncomputable def qSeries : MvPowerSeries (Fin 2) ℚ :=
  (1 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 0 +
    MvPowerSeries.X 0 * MvPowerSeries.X 1

/-- The right-hand side of the main theorem, as a function of `k`. -/
private noncomputable def tSeries (k : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  x ^ k * y ^ (k - 1) * (1 - y) ^ k *
    (∏ j ∈ Finset.Icc 1 k, (qSeries ^ j - y))⁻¹

private theorem dSeries_constCoeff_ne (j : ℕ) :
    MvPowerSeries.constantCoeff (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)) ≠ 0 := by
  have h : MvPowerSeries.constantCoeff (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)) = 1 := by
    simp [qSeries, MvPowerSeries.constantCoeff_X]
  rw [h]
  exact one_ne_zero

-- Step 5 (analytic part): the right-hand side satisfies `T_k * D_k = x * y * (1 - y) * T_{k-1}`.
private theorem tSeries_recurrence (k : ℕ) (hk : 2 ≤ k) :
    tSeries k * (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
        (1 - MvPowerSeries.X (1 : Fin 2)) * tSeries (k - 1) := by
  have hk1 : k - 1 + 1 = k := by omega
  have hD : MvPowerSeries.constantCoeff
      (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) ≠ 0 :=
    dSeries_constCoeff_ne k
  have hsplit : ∏ j ∈ Finset.Icc 1 k, (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)) =
      (∏ j ∈ Finset.Icc 1 (k - 1), (qSeries ^ j - MvPowerSeries.X (1 : Fin 2))) *
        (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) := by
    conv_lhs => rw [← hk1]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k - 1 + 1), hk1]
  have hcancel : ((∏ j ∈ Finset.Icc 1 k, (qSeries ^ j - MvPowerSeries.X (1 : Fin 2))))⁻¹ *
      (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) =
      ((∏ j ∈ Finset.Icc 1 (k - 1), (qSeries ^ j - MvPowerSeries.X (1 : Fin 2))))⁻¹ := by
    rw [hsplit, MvPowerSeries.mul_inv_rev,
      mul_comm ((qSeries ^ k - MvPowerSeries.X (1 : Fin 2))⁻¹) _,
      mul_assoc, MvPowerSeries.inv_mul_cancel _ hD, mul_one]
  unfold tSeries
  simp only
  have hx : ((MvPowerSeries.X (0 : Fin 2)) : MvPowerSeries (Fin 2) ℚ) ^ k =
      MvPowerSeries.X (0 : Fin 2) * (MvPowerSeries.X (0 : Fin 2)) ^ (k - 1) := by
    conv_lhs => rw [← hk1]
    rw [pow_succ']
  have hy : ((MvPowerSeries.X (1 : Fin 2)) : MvPowerSeries (Fin 2) ℚ) ^ (k - 1) =
      MvPowerSeries.X (1 : Fin 2) * (MvPowerSeries.X (1 : Fin 2)) ^ (k - 1 - 1) := by
    have : k - 1 = (k - 1 - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ']
  have h1y : ((1 - MvPowerSeries.X (1 : Fin 2)) : MvPowerSeries (Fin 2) ℚ) ^ k =
      (1 - MvPowerSeries.X (1 : Fin 2)) *
        (1 - MvPowerSeries.X (1 : Fin 2)) ^ (k - 1) := by
    conv_lhs => rw [← hk1]
    rw [pow_succ']
  have hcancelA : ∀ A : MvPowerSeries (Fin 2) ℚ,
      A * (∏ j ∈ Finset.Icc 1 k, (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)))⁻¹ *
        (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) =
        A * (∏ j ∈ Finset.Icc 1 (k - 1),
          (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)))⁻¹ := by
    intro A
    calc A * (∏ j ∈ Finset.Icc 1 k, (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)))⁻¹ *
          (qSeries ^ k - MvPowerSeries.X (1 : Fin 2))
        = A * ((∏ j ∈ Finset.Icc 1 k,
            (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)))⁻¹ *
            (qSeries ^ k - MvPowerSeries.X (1 : Fin 2))) := by rw [mul_assoc]
      _ = A * (∏ j ∈ Finset.Icc 1 (k - 1),
            (qSeries ^ j - MvPowerSeries.X (1 : Fin 2)))⁻¹ := by rw [hcancel]
  rw [hx, h1y, hcancelA]
  rw [hy]
  ring

-- Step 5 base case: `T_1 * D_1 = x * (1 - y)`.
private theorem tSeries_base :
    tSeries 1 * (qSeries ^ 1 - MvPowerSeries.X (1 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 2) * (1 - MvPowerSeries.X (1 : Fin 2)) := by
  have hD : MvPowerSeries.constantCoeff
      (qSeries ^ 1 - MvPowerSeries.X (1 : Fin 2)) ≠ 0 :=
    dSeries_constCoeff_ne 1
  have hprod : (∏ j ∈ Finset.Icc 1 1,
      (qSeries ^ j - MvPowerSeries.X (1 : Fin 2))) =
      (qSeries ^ 1 - MvPowerSeries.X (1 : Fin 2)) := by
    rw [Finset.Icc_self]
    exact Finset.prod_singleton _ _
  have e1 : (1 - 1 : ℕ) = 0 := rfl
  unfold tSeries
  simp only
  rw [e1, pow_zero, mul_one, pow_one, pow_one, hprod, mul_assoc,
    MvPowerSeries.inv_mul_cancel _ hD, mul_one]

-- Step 4 (combinatorial preliminaries for `k = 1`):
-- every map into `Fin 1` is constant, so no rise ever occurs.
private theorem card_k1_rises (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N =>
      p.2.val = p.1.val + 1 ∧ (fun _ : Fin N => (0 : Fin 1)) p.1 <
        (fun _ : Fin N => (0 : Fin 1)) p.2).card = 0 := by
  rw [Finset.filter_false_of_mem]
  · exact Finset.card_empty
  · intro p _
    exact fun h => lt_irrefl _ h.2

-- Any function into `Fin 1` equals the constant zero function.
private theorem fun_to_fin1_eq (N : ℕ) (π : Fin N → Fin 1) : π = fun _ => 0 := by
  funext i
  exact Subsingleton.elim _ _

-- Canonical all-zero word is surjective when `N ≥ 1`.
private theorem const0_surjective (N : ℕ) (hN : 1 ≤ N) :
    Function.Surjective (fun _ : Fin N => (0 : Fin 1)) := by
  intro b
  have hb : b = 0 := Subsingleton.elim _ _
  exact ⟨⟨0, by omega⟩, by simp [hb]⟩

-- The all-zero word satisfies the RG condition.
private theorem const0_rg (N : ℕ) :
    ∀ i : Fin N,
      ((fun _ : Fin N => (0 : Fin 1)) i).val ≤
        ((Finset.univ.filter fun j : Fin N => j < i).image
          (fun _ : Fin N => (0 : Fin 1))).card := by
  intro i
  exact Nat.zero_le _

-- Rises of any word into `Fin 1` equal zero.
private theorem rises_k1_eq_zero (N : ℕ) (π : Fin N → Fin 1) :
    (Finset.univ.filter fun p : Fin N × Fin N =>
      p.2.val = p.1.val + 1 ∧ π p.1 < π p.2).card = 0 := by
  have hπ : π = fun _ => (0 : Fin 1) := fun_to_fin1_eq N π
  rw [hπ]
  exact card_k1_rises N

-- Full `k = 1` counting identity: the only `1`-block RGFs are the all-zero
-- words of length `N ≥ 1`, which have `0` rises.
private theorem card_k1 (N r : ℕ) :
    Fintype.card {π : Fin N → Fin 1 //
      Function.Surjective π ∧
        (∀ i : Fin N,
          (π i).val ≤
            ((Finset.univ.filter fun j : Fin N => j < i).image π).card) ∧
        (Finset.univ.filter fun p : Fin N × Fin N =>
          p.2.val = p.1.val + 1 ∧ π p.1 < π p.2).card = r} =
      (if 1 ≤ N ∧ r = 0 then 1 else 0) := by
  by_cases h : 1 ≤ N ∧ r = 0
  · rw [ite_eq_left h]
    obtain ⟨hN, hr⟩ := h
    subst hr
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨_, const0_surjective N hN, const0_rg N, ?_⟩, fun y => ?_⟩
    · change (Finset.univ.filter fun p : Fin N × Fin N =>
        p.2.val = p.1.val + 1 ∧
          (fun _ : Fin N => (0 : Fin 1)) p.1 < (fun _ : Fin N => (0 : Fin 1)) p.2).card = 0
      exact card_k1_rises N
    · obtain ⟨π, hπ⟩ := y
      apply Subtype.ext
      exact fun_to_fin1_eq N π
  · rw [ite_eq_right h]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun a => ?_⟩
    obtain ⟨π, hsurj, hrg, hrise⟩ := a
    have h0 : (Finset.univ.filter fun p : Fin N × Fin N =>
      p.2.val = p.1.val + 1 ∧ π p.1 < π p.2).card = 0 :=
      rises_k1_eq_zero N π
    rw [h0] at hrise
    by_cases hN : 1 ≤ N
    · exact h ⟨hN, hrise.symm⟩
    · have hN0 : N = 0 := by omega
      subst hN0
      obtain ⟨a, _⟩ := hsurj 0
      exact Fin.elim0 a

-- Step 1 (one-letter extension, image part): the image of a `snoc` word is the
-- prefix image with the new letter inserted.
private theorem image_snoc (k n : ℕ) (p : Fin n → Fin k) (x : Fin k) :
    Finset.univ.image (Fin.snoc p x) = insert x (Finset.univ.image p) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlast : i = Fin.last n
    · left
      rw [hlast] at hi
      rw [Fin.snoc_last] at hi
      exact hi.symm
    · right
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      refine ⟨j, ?_⟩
      rwa [Fin.snoc_castSucc] at hi
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨Fin.last n, by rw [Fin.snoc_last]⟩
    · exact ⟨j.castSucc, by rw [Fin.snoc_castSucc]; exact hj⟩

-- Step 1 (castSucc transport): composing a word with `Fin.castSucc` preserves
-- the rise count, since `castSucc` is strictly monotone.
private theorem rises_castSucc_comp (N k : ℕ) (p : Fin N → Fin (k + 1)) :
    (Finset.univ.filter fun q : Fin N × Fin N =>
      q.2.val = q.1.val + 1 ∧ (Fin.castSucc ∘ p) q.1 < (Fin.castSucc ∘ p) q.2).card =
    (Finset.univ.filter fun q : Fin N × Fin N =>
      q.2.val = q.1.val + 1 ∧ p q.1 < p q.2).card := by
  have h : (Finset.univ.filter fun q : Fin N × Fin N =>
      q.2.val = q.1.val + 1 ∧ (Fin.castSucc ∘ p) q.1 < (Fin.castSucc ∘ p) q.2) =
    (Finset.univ.filter fun q : Fin N × Fin N =>
      q.2.val = q.1.val + 1 ∧ p q.1 < p q.2) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Fin.castSucc_lt_castSucc_iff]
  rw [h]

-- Step 1 (castSucc transport): the RG condition is preserved under `castSucc`,
-- since `castSucc` is injective and preserves values.
private theorem rg_castSucc_comp (N k : ℕ) (p : Fin N → Fin (k + 1))
    (h : ∀ i : Fin N, (p i).val ≤
      ((Finset.univ.filter fun j : Fin N => j < i).image p).card)
    (i : Fin N) :
    (((Fin.castSucc ∘ p) i : Fin (k + 2))).val ≤
      ((Finset.univ.filter fun j : Fin N => j < i).image (Fin.castSucc ∘ p)).card := by
  have himg : ((Finset.univ.filter fun j : Fin N => j < i).image (Fin.castSucc ∘ p)) =
      (((Finset.univ.filter fun j : Fin N => j < i).image p).image Fin.castSucc) :=
    (Finset.image_image).symm
  rw [himg, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
  exact h i

-- Core counting definitions matching the main theorem predicate.
private def IsRGF (N k : ℕ) (π : Fin N → Fin k) : Prop :=
  Function.Surjective π ∧
    ∀ i : Fin N,
      (π i).val ≤
        ((Finset.univ.filter fun j : Fin N => j < i).image π).card

private def risesCount (N k : ℕ) (π : Fin N → Fin k) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N =>
    p.2.val = p.1.val + 1 ∧ π p.1 < π p.2).card

private def countRGF (N r k : ℕ) : ℕ :=
  Fintype.card
    {π : Fin N → Fin k //
      Function.Surjective π ∧
        (∀ i : Fin N,
          (π i).val ≤
            ((Finset.univ.filter fun j : Fin N => j < i).image π).card) ∧
        risesCount N k π = r}

private noncomputable def aSeries (k : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d => (countRGF (d 0) (d 1) k : ℚ)

private def countLast (n r k : ℕ) (c : Fin k) : ℕ :=
  Fintype.card
    {π : Fin (n + 1) → Fin k //
      Function.Surjective π ∧
        (∀ i : Fin (n + 1),
          (π i).val ≤
            ((Finset.univ.filter fun j : Fin (n + 1) => j < i).image π).card) ∧
        risesCount (n + 1) k π = r ∧ π (Fin.last n) = c}

private noncomputable def bSeries (k : ℕ) (c : Fin k) :
    MvPowerSeries (Fin 2) ℚ :=
  fun d => if d 0 = 0 then 0 else (countLast (d 0 - 1) (d 1) k c : ℚ)

private theorem coeff_aSeries (k : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (aSeries k) = (countRGF (d 0) (d 1) k : ℚ) :=
  rfl

private theorem coeff_bSeries (k : ℕ) (c : Fin k) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bSeries k c) =
      (if d 0 = 0 then (0 : ℚ) else (countLast (d 0 - 1) (d 1) k c : ℚ)) :=
  rfl

-- Finsupp index helpers for `Fin 2`.
private theorem add_single_le_iff (d : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ) ≤
        d ↔
      1 ≤ d 0 ∧ 1 ≤ d 1 := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    constructor
    · have h0 := h 0
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h0
      have hne : (1 : Fin 2) ≠ 0 := by decide
      rw [Finsupp.single_eq_of_ne' hne, add_zero] at h0
      exact h0
    · have h1 := h 1
      rw [Finsupp.add_apply] at h1
      have hne : (0 : Fin 2) ≠ 1 := by decide
      rw [Finsupp.single_eq_of_ne' hne, zero_add,
        Finsupp.single_eq_same] at h1
      exact h1
  · intro h i
    obtain ⟨h0, h1⟩ := h
    fin_cases i
    · change (Finsupp.single (0 : Fin 2) (1 : ℕ) +
        Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 ≤ d 0
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      rw [Finsupp.single_eq_of_ne' hne, add_zero]
      exact h0
    · change (Finsupp.single (0 : Fin 2) (1 : ℕ) +
        Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 ≤ d 1
      rw [Finsupp.add_apply]
      have hne : (0 : Fin 2) ≠ 1 := by decide
      rw [Finsupp.single_eq_of_ne' hne, zero_add,
        Finsupp.single_eq_same]
      exact h1

private theorem sub_single0_eval0 (d : Fin 2 →₀ ℕ) :
    (d - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = d 0 - 1 := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_same]

private theorem sub_single0_eval1 (d : Fin 2 →₀ ℕ) :
    (d - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by
  rw [Finsupp.tsub_apply]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [Finsupp.single_eq_of_ne' hne, Nat.sub_zero]


private theorem sub_add_single_eval0 (d : Fin 2 →₀ ℕ) :
    (d - (Finsupp.single (0 : Fin 2) (1 : ℕ) +
      Finsupp.single (1 : Fin 2) (1 : ℕ))) 0 = d 0 - 1 := by
  rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [Finsupp.single_eq_of_ne' hne, add_zero]

private theorem sub_add_single_eval1 (d : Fin 2 →₀ ℕ) :
    (d - (Finsupp.single (0 : Fin 2) (1 : ℕ) +
      Finsupp.single (1 : Fin 2) (1 : ℕ))) 1 = d 1 - 1 := by
  rw [Finsupp.tsub_apply, Finsupp.add_apply]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [Finsupp.single_eq_of_ne' hne, zero_add, Finsupp.single_eq_same]

-- Monomial coefficient helpers.
private theorem coeff_X0_mul (d : Fin 2 →₀ ℕ) (φ : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 0 * φ) =
      (if 1 ≤ d 0
        then MvPowerSeries.coeff (d - Finsupp.single 0 (1 : ℕ)) φ
        else 0) := by
  have hX : MvPowerSeries.X (0 : Fin 2) =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (1 : ℕ))
        (1 : ℚ) := rfl
  rw [hX, MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single (0 : Fin 2) (1 : ℕ) ≤ d
  · rw [ite_eq_left h]
    have h1 : 1 ≤ d 0 := (Finsupp.single_le_iff.mp h)
    rw [ite_eq_left h1, one_mul]
  · rw [ite_eq_right h]
    have h1 : ¬ 1 ≤ d 0 := fun hh => h (Finsupp.single_le_iff.mpr hh)
    rw [ite_eq_right h1]

private theorem X0_mul_X1_eq :
    MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) =
      MvPowerSeries.monomial
        (Finsupp.single (0 : Fin 2) (1 : ℕ) +
          Finsupp.single (1 : Fin 2) (1 : ℕ))
        (1 : ℚ) := by
  have h0 : MvPowerSeries.X (0 : Fin 2) =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (1 : ℕ))
        (1 : ℚ) := rfl
  have h1 : MvPowerSeries.X (1 : Fin 2) =
      MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) (1 : ℕ))
        (1 : ℚ) := rfl
  rw [h0, h1, MvPowerSeries.monomial_mul_monomial, mul_one]

private theorem coeff_X0X1_mul (d : Fin 2 →₀ ℕ)
    (φ : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.X 0 * MvPowerSeries.X 1 * φ) =
      (if 1 ≤ d 0 ∧ 1 ≤ d 1
        then MvPowerSeries.coeff
          (d - (Finsupp.single 0 (1 : ℕ) + Finsupp.single 1 (1 : ℕ))) φ
        else 0) := by
  have hmul : MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) * φ =
      MvPowerSeries.monomial
        (Finsupp.single (0 : Fin 2) (1 : ℕ) +
          Finsupp.single (1 : Fin 2) (1 : ℕ))
        (1 : ℚ) * φ := by
    rw [X0_mul_X1_eq]
  rw [hmul, MvPowerSeries.coeff_monomial_mul]
  by_cases h :
    Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ) ≤ d
  · rw [ite_eq_left h]
    have h1 : 1 ≤ d 0 ∧ 1 ≤ d 1 := (add_single_le_iff d).mp h
    rw [ite_eq_left h1, one_mul]
  · rw [ite_eq_right h]
    have h1 : ¬ (1 ≤ d 0 ∧ 1 ≤ d 1) :=
      fun hh => h ((add_single_le_iff d).mpr hh)
    rw [ite_eq_right h1]

-- Step 1 prefix-filter lemmas for the RG condition.
private theorem image_filter_snoc_castSucc (n k : ℕ) (p : Fin n → Fin k)
    (c : Fin k) (j : Fin n) :
    ((Finset.univ.filter fun t : Fin (n + 1) => t < j.castSucc).image
      (Fin.snoc p c)) =
      ((Finset.univ.filter fun t : Fin n => t < j).image p) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hlt : t < Fin.last n := lt_trans ht (Fin.castSucc_lt_last j)
    have hne : t ≠ Fin.last n := ne_of_lt hlt
    obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    have ht' : t' < j := Fin.castSucc_lt_castSucc_iff.mp ht
    exact ⟨t', ht', by rw [Fin.snoc_castSucc]⟩
  · rintro ⟨t', ht', rfl⟩
    refine ⟨t'.castSucc, ?_, by rw [Fin.snoc_castSucc]⟩
    exact Fin.castSucc_lt_castSucc_iff.mpr ht'

private theorem image_filter_snoc_last (n k : ℕ) (p : Fin n → Fin k)
    (c : Fin k) :
    ((Finset.univ.filter fun t : Fin (n + 1) => t < Fin.last n).image
      (Fin.snoc p c)) =
      Finset.univ.image p := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hne : t ≠ Fin.last n := ne_of_lt ht
    obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨t', by rw [Fin.snoc_castSucc]⟩
  · rintro ⟨t', rfl⟩
    refine ⟨t'.castSucc, Fin.castSucc_lt_last t', by rw [Fin.snoc_castSucc]⟩

-- Prefix of an RG word is RG.
private theorem rg_init_of_rg_snoc (n k : ℕ) (p : Fin n → Fin k)
    (c : Fin k)
    (h : ∀ i : Fin (n + 1),
      (Fin.snoc (α := fun _ => Fin k) p c i).val ≤
        ((Finset.univ.filter fun j : Fin (n + 1) => j < i).image
          (Fin.snoc (α := fun _ => Fin k) p c)).card)
    (j : Fin n) :
    (p j).val ≤
      ((Finset.univ.filter fun t : Fin n => t < j).image p).card := by
  have hj := h j.castSucc
  rw [Fin.snoc_castSucc] at hj
  rw [image_filter_snoc_castSucc n k p c j] at hj
  exact hj

-- Extending an RG word preserves RG when the new letter is small.
private theorem rg_snoc_of_rg (n k : ℕ) (p : Fin n → Fin k) (c : Fin k)
    (hp : ∀ j : Fin n,
      (p j).val ≤
        ((Finset.univ.filter fun t : Fin n => t < j).image p).card)
    (hc : c.val ≤ (Finset.univ.image p).card) :
    ∀ i : Fin (n + 1),
      (Fin.snoc (α := fun _ => Fin k) p c i).val ≤
        ((Finset.univ.filter fun j : Fin (n + 1) => j < i).image
          (Fin.snoc (α := fun _ => Fin k) p c)).card := by
  intro i
  by_cases hi : i = Fin.last n
  · subst hi
    rw [Fin.snoc_last, image_filter_snoc_last n k p c]
    exact hc
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    rw [Fin.snoc_castSucc, image_filter_snoc_castSucc n k p c j]
    exact hp j

-- Extending a surjective word preserves surjectivity.
private theorem surjective_snoc_of_surjective (n k : ℕ) (p : Fin n → Fin k)
    (c : Fin k) (hp : Function.Surjective p) :
    Function.Surjective (Fin.snoc (α := fun _ => Fin k) p c) := by
  intro b
  obtain ⟨a, ha⟩ := hp b
  exact ⟨a.castSucc, by rw [Fin.snoc_castSucc, ha]⟩

-- Extending a `k`-RGF by any letter gives a `k`-RGF.
private theorem isRGF_snoc_of_isRGF (n k : ℕ) (p : Fin n → Fin k)
    (c : Fin k) (hp : IsRGF n k p) :
    IsRGF (n + 1) k (Fin.snoc (α := fun _ => Fin k) p c) := by
  obtain ⟨hsurj, hrg⟩ := hp
  constructor
  · exact surjective_snoc_of_surjective n k p c hsurj
  · apply rg_snoc_of_rg n k p c hrg
    rw [Finset.image_univ_of_surjective hsurj, Finset.card_univ, Fintype.card_fin]
    exact c.isLt.le

-- RG words have all values below the image size: at the first position holding a value `v`, the
-- earlier letters form a proper subset of the image.
private theorem rg_image_val_lt_card (k N : ℕ) :
    ∀ (π : Fin N → Fin k),
      (∀ i : Fin N,
        (π i).val ≤
          ((Finset.univ.filter fun j : Fin N => j < i).image π).card) →
      ∀ v : Fin k, v ∈ Finset.univ.image π →
        v.val < (Finset.univ.image π).card := by
  intro π h v hv
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hv
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i : Fin N => π i = v) id ⟨a, by simpa using ha⟩
  obtain rfl : π i = v := by simpa using hi
  refine (h i).trans_lt (Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (Finset.image_subset_image (Finset.filter_subset _ _))).mpr ⟨π i, hv, fun hmem => ?_⟩))
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
  exact (hmin j (by simpa using hji)).not_gt (by simpa using hj)

/-- The rise count of any word `π` of length `n + 1` on `k` letters is a sum over its `n` adjacent
pairs of positions: `i : Fin n` contributes `1` if `π i.castSucc < π i.succ`, and `0` otherwise. -/
private theorem risesCount_succ_eq_sum (n k : ℕ) (π : Fin (n + 1) → Fin k) :
    risesCount (n + 1) k π = ∑ i : Fin n, if π i.castSucc < π i.succ then 1 else 0 := by
  unfold risesCount
  rw [← Finset.card_filter]
  symm
  refine Finset.card_nbij (fun i => (i.castSucc, i.succ)) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ hij
    exact Fin.succ_injective _ (congrArg Prod.snd hij)
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hab
    have ha : a.val < n := by omega
    have hb : b = (⟨a.val, ha⟩ : Fin n).succ := Fin.ext hab.1
    subst hb
    exact ⟨⟨a.val, ha⟩, by simpa using hab.2, rfl⟩

-- One-letter extension adds a rise iff the last step goes up.
private theorem risesCount_snoc (m k : ℕ) (p : Fin (m + 1) → Fin k)
    (c : Fin k) :
    risesCount (m + 2) k (Fin.snoc (α := fun _ => Fin k) p c) =
      risesCount (m + 1) k p + (if p (Fin.last m) < c then 1 else 0) := by
  rw [risesCount_succ_eq_sum, risesCount_succ_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

-- Transport plus top letter always creates a rise.
private theorem risesCount_snoc_castSucc_top (m k : ℕ)
    (p' : Fin (m + 1) → Fin (k + 1)) :
    risesCount (m + 2) (k + 2)
        (Fin.snoc (α := fun _ => Fin (k + 2))
          (Fin.castSucc ∘ p') (Fin.last (k + 1))) =
      risesCount (m + 1) (k + 1) p' + 1 := by
  have hlt : ((Fin.castSucc ∘ p') (Fin.last m) : Fin (k + 2)) <
      Fin.last (k + 1) :=
    Fin.castSucc_lt_last (p' (Fin.last m))
  have hsnoc := risesCount_snoc m (k + 2) (Fin.castSucc ∘ p')
    (Fin.last (k + 1))
  rw [ite_eq_left hlt] at hsnoc
  have hcast : risesCount (m + 1) (k + 2) (Fin.castSucc ∘ p') =
      risesCount (m + 1) (k + 1) p' :=
    rises_castSucc_comp (m + 1) k p'
  rw [hcast] at hsnoc
  exact hsnoc

-- Extending a transported `(k+1)`-RGF by the top letter gives a `(k+2)`-RGF.
private theorem isRGF_snoc_castSucc_top (n k : ℕ)
    (p' : Fin n → Fin (k + 1)) (hp' : IsRGF n (k + 1) p') :
    IsRGF (n + 1) (k + 2)
      (Fin.snoc (α := fun _ => Fin (k + 2))
        (Fin.castSucc ∘ p') (Fin.last (k + 1))) := by
  obtain ⟨hsurj', hrg'⟩ := hp'
  constructor
  · intro b
    by_cases hb : b = Fin.last (k + 1)
    · subst hb
      exact ⟨Fin.last n, by rw [Fin.snoc_last]⟩
    · obtain ⟨b', hb'⟩ := Fin.exists_castSucc_eq.mpr hb
      obtain ⟨a, ha⟩ := hsurj' b'
      refine ⟨a.castSucc, ?_⟩
      have h1 : (Fin.snoc (α := fun _ => Fin (k + 2))
          (Fin.castSucc ∘ p') (Fin.last (k + 1))) a.castSucc =
          (Fin.castSucc ∘ p') a := Fin.snoc_castSucc _ _ _
      rw [h1, Function.comp_apply, ha]
      exact hb'
  · apply rg_snoc_of_rg n (k + 2) (Fin.castSucc ∘ p')
      (Fin.last (k + 1)) _ _
    · intro i
      exact rg_castSucc_comp n k p' hrg' i
    · rw [← Finset.image_image, Finset.image_univ_of_surjective hsurj',
        Finset.card_image_of_injective _ (Fin.castSucc_injective _), Finset.card_univ,
        Fintype.card_fin, Fin.val_last]

-- Prefix of an RGF is an RGF when the last letter already occurs.
private theorem isRGF_init_of_mem (n k : ℕ) (p : Fin n → Fin k) (c : Fin k)
    (hπ : IsRGF (n + 1) k
      (Fin.snoc (α := fun _ => Fin k) p c))
    (hmem : c ∈ Finset.univ.image p) : IsRGF n k p := by
  refine ⟨fun b => ?_, rg_init_of_rg_snoc n k p c hπ.2⟩
  have hb := Finset.mem_univ b
  rw [← Finset.image_univ_of_surjective hπ.1, image_snoc, Finset.insert_eq_of_mem hmem] at hb
  simpa using hb

-- When the last letter is new, the prefix image has size `k+1`.
private theorem card_image_init_of_not_mem (n k : ℕ)
    (p : Fin n → Fin (k + 2)) (c : Fin (k + 2))
    (hπ : IsRGF (n + 1) (k + 2)
      (Fin.snoc (α := fun _ => Fin (k + 2)) p c))
    (hmem : c ∉ Finset.univ.image p) :
    (Finset.univ.image p).card = k + 1 := by
  have hcard := congrArg Finset.card (image_snoc (k + 2) n p c)
  rw [Finset.image_univ_of_surjective hπ.1, Finset.card_insert_of_notMem hmem,
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

-- Prefix image with size `k+1` is exactly the `castSucc` image.
private theorem image_init_eq_castSucc_image (n k : ℕ)
    (p : Fin n → Fin (k + 2))
    (hrg : ∀ i : Fin n,
      (p i).val ≤
        ((Finset.univ.filter fun j : Fin n => j < i).image p).card)
    (hcard : (Finset.univ.image p).card = k + 1) :
    Finset.univ.image p =
      Finset.univ.image (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · have hlt := rg_image_val_lt_card (k + 2) n p hrg v hv
    rw [hcard] at hlt
    exact Finset.mem_image.mpr ⟨v.castLT hlt, Finset.mem_univ _, Fin.castSucc_castLT v hlt⟩
  · rw [hcard, Finset.card_image_of_injective _ (Fin.castSucc_injective _),
      Finset.card_univ, Fintype.card_fin]

-- New last letter must be the top value, with transported prefix RGF.
private theorem exists_castSucc_of_not_mem (n k : ℕ)
    (p : Fin n → Fin (k + 2)) (c : Fin (k + 2))
    (hπ : IsRGF (n + 1) (k + 2)
      (Fin.snoc (α := fun _ => Fin (k + 2)) p c))
    (hmem : c ∉ Finset.univ.image p) :
    c = Fin.last (k + 1) ∧
      ∃ p' : Fin n → Fin (k + 1),
        p = Fin.castSucc ∘ p' ∧ IsRGF n (k + 1) p' := by
  have hrg_p := rg_init_of_rg_snoc n (k + 2) p c hπ.2
  have himg_eq : Finset.univ.image p =
      Finset.univ.image (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) :=
    image_init_eq_castSucc_image n k p hrg_p (card_image_init_of_not_mem n k p c hπ hmem)
  have hc_last : c = Fin.last (k + 1) := by
    by_contra hne
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact hmem (himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hp : ∀ j : Fin n, ∃ b : Fin (k + 1), b.castSucc = p j := fun j => by
    have hj := Finset.mem_image_of_mem p (Finset.mem_univ j)
    rw [himg_eq] at hj
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hj
  choose p' hp' using hp
  obtain rfl : p = Fin.castSucc ∘ p' := funext fun j => (hp' j).symm
  refine ⟨hc_last, p', rfl, fun b => ?_, fun j => ?_⟩
  · have hb : b.castSucc ∈ Finset.univ.image (Fin.castSucc ∘ p') :=
      himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
    simpa using hb
  · have hj := hrg_p j
    rwa [← Finset.image_image,
      Finset.card_image_of_injective _ (Fin.castSucc_injective _)] at hj

-- No RGFs when length is below block count.
private theorem countRGF_eq_zero_of_lt (N r k : ℕ) (hlt : N < k) :
    countRGF N r k = 0 := by
  unfold countRGF
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun a => ?_⟩
  obtain ⟨π, hsurj, _, _⟩ := a
  have hle : Fintype.card (Fin k) ≤ Fintype.card (Fin N) :=
    Fintype.card_le_of_surjective π hsurj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

private theorem countRGF_zero_eq_zero (r k : ℕ) (hk : 1 ≤ k) :
    countRGF 0 r k = 0 := by
  apply countRGF_eq_zero_of_lt 0 r k
  omega

-- Splitting RGF counts by last letter.
private theorem countRGF_succ_eq_sum (n r k : ℕ) :
    countRGF (n + 1) r k = ∑ c : Fin k, countLast n r k c := by
  simp only [countRGF, countLast, Fintype.card_subtype, ← Finset.filter_filter]
  exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _

-- Converting additive rise conditions to `countLast`.
private theorem card_prefix_eq (m R k : ℕ) (c c' : Fin k) :
    Fintype.card {p : Fin (m + 1) → Fin k //
      Function.Surjective p ∧
        (∀ i : Fin (m + 1),
          (p i).val ≤
            ((Finset.univ.filter fun j : Fin (m + 1) => j < i).image p).card) ∧
        risesCount (m + 1) k p + (if c' < c then 1 else 0) = R ∧
          p (Fin.last m) = c'} =
      (if c' < c then
        (if 1 ≤ R then countLast m (R - 1) k c' else 0)
      else countLast m R k c') := by
  by_cases hlt : c' < c
  · simp only [ite_eq_left hlt]
    by_cases hR : 1 ≤ R
    · rw [ite_eq_left hR]
      unfold countLast
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro p
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, ?_, h4⟩
        omega
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, ?_, h4⟩
        omega
    · rw [ite_eq_right hR]
      have hR0 : R = 0 := by omega
      subst hR0
      rw [Fintype.card_eq_zero_iff]
      refine ⟨?_⟩
      rintro ⟨p, _, _, h3, _⟩
      omega
  · simp only [ite_eq_right hlt]
    unfold countLast
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, ?_, h4⟩
      rw [add_zero] at h3
      exact h3
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, ?_, h4⟩
      rw [add_zero]
      exact h3

-- Converting additive rise conditions to `countRGF` for the new-block case.
private theorem card_extra_eq (m R k : ℕ) :
    Fintype.card {p' : Fin (m + 1) → Fin (k + 1) //
      Function.Surjective p' ∧
        (∀ i : Fin (m + 1),
          (p' i).val ≤
            ((Finset.univ.filter fun j : Fin (m + 1) => j < i).image p').card) ∧
        risesCount (m + 1) (k + 1) p' + 1 = R} =
      (if 1 ≤ R then countRGF (m + 1) (R - 1) (k + 1) else 0) := by
  by_cases hR : 1 ≤ R
  · rw [ite_eq_left hR]
    unfold countRGF
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro p'
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      omega
  · rw [ite_eq_right hR]
    have hR0 : R = 0 := by omega
    subst hR0
    rw [Fintype.card_eq_zero_iff]
    refine ⟨?_⟩
    rintro ⟨p', _, _, h3⟩
    omega

-- Length-one words cannot be `k+2`-RGFs.
private theorem countLast_zero_eq_zero (R k : ℕ) (c : Fin (k + 2)) :
    countLast 0 R (k + 2) c = 0 := by
  unfold countLast
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun a => ?_⟩
  obtain ⟨π, hsurj, _, _, _⟩ := a
  have hle : Fintype.card (Fin (k + 2)) ≤ Fintype.card (Fin 1) :=
    Fintype.card_le_of_surjective π hsurj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- For any `n`, `k`, word `p` of length `n` on `k + 2` letters and letter `c`, the extension of `p`
by `c` is an RGF exactly when `p` is an RGF, or `c` is the top letter and `p` is an RGF on the
`k + 1` lower letters. -/
private theorem isRGF_snoc_iff (n k : ℕ) (p : Fin n → Fin (k + 2)) (c : Fin (k + 2)) :
    IsRGF (n + 1) (k + 2) (Fin.snoc (α := fun _ => Fin (k + 2)) p c) ↔
      IsRGF n (k + 2) p ∨ c = Fin.last (k + 1) ∧
        ∃ p' : Fin n → Fin (k + 1), p = Fin.castSucc ∘ p' ∧ IsRGF n (k + 1) p' := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hmem : c ∈ Finset.univ.image p
    · exact .inl (isRGF_init_of_mem n (k + 2) p c h hmem)
    · exact .inr (exists_castSucc_of_not_mem n k p c h hmem)
  · rintro (h | ⟨rfl, p', rfl, h⟩)
    · exact isRGF_snoc_of_isRGF n (k + 2) p c h
    · exact isRGF_snoc_castSucc_top n k p' h

/-- Cutting off the last letter, for any `m`, `R`, `k` and letter `c`: the RGFs of length `m + 2`
on `k` letters with `R` rises and last letter `c` correspond to the words `p` of length `m + 1`
whose extension by `c` is an RGF and whose rise count, plus one when the last letter of `p` is
below `c`, is `R`. -/
private def initEquiv (m R k : ℕ) (c : Fin k) :
    {π : Fin (m + 2) → Fin k //
      Function.Surjective π ∧
        (∀ i : Fin (m + 2),
          (π i).val ≤
            ((Finset.univ.filter fun j : Fin (m + 2) => j < i).image π).card) ∧
        risesCount (m + 2) k π = R ∧ π (Fin.last (m + 1)) = c} ≃
    {p : Fin (m + 1) → Fin k //
      IsRGF (m + 2) k (Fin.snoc (α := fun _ => Fin k) p c) ∧
        risesCount (m + 1) k p + (if p (Fin.last m) < c then 1 else 0) = R} where
  toFun π := ⟨Fin.init π.1, by
    obtain ⟨π, hsurj, hrg, hrise, rfl⟩ := π
    rw [← risesCount_snoc, Fin.snoc_init_self]
    exact ⟨⟨hsurj, hrg⟩, hrise⟩⟩
  invFun p := ⟨Fin.snoc (α := fun _ => Fin k) p.1 c, p.2.1.1, p.2.1.2,
    (risesCount_snoc m k p.1 c).trans p.2.2, Fin.snoc_last _ _⟩
  left_inv := by
    rintro ⟨π, _, _, _, rfl⟩
    exact Subtype.ext (Fin.snoc_init_self π)
  right_inv p := Subtype.ext (Fin.init_snoc (α := fun _ => Fin k) c p.1)

/-- Splitting by last letter, for any `m`, `R`, `k` and letter `c`: the RGFs `p` of length `m + 1`
on `k` letters whose rise count, plus one when the last letter of `p` is below `c`, is `R`
correspond to the pairs of a letter `c'` and such a `p` ending in `c'`. -/
private def lastLetterEquiv (m R k : ℕ) (c : Fin k) :
    {p : Fin (m + 1) → Fin k //
      IsRGF (m + 1) k p ∧
        risesCount (m + 1) k p + (if p (Fin.last m) < c then 1 else 0) = R} ≃
    Σ c' : Fin k, {p : Fin (m + 1) → Fin k //
      Function.Surjective p ∧
        (∀ i : Fin (m + 1),
          (p i).val ≤
            ((Finset.univ.filter fun j : Fin (m + 1) => j < i).image p).card) ∧
        risesCount (m + 1) k p + (if c' < c then 1 else 0) = R ∧ p (Fin.last m) = c'} where
  toFun p := ⟨p.1 (Fin.last m), p.1, p.2.1.1, p.2.1.2, p.2.2, rfl⟩
  invFun s := ⟨s.2.1, ⟨s.2.2.1, s.2.2.2.1⟩, by
    rw [s.2.2.2.2.2]
    exact s.2.2.2.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_, p, _, _, _, rfl⟩
    rfl

-- Additive count identity when the last letter is not the top.
private theorem countLast_additive_of_ne_top (m R k : ℕ)
    (c : Fin (k + 2)) (hc : c ≠ Fin.last (k + 1)) :
    countLast (m + 1) R (k + 2) c =
      ∑ c' : Fin (k + 2),
        Fintype.card {p : Fin (m + 1) → Fin (k + 2) //
          Function.Surjective p ∧
            (∀ i : Fin (m + 1),
              (p i).val ≤
                ((Finset.univ.filter fun j : Fin (m + 1) => j < i).image p).card) ∧
            risesCount (m + 1) (k + 2) p + (if c' < c then 1 else 0) = R ∧
              p (Fin.last m) = c'} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr ((initEquiv m R (k + 2) c).trans
    ((Equiv.subtypeEquivRight fun p => by simp [isRGF_snoc_iff, hc]).trans
      (lastLetterEquiv m R (k + 2) c)))

-- Additive count identity for the top last letter (with new-block term).
private theorem countLast_additive_of_eq_top (m R k : ℕ) :
    countLast (m + 1) R (k + 2) (Fin.last (k + 1)) =
      (∑ c' : Fin (k + 2),
        Fintype.card {p : Fin (m + 1) → Fin (k + 2) //
          Function.Surjective p ∧
            (∀ i : Fin (m + 1),
              (p i).val ≤
                ((Finset.univ.filter fun j : Fin (m + 1) => j < i).image p).card) ∧
            risesCount (m + 1) (k + 2) p +
              (if c' < Fin.last (k + 1) then 1 else 0) = R ∧
              p (Fin.last m) = c'}) +
        Fintype.card {p' : Fin (m + 1) → Fin (k + 1) //
          Function.Surjective p' ∧
            (∀ i : Fin (m + 1),
              (p' i).val ≤
                ((Finset.univ.filter fun j : Fin (m + 1) => j < i).image p').card) ∧
            risesCount (m + 1) (k + 1) p' + 1 = R} := by
  classical
  rw [← Fintype.card_sigma, ← Fintype.card_congr (lastLetterEquiv m R (k + 2) _),
    Fintype.card_congr (Equiv.ofInjective _ ((Fin.castSucc_injective (k + 1)).comp_left.comp
      (Subtype.val_injective (α := Fin (m + 1) → Fin (k + 1))))),
    ← Fintype.card_subtype_or_disjoint]
  · have hrises : ∀ p' : Fin (m + 1) → Fin (k + 1),
        risesCount (m + 1) (k + 2) (Fin.castSucc ∘ p') +
          (if (Fin.castSucc ∘ p') (Fin.last m) < Fin.last (k + 1) then 1 else 0) =
        risesCount (m + 1) (k + 1) p' + 1 := fun p' =>
      (risesCount_snoc m (k + 2) _ _).symm.trans (risesCount_snoc_castSucc_top m k p')
    refine Fintype.card_congr
      ((initEquiv m R (k + 2) _).trans (Equiv.subtypeEquivRight fun p => ?_))
    rw [isRGF_snoc_iff]
    constructor
    · rintro ⟨h | ⟨-, p', rfl, h⟩, hR⟩
      · exact .inl ⟨h, hR⟩
      · exact .inr ⟨⟨p', h.1, h.2, (hrises p').symm.trans hR⟩, rfl⟩
    · rintro (⟨h, hR⟩ | ⟨⟨p', hsurj, hrg, hR⟩, rfl⟩)
      · exact ⟨.inl h, hR⟩
      · exact ⟨.inr ⟨rfl, p', rfl, hsurj, hrg⟩, (hrises p').trans hR⟩
  · intro r h₁ h₂ p hp
    obtain ⟨p', rfl⟩ := h₂ p hp
    obtain ⟨a, ha⟩ := (h₁ _ hp).1.1 (Fin.last (k + 1))
    exact Fin.castSucc_ne_last _ ha

-- The total series is the sum of per-last-letter series.
private theorem aSeries_eq_sum_bSeries (k : ℕ) (hk : 1 ≤ k) :
    aSeries k = ∑ c : Fin k, bSeries k c := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_aSeries, map_sum]
  simp only [coeff_bSeries]
  by_cases h0 : d 0 = 0
  · have hL : (countRGF (d 0) (d 1) k : ℚ) = 0 := by
      rw [h0, countRGF_zero_eq_zero _ k hk, Nat.cast_zero]
    have hR : (∑ c : Fin k,
        (if d 0 = 0 then (0 : ℚ) else (countLast (d 0 - 1) (d 1) k c : ℚ))) =
        0 := by
      simp only [h0, ite_true, Finset.sum_const_zero]
    rw [hL, hR]
  · have hpos : 1 ≤ d 0 := Nat.one_le_iff_ne_zero.mpr h0
    obtain ⟨n, hn⟩ : ∃ n, d 0 = n + 1 := ⟨d 0 - 1, by omega⟩
    have hne : ¬ d 0 = 0 := h0
    have hsub : d 0 - 1 = n := by omega
    have hsum : (∑ c : Fin k,
        (if d 0 = 0 then (0 : ℚ) else (countLast (d 0 - 1) (d 1) k c : ℚ))) =
        ∑ c : Fin k, (countLast n (d 1) k c : ℚ) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [ite_eq_right hne, hsub]
    rw [hsum, hn]
    have hNat : countRGF (n + 1) (d 1) k =
        ∑ c : Fin k, countLast n (d 1) k c :=
      countRGF_succ_eq_sum n (d 1) k
    rw [hNat, Nat.cast_sum]

/-- The coefficient, at any exponent `d`, of the sum over letters `c'` that appears in both
recurrences for `bSeries (k + 2) c` below, for any `k` and any letter `c`. It is `0` when
`d 0 ≤ 1`. Otherwise it adds over `c'` the number of words of length `d 0 - 1` ending in `c'`
that `countLast` counts, with `d 1 - 1` rises when `c' < c` (no words when `d 1 = 0`) and with
`d 1` rises when `c ≤ c'`. -/
private theorem coeff_sum_X_mul_bSeries (k : ℕ) (c : Fin (k + 2)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (∑ c' : Fin (k + 2),
        (if c' < c then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            bSeries (k + 2) c'
        else
          MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c')) =
      if d 0 ≤ 1 then 0 else
        ((∑ c' : Fin (k + 2),
          (if c' < c then
            (if 1 ≤ d 1 then countLast (d 0 - 2) (d 1 - 1) (k + 2) c' else 0)
          else countLast (d 0 - 2) (d 1) (k + 2) c') : ℕ) : ℚ) := by
  rw [map_sum]
  by_cases h : d 0 ≤ 1
  · have h0 : d 0 - 1 = 0 := by omega
    rw [ite_eq_left h]
    refine Finset.sum_eq_zero fun c' _ => ?_
    split_ifs <;> simp [coeff_X0X1_mul, coeff_X0_mul, coeff_bSeries, sub_single0_eval0,
      sub_add_single_eval0, h0]
  · have h0 : d 0 - 1 ≠ 0 := by omega
    have h1 : 1 ≤ d 0 := by omega
    rw [ite_eq_right h, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    split_ifs <;> simp [coeff_X0X1_mul, coeff_X0_mul, coeff_bSeries, sub_single0_eval0,
      sub_single0_eval1, sub_add_single_eval0, sub_add_single_eval1, Nat.sub_sub, *]

private theorem bSeries_eq_of_ne_top (k : ℕ) (c : Fin (k + 2))
    (hc : c ≠ Fin.last (k + 1)) :
    bSeries (k + 2) c =
      ∑ c' : Fin (k + 2),
        (if c' < c then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            bSeries (k + 2) c'
        else
          MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c') := by
  ext d
  rw [coeff_bSeries, coeff_sum_X_mul_bSeries]
  rcases d 0 with _ | _ | m
  · simp
  · simp [countLast_zero_eq_zero]
  · simp [countLast_additive_of_ne_top m (d 1) k c hc, card_prefix_eq]

private theorem bSeries_eq_of_eq_top (k : ℕ) :
    bSeries (k + 2) (Fin.last (k + 1)) =
      (∑ c' : Fin (k + 2),
        (if c' < Fin.last (k + 1) then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            bSeries (k + 2) c'
        else
          MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c')) +
        MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          aSeries (k + 1) := by
  ext d
  rw [coeff_bSeries, map_add, coeff_sum_X_mul_bSeries, coeff_X0X1_mul, coeff_aSeries,
    sub_add_single_eval0, sub_add_single_eval1]
  rcases d 0 with _ | _ | m
  · simp
  · simp [countLast_zero_eq_zero, countRGF_zero_eq_zero]
  · simp [countLast_additive_of_eq_top, card_prefix_eq, card_extra_eq]

private theorem bSeries_zero (k : ℕ) :
    bSeries (k + 2) 0 =
      MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) := by
  rw [bSeries_eq_of_ne_top k 0 Fin.last_pos.ne]
  have hterm : ∀ c' : Fin (k + 2),
      (if c' < (0 : Fin (k + 2)) then
        MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          bSeries (k + 2) c'
      else MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c') =
      MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c' := by
    intro c'
    rw [ite_eq_right (Fin.not_lt_zero c')]
  calc (∑ c' : Fin (k + 2),
        (if c' < (0 : Fin (k + 2)) then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            bSeries (k + 2) c'
        else MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c'))
      = ∑ c' : Fin (k + 2),
          MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c' := by
        apply Finset.sum_congr rfl
        intro c' _
        exact hterm c'
    _ = MvPowerSeries.X (0 : Fin 2) * ∑ c' : Fin (k + 2), bSeries (k + 2) c' := by
        rw [Finset.mul_sum]
    _ = MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) := by
        rw [aSeries_eq_sum_bSeries (k + 2) (by omega : 1 ≤ k + 2)]

private theorem sum_diff_aux (k n : ℕ) (c p : Fin (k + 2))
    (hc : c.val = n + 1) (hp : p.val = n) :
    (∑ c' : Fin (k + 2),
        (if c' < c then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            bSeries (k + 2) c'
        else MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c')) -
      (∑ c' : Fin (k + 2),
        (if c' < p then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            bSeries (k + 2) c'
        else MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) c')) =
      MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          bSeries (k + 2) p -
        MvPowerSeries.X (0 : Fin 2) * bSeries (k + 2) p := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)
    fun c' _ hne => ?_]
  · rw [ite_eq_left (Fin.lt_def.mpr (by omega) : p < c), ite_eq_right (lt_irrefl p)]
  · have hiff : c' < c ↔ c' < p := by
      have := Fin.val_ne_of_ne hne
      rw [Fin.lt_def, Fin.lt_def]
      omega
    simp only [hiff, sub_self]

private theorem bSeries_succ_of_ne_top (k n : ℕ) (c p : Fin (k + 2))
    (hc : c.val = n + 1) (hp : p.val = n) (hc_top : c ≠ Fin.last (k + 1)) :
    bSeries (k + 2) c = qSeries * bSeries (k + 2) p := by
  have hplast : p ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [hp, Fin.val_last] at hv
    have hcval : c.val = k + 1 + 1 := by omega
    have hlt := c.isLt
    omega
  rw [bSeries_eq_of_ne_top k c hc_top, sub_eq_iff_eq_add.mp (sum_diff_aux k n c p hc hp),
    ← bSeries_eq_of_ne_top k p hplast]
  unfold qSeries
  ring

private theorem bSeries_top_succ (k : ℕ) (p : Fin (k + 2)) (hp : p.val = k) :
    bSeries (k + 2) (Fin.last (k + 1)) =
      qSeries * bSeries (k + 2) p +
        MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          aSeries (k + 1) := by
  have hplast : p ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [hp, Fin.val_last] at hv
    omega
  rw [bSeries_eq_of_eq_top k,
    sub_eq_iff_eq_add.mp (sum_diff_aux k k (Fin.last (k + 1)) p (Fin.val_last _) hp),
    ← bSeries_eq_of_ne_top k p hplast]
  unfold qSeries
  ring

private theorem bSeries_closed_le (k n : ℕ) (hle : n ≤ k) (h : n < k + 2) :
    bSeries (k + 2) ⟨n, h⟩ =
      qSeries ^ n * MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) := by
  induction n with
  | zero =>
    have h0 : (⟨0, h⟩ : Fin (k + 2)) = 0 := Fin.mk_zero
    rw [h0, bSeries_zero k, pow_zero, one_mul]
  | succ m ih =>
    have hm_le : m ≤ k := by omega
    have hm_lt : m < k + 2 := by omega
    have htop : (⟨m + 1, h⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_last] at hv
      omega
    have hsucc := bSeries_succ_of_ne_top k m ⟨m + 1, h⟩ ⟨m, hm_lt⟩ rfl rfl htop
    rw [hsucc, ih hm_le hm_lt, pow_succ']
    ring

private theorem bSeries_top_closed (k : ℕ) :
    bSeries (k + 2) (Fin.last (k + 1)) =
      qSeries ^ (k + 1) * MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) +
        MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          aSeries (k + 1) := by
  have hm_lt : k < k + 2 := by omega
  have htop := bSeries_top_succ k ⟨k, hm_lt⟩ rfl
  have hclosed := bSeries_closed_le k k (le_refl k) hm_lt
  rw [htop, hclosed, pow_succ']
  ring

private theorem aSeries_sum_closed (k : ℕ) :
    aSeries (k + 2) =
      (∑ i ∈ Finset.range (k + 2), qSeries ^ i) *
          MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) +
        MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          aSeries (k + 1) := by
  have hsum := aSeries_eq_sum_bSeries (k + 2) (by omega : 1 ≤ k + 2)
  have hpoint : ∀ c : Fin (k + 2),
      bSeries (k + 2) c =
        qSeries ^ c.val * MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) +
          (if c = Fin.last (k + 1) then
            MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
              aSeries (k + 1)
          else 0) := by
    intro c
    by_cases hc_top : c = Fin.last (k + 1)
    · subst hc_top
      rw [bSeries_top_closed k, ite_eq_left rfl]
      have hval : (Fin.last (k + 1)).val = k + 1 := Fin.val_last _
      rw [hval]
    · have hval_ne : c.val ≠ k + 1 := by
        intro heq
        apply hc_top
        apply Fin.ext
        rw [heq]
        exact (Fin.val_last _).symm
      have hle : c.val ≤ k := by
        have hlt := c.isLt
        omega
      have hclosed := bSeries_closed_le k c.val hle c.isLt
      have heta : (⟨c.val, c.isLt⟩ : Fin (k + 2)) = c := Fin.eta _ _
      rw [heta] at hclosed
      rw [hclosed, ite_eq_right hc_top, add_zero]
  conv_lhs => rw [hsum]
  have hsplit : (∑ c : Fin (k + 2), bSeries (k + 2) c) =
      (∑ c : Fin (k + 2),
        qSeries ^ c.val * MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2)) +
      (∑ c : Fin (k + 2),
        (if c = Fin.last (k + 1) then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            aSeries (k + 1)
        else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    exact hpoint c
  rw [hsplit]
  have hextra : (∑ c : Fin (k + 2),
        (if c = Fin.last (k + 1) then
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            aSeries (k + 1)
        else 0)) =
      MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
        aSeries (k + 1) := by
    rw [Finset.sum_ite_eq']
    simp
  have hgeom_sum : (∑ c : Fin (k + 2),
        qSeries ^ c.val * MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2)) =
      (∑ i ∈ Finset.range (k + 2), qSeries ^ i) *
        MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) := by
    have h1 : (∑ c : Fin (k + 2),
          qSeries ^ c.val * MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2)) =
        (∑ c : Fin (k + 2), qSeries ^ c.val) *
          (MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have h2 : (∑ c : Fin (k + 2), qSeries ^ c.val) =
        ∑ i ∈ Finset.range (k + 2), qSeries ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i => qSeries ^ i) (k + 2)]
    rw [h1, h2]
    ring
  rw [hextra, hgeom_sum]

private theorem aSeries_recurrence_succ (k : ℕ) :
    aSeries (k + 2) * (qSeries ^ (k + 2) - MvPowerSeries.X (1 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
        (1 - MvPowerSeries.X (1 : Fin 2)) * aSeries (k + 1) := by
  have hA := aSeries_sum_closed k
  have hgeom : (1 - qSeries) * (∑ i ∈ Finset.range (k + 2), qSeries ^ i) =
      1 - qSeries ^ (k + 2) :=
    mul_neg_geom_sum qSeries (k + 2)
  have hq : MvPowerSeries.X (0 : Fin 2) * (1 - MvPowerSeries.X (1 : Fin 2)) =
      1 - qSeries := by
    unfold qSeries
    ring
  have hA' : aSeries (k + 2) * (1 - MvPowerSeries.X (1 : Fin 2)) =
      aSeries (k + 2) * (1 - qSeries ^ (k + 2)) +
        MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          (1 - MvPowerSeries.X (1 : Fin 2)) * aSeries (k + 1) := by
    conv_lhs => rw [hA]
    have hcalc : ((∑ i ∈ Finset.range (k + 2), qSeries ^ i) *
            MvPowerSeries.X (0 : Fin 2) * aSeries (k + 2) +
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            aSeries (k + 1)) *
          (1 - MvPowerSeries.X (1 : Fin 2)) =
        (∑ i ∈ Finset.range (k + 2), qSeries ^ i) *
            (MvPowerSeries.X (0 : Fin 2) * (1 - MvPowerSeries.X (1 : Fin 2))) *
            aSeries (k + 2) +
          MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
            (1 - MvPowerSeries.X (1 : Fin 2)) * aSeries (k + 1) := by
      ring
    rw [hcalc, hq]
    have hmid : (∑ i ∈ Finset.range (k + 2), qSeries ^ i) * (1 - qSeries) *
          aSeries (k + 2) =
        aSeries (k + 2) * ((1 - qSeries) *
          (∑ i ∈ Finset.range (k + 2), qSeries ^ i)) := by
      ring
    rw [hmid, hgeom]
  calc aSeries (k + 2) * (qSeries ^ (k + 2) - MvPowerSeries.X (1 : Fin 2))
      = aSeries (k + 2) * (1 - MvPowerSeries.X (1 : Fin 2)) -
          aSeries (k + 2) * (1 - qSeries ^ (k + 2)) := by
        ring
    _ = MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
          (1 - MvPowerSeries.X (1 : Fin 2)) * aSeries (k + 1) := by
        rw [hA']
        ring

private theorem aSeries_recurrence (k : ℕ) (hk : 2 ≤ k) :
    aSeries k * (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) *
        (1 - MvPowerSeries.X (1 : Fin 2)) * aSeries (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  exact aSeries_recurrence_succ m

private theorem countRGF_k1 (N r : ℕ) :
    countRGF N r 1 = (if 1 ≤ N ∧ r = 0 then 1 else 0) := by
  have h := card_k1 N r
  unfold countRGF risesCount at *
  exact h

private theorem eq_single0_iff (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single (0 : Fin 2) (1 : ℕ) ↔ d 0 = 1 ∧ d 1 = 0 := by
  constructor
  · intro h
    rw [h]
    constructor
    · exact Finsupp.single_eq_same
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      exact Finsupp.single_eq_of_ne' hne
  · intro h
    obtain ⟨h0, h1⟩ := h
    apply Finsupp.ext_iff.mpr
    intro i
    fin_cases i
    · change d 0 = Finsupp.single (0 : Fin 2) (1 : ℕ) 0
      rw [h0]
      exact (Finsupp.single_eq_same).symm
    · change d 1 = Finsupp.single (0 : Fin 2) (1 : ℕ) 1
      rw [h1]
      have hne : (0 : Fin 2) ≠ 1 := by decide
      exact (Finsupp.single_eq_of_ne' hne).symm

private theorem aSeries_one_mul :
    aSeries 1 * (1 - MvPowerSeries.X (0 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 2) := by
  ext d
  rw [mul_sub, mul_one, map_sub, mul_comm, coeff_X0_mul, MvPowerSeries.coeff_X]
  simp only [coeff_aSeries, countRGF_k1, eq_single0_iff, sub_single0_eval0, sub_single0_eval1]
  split_ifs <;> first | omega | norm_num

private theorem dOne_eq : qSeries ^ 1 - MvPowerSeries.X (1 : Fin 2) =
    (1 - MvPowerSeries.X (0 : Fin 2)) * (1 - MvPowerSeries.X (1 : Fin 2)) := by
  unfold qSeries
  rw [pow_one]
  ring

private theorem aSeries_one_base :
    aSeries 1 * (qSeries ^ 1 - MvPowerSeries.X (1 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 2) * (1 - MvPowerSeries.X (1 : Fin 2)) := by
  rw [dOne_eq, ← mul_assoc, aSeries_one_mul]

private theorem cancel_D (k : ℕ) (A T : MvPowerSeries (Fin 2) ℚ)
    (hEq : A * (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) =
      T * (qSeries ^ k - MvPowerSeries.X (1 : Fin 2))) :
    A = T := by
  have hD : MvPowerSeries.constantCoeff
      (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) ≠ 0 :=
    dSeries_constCoeff_ne k
  have hcancel : (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) *
      (qSeries ^ k - MvPowerSeries.X (1 : Fin 2))⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ hD
  calc A = A * (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) *
        (qSeries ^ k - MvPowerSeries.X (1 : Fin 2))⁻¹ := by
        rw [mul_assoc, hcancel, mul_one]
    _ = T * (qSeries ^ k - MvPowerSeries.X (1 : Fin 2)) *
        (qSeries ^ k - MvPowerSeries.X (1 : Fin 2))⁻¹ := by
        rw [hEq]
    _ = T := by
        rw [mul_assoc, hcancel, mul_one]

private theorem aSeries_eq_tSeries_aux : ∀ n : ℕ,
    aSeries (n + 1) = tSeries (n + 1) := by
  intro n
  induction n with
  | zero =>
    have hA := aSeries_one_base
    have hT := tSeries_base
    have hEq : aSeries 1 * (qSeries ^ 1 - MvPowerSeries.X (1 : Fin 2)) =
        tSeries 1 * (qSeries ^ 1 - MvPowerSeries.X (1 : Fin 2)) := by
      rw [hA, hT]
    exact cancel_D 1 (aSeries 1) (tSeries 1) hEq
  | succ m ih =>
    have hk : 2 ≤ m + 1 + 1 := by omega
    have hA := aSeries_recurrence (m + 1 + 1) hk
    have hT := tSeries_recurrence (m + 1 + 1) hk
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub] at hA hT
    rw [ih] at hA
    have hEq : aSeries (m + 1 + 1) *
          (qSeries ^ (m + 1 + 1) - MvPowerSeries.X (1 : Fin 2)) =
        tSeries (m + 1 + 1) *
          (qSeries ^ (m + 1 + 1) - MvPowerSeries.X (1 : Fin 2)) := by
      rw [hA, hT]
    exact cancel_D (m + 1 + 1) _ _ hEq

private theorem aSeries_eq_tSeries (k : ℕ) (hk : 1 ≤ k) :
    aSeries k = tSeries k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact aSeries_eq_tSeries_aux n

/--
**Generating function for set partitions by rises.** Fix $k \ge 1$. For $n, r \ge 0$ let
$a_{n,r}$ be the number of words $\pi = \pi_1 \cdots \pi_n$ on the alphabet $\{0, \dots, k-1\}$
that use every letter, satisfy the restricted growth condition that each $\pi_i$ is at most the
number of distinct letters among $\pi_1, \dots, \pi_{i-1}$, and have exactly $r$ rises (the
source's $2$-rises), that is, positions $i < n$ with $\pi_i < \pi_{i+1}$. These words encode the
partitions of $[n]$ into $k$ blocks. Then, in the ring $\mathbb{Q}[[x, y]]$ of formal power
series,
$$\sum_{n, r \ge 0} a_{n,r}\, x^n y^r =
\frac{x^k y^{k-1} (1-y)^k}{\prod_{j=1}^{k} \bigl((1 - x + xy)^j - y\bigr)}.$$

Proves `Wanted` entry `setPartition_twoRise_ordinaryGeneratingFunction`.

Source: Toufik Mansour and Augustine O. Munagi, “Enumeration of Partitions by Long Rises, Levels,
and Descents”, Journal of Integer Sequences 12 (2009), Article 09.1.8, Theorem `thrise2`, lines
505-510, <https://cs.uwaterloo.ca/journals/JIS/VOL12/Munagi/munagi15.tex>.
-/
theorem setPartition_twoRise_ordinaryGeneratingFunction
    (k : ℕ) (hk : 1 ≤ k) :
    let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
    ((fun d : Fin 2 →₀ ℕ =>
        (Fintype.card {π : Fin (d 0) → Fin k //
          Function.Surjective π ∧
            (∀ i : Fin (d 0),
              (π i).val ≤
                ((Finset.univ.filter fun j : Fin (d 0) => j < i).image π).card) ∧
            (Finset.univ.filter fun p : Fin (d 0) × Fin (d 0) =>
              p.2.val = p.1.val + 1 ∧ π p.1 < π p.2).card = d 1} : ℚ)) :
      MvPowerSeries (Fin 2) ℚ) =
      x ^ k * y ^ (k - 1) * ((1 : MvPowerSeries (Fin 2) ℚ) - y) ^ k *
        (∏ j ∈ Finset.Icc 1 k,
          (((1 : MvPowerSeries (Fin 2) ℚ) - x + x * y) ^ j - y))⁻¹ := by
  exact aSeries_eq_tSeries k hk

end MetaMathlibExt
end
