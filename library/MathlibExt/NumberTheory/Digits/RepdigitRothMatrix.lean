/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RothAuxiliary
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Tactic

/-!
# Residue equations for reciprocal arguments

For each low index impose one equation killing its coefficient and one equation
per residue class of the complementary degree modulo the power exponent. The
latter equations permit a binomial shift at any integral root modulo a power of ten.
-/

noncomputable section

open Finset MathlibExt.NumberTheory.RothAuxiliary

namespace MathlibExt.NumberTheory.NearRepdigit

variable {m : ℕ} {r : Fin m → ℕ}

/-- The multi-indices with each coordinate bounded by its prescribed degree. -/
public abbrev Box (r : Fin m → ℕ) := ∀ i, Fin (r i + 1)

/-- The natural coordinates of an index in the degree box. -/
@[expose] public def coords (j : Box r) : Fin m → ℕ := fun i ↦ j i

/-- The sum of the coordinates divided by their respective degrees. -/
@[expose] public def weight (r e : Fin m → ℕ) : ℝ := ∑ i, (e i : ℝ) / r i

/-- The cut between low and high indices in dimension m. -/
@[expose] public def threshold (m : ℕ) : ℝ := (m : ℝ) * (1 / 2 - 1 / 100)

/-- Total complementary degree in a box. -/
@[expose] public def gap (j : Box r) : ℕ := ∑ i, (r i - (j i : ℕ))

/-- The binomial factor in a Hasse evaluation of a monomial. -/
@[expose] public def chooseProd (j : Box r) (e : Fin m → ℕ) : ℤ :=
  ∏ i, (Nat.choose (j i) (e i) : ℤ)

/-- The product of the bounds from `Nat.choose_le_two_pow` over a degree box. -/
public lemma chooseProd_bound (j : Box r) (e : Fin m → ℕ) :
    (chooseProd j e).natAbs ≤ 2 ^ (∑ i, r i) := by
  rw [chooseProd, Int.natAbs_prod, ← prod_pow_eq_pow_sum]
  refine prod_le_prod fun i _ ↦ ?_
  simpa using (Nat.choose_le_two_pow (j i) (e i)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (j i).isLt))

/-- Matrix entry obtained by reducing the complementary power using the
relation Y^l = C and retaining only the residue s. -/
@[expose] public def residueEntry (C : ℤ) {l : ℕ} (h : Box r) (s : Fin l) (j : Box r) : ℤ :=
  if gap j % l = s.val then chooseProd j (coords h) * C ^ (gap j / l) else 0

/-- A nonzero array on the high indices satisfying the low residue equations. -/
public structure Coefficients (r : Fin m → ℕ) (l : ℕ) (C : ℤ) where
  /-- Integral coefficients indexed by the degree box. -/
  coeff : Box r → ℤ
  /-- At least one coefficient is nonzero. -/
  ne_zero : coeff ≠ 0
  /-- Bound for the sum of the absolute values. -/
  bound : (∑ j, (coeff j).natAbs) ≤ (8 * C.natAbs) ^ (∑ i, r i)
  /-- Every nonzero coefficient has high index. -/
  support : ∀ j, coeff j ≠ 0 → threshold m ≤ weight r (coords j)
  /-- The shift vanishes separately in each residue at every low index. -/
  residue : ∀ h, weight r (coords h) < threshold m →
    ∀ s : Fin l, ∑ j, residueEntry C h s j * coeff j = 0

attribute [local instance] Matrix.seminormedAddCommGroup

/-- With positive row count at most half the column count and entries bounded by H ≥ 1,
`Int.Matrix.exists_ne_zero_int_vec_norm_le` gives an integral kernel vector of
ℓ¹ norm at most the square of the column count times H. -/
private lemma short_kernel {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℤ)
    {H : ℕ} (hH : 1 ≤ H) (hM : 0 < Fintype.card I)
    (hMN : 2 * Fintype.card I ≤ Fintype.card J) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    ∃ c : J → ℤ, c ≠ 0 ∧ A.mulVec c = 0 ∧
      (∑ j, (c j).natAbs) ≤ Fintype.card J * (Fintype.card J * H) := by
  let M := Fintype.card I
  let N := Fintype.card J
  have hlt : M < N := by unfold M N; omega
  obtain ⟨c, hc, hk, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hM
  have he : (M : ℝ) / (N - (M : ℝ)) ≤ 1 := by
    have h : (2 : ℝ) * M ≤ N := by exact_mod_cast hMN
    apply (div_le_one (sub_pos.mpr (by exact_mod_cast hlt : (M : ℝ) < N))).mpr
    linarith
  have hb : (1 : ℝ) ≤ (N : ℝ) * max 1 ‖A‖ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.zero_lt_of_lt hlt) (le_max_left _ _)
  have ha : max 1 ‖A‖ ≤ (H : ℝ) := by
    refine max_le (by exact_mod_cast hH) ((Matrix.norm_le_iff (by positivity)).mpr ?_)
    intro i j
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hA i j
  have hc' : ‖c‖ ≤ (N : ℝ) * H := by
    apply hnorm.trans
    apply (Real.rpow_le_rpow_of_exponent_le hb he).trans
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  refine ⟨c, hc, hk, ?_⟩
  have hs : ((∑ j, (c j).natAbs : ℕ) : ℝ) ≤ (N : ℝ) * (N * (H : ℝ)) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ j, ‖c j‖ := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
        norm_num
      _ ≤ (N : ℝ) * ‖c‖ := by simpa [N, nsmul_eq_mul] using Pi.sum_norm_apply_le_norm c
      _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)
  exact_mod_cast hs

/-- For nonzero C and positive dimension and degrees, the size condition
l + 1 ≤ 2m/100² gives a bounded solution of the residue equations, by
`low_index_card_bounds` and `Int.Matrix.exists_ne_zero_int_vec_norm_le`. -/
public theorem exists_coefficients {l : ℕ} {C : ℤ} (hC : C ≠ 0) (hm : 0 < m)
    (hr : ∀ i, 0 < r i) (hparam : ((l + 1 : ℕ) : ℝ) ≤ 2 * m * (1 / 100 : ℝ) ^ 2) :
    Nonempty (Coefficients r l C) := by
  classical
  let low := univ.filter fun h : Box r ↦ weight r (coords h) < threshold m
  let I := ↥low × Option (Fin l)
  let A : Matrix I (Box r) ℤ := Matrix.of fun row j ↦
    match row.2 with
    | none => if row.1.val = j then 1 else 0
    | some s => residueEntry C row.1.val s j
  obtain ⟨hrows, hcols⟩ := low_index_card_bounds hr hm (by norm_num) hparam
  have hcard : Fintype.card I = low.card * (l + 1) := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_coe]
  have hpos : 0 < Fintype.card I := by
    rw [hcard]
    let z : Box r := fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩
    refine Nat.mul_pos (card_pos.mpr ⟨z, ?_⟩) (Nat.zero_lt_succ _)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simp only [z, weight, coords, Nat.cast_zero, zero_div, sum_const_zero, threshold]
    exact mul_pos (Nat.cast_pos.mpr hm) (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 100)
  have hc : 0 < C.natAbs := Int.natAbs_pos.mpr hC
  let H := (2 * C.natAbs) ^ (∑ i, r i)
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have ha : ∀ i j, (A i j).natAbs ≤ H := by
    rintro ⟨h, _ | s⟩ j
    · change (if h.val = j then (1 : ℤ) else 0).natAbs ≤ H
      split <;> simp [hH]
    · change (residueEntry C h.val s j).natAbs ≤ H
      unfold residueEntry
      split
      · unfold H
        rw [Int.natAbs_mul, Int.natAbs_pow, mul_pow]
        exact Nat.mul_le_mul (chooseProd_bound j _) (Nat.pow_le_pow_right hc
          ((Nat.div_le_self _ _).trans (sum_le_sum fun _ _ ↦ Nat.sub_le _ _)))
      · simp
  obtain ⟨c, hc', hk, hb⟩ := short_kernel A hH hpos (by rw [hcard]; exact hrows) ha
  refine ⟨c, hc', hb.trans ?_, ?_, ?_⟩
  · apply (Nat.mul_le_mul hcols (Nat.mul_le_mul_right H hcols)).trans
    unfold H
    rw [← mul_pow, ← mul_pow, show 2 * (2 * (2 * C.natAbs)) = 8 * C.natAbs by ring]
  · intro h hh
    by_contra! hw
    have hu : h ∈ low := mem_filter.mpr ⟨mem_univ _, hw⟩
    have he := congrFun hk (⟨h, hu⟩, none)
    change (∑ j, (if h = j then (1 : ℤ) else 0) * c j) = 0 at he
    exact hh (by simpa using he)
  · intro h hw s
    exact congrFun hk (⟨h, mem_filter.mpr ⟨mem_univ _, hw⟩⟩, some s)

end MathlibExt.NumberTheory.NearRepdigit
