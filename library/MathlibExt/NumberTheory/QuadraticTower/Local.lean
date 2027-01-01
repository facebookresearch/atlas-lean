/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Nonsplit

/-!
# Square classes detected at finite places
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

abbrev Ev (v : PrimeAt K) := v.valuation K

lemma two_pos (v : PrimeAt K) : 0 < Ev v 2 := by simp [Ev, pos_iff_ne_zero]

private lemma two_le (v : PrimeAt K) : Ev v 2 ≤ 1 := by
  simpa only [map_ofNat] using (show Ev v (algebraMap (𝓞 K) K 2) ≤ 1 from
    v.valuation_le_one (K := K) (2 : 𝓞 K))

def Dyadic (v : PrimeAt K) : Prop := Ev v 2 < 1

theorem not_dyadic {v : PrimeAt K} (h : ¬ Dyadic v) : Ev v 2 = 1 :=
  (two_le v).antisymm (not_lt.mp h)

def DyadicSplit (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v : PrimeAt K, Dyadic v → Ev v 2 = WithZero.exp (-1) ∧ Ideal.absNorm v.asIdeal = 2

theorem close_trans (v : PrimeAt K) {x y z : K} {γ : WithZero (Multiplicative ℤ)}
    (h : Ev v (x - y) < γ) (h' : Ev v (y - z) < γ) : Ev v (x - z) < γ := by
  simpa only [sub_add_sub_cancel] using (Ev v).map_add_lt h h'

private theorem val_one (v : PrimeAt K) {x : K} (h : Ev v (x - 1) < 1) : Ev v x = 1 := by
  have he : Ev v (x - 1) < Ev v 1 := by rwa [map_one]
  simpa using (Ev v).map_add_eq_of_lt_right he

theorem close_mul (v : PrimeAt K) {x y a b : K} {γ : WithZero (Multiplicative ℤ)}
    (h : Ev v (x - a) < γ)
    (h' : Ev v (y - b) < γ) (hy : Ev v y = 1) (ha : Ev v a = 1) : Ev v (x * y - a * b) < γ := by
  rw [show x * y - a * b = (x - a) * y + a * (y - b) by ring]
  exact (Ev v).map_add_lt (by rwa [map_mul, hy, mul_one]) (by rwa [map_mul, ha, one_mul])

theorem close_div (v : PrimeAt K) {x y : Kˣ} {γ : WithZero (Multiplicative ℤ)}
    (hy : Ev v (y : K) = 1) :
    Ev v ((↑(x / y) : K) - 1) < γ ↔ Ev v ((x : K) - y) < γ := by
  rw [_root_.Units.val_div_eq_div_val, div_sub_one y.ne_zero, map_div₀, hy, div_one]

private theorem two_sq_le (v : PrimeAt K) : Ev v 2 ^ 2 ≤ 1 := pow_le_one₀ zero_le (two_le _)

def principal (v : PrimeAt K) : Subgroup Kˣ where
  carrier := {x | Ev v ((x : K) - 1) < Ev v 2 ^ 2}
  one_mem' := by simp [pow_pos (two_pos v)]
  mul_mem' := by
    intro x y hx hy
    change Ev v ((x : K) - 1) < _ at hx
    change Ev v ((y : K) - 1) < _ at hy
    simpa only [Set.mem_ofPred_eq, _root_.Units.val_mul, one_mul] using
      close_mul v hx hy (val_one v (hy.trans_le (two_sq_le v))) (map_one (Ev v))
  inv_mem' := by
    intro x hx
    change Ev v ((x : K) - 1) < _ at hx
    change Ev v (↑(x⁻¹) - 1) < _
    rw [← one_div x, close_div v (val_one v (hx.trans_le (two_sq_le v))),
      _root_.Units.val_one, Valuation.map_sub_swap]; exact hx

def locSq (v : PrimeAt K) : Subgroup Kˣ := squares ⊤ ⊔ principal v

theorem sq_loc (v : PrimeAt K) (x : Kˣ) : x ^ 2 ∈ locSq v :=
  (show squares ⊤ ≤ locSq v from le_sup_left) (sq_mem (by trivial))

theorem loc_iff {v : PrimeAt K} {x : Kˣ} : x ∈ locSq v ↔
    ∃ y : Kˣ, Ev v ((↑(x / y ^ 2) : K) - 1) < Ev v 2 ^ 2 := by
  constructor
  · intro h
    obtain ⟨_, ⟨y, _, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup.mp h
    exact ⟨y, by change Ev v (↑(y ^ 2 * z / y ^ 2) - 1) < _; rw [mul_div_cancel_left]; exact hz⟩
  · rintro ⟨y, hy⟩
    exact Subgroup.mem_sup.mpr ⟨y ^ 2, sq_mem (by trivial), _, hy, mul_div_cancel _ _⟩

theorem ord_even_of_loc {v : PrimeAt K} {x : Kˣ} (hx : x ∈ locSq v) : 2 ∣ ord v x := by
  obtain ⟨y, hy⟩ := loc_iff.mp hx
  have ho := (ord_zero_iff _ _).mpr (val_one _ (hy.trans_le (two_sq_le v)))
  rw [ord_div, ord_pow] at ho
  omega

variable (v : PrimeAt K)

abbrev Res (v : PrimeAt K) := 𝓞 K ⧸ v.asIdeal

open Classical in
def approxInt (x : K) : 𝓞 K :=
  if h : Ev v x ≤ 1 then (v.exists_valuation_sub_lt_of_integer h 1).choose else 0

theorem approxInt_spec {x : K} (hx : Ev v x ≤ 1) : Ev v ((approxInt v x : K) - x) < 1 := by
  rw [approxInt, dite_eq_left hx]
  exact (v.exists_valuation_sub_lt_of_integer hx 1).choose_spec

def red (x : K) : Res v := Ideal.Quotient.mk v.asIdeal (approxInt v x)

theorem red_eq {x : K} (hx : Ev v x ≤ 1) {a : 𝓞 K} (h : Ev v ((a : K) - x) < 1) :
    red v x = Ideal.Quotient.mk v.asIdeal a := by
  apply Ideal.Quotient.eq.mpr
  rw [← v.valuation_lt_one_iff_mem (K := K)]
  change Ev v ((approxInt v x : K) - a) < 1
  exact close_trans v (approxInt_spec v hx) (by rwa [Valuation.map_sub_swap])

theorem red_eq_iff {x y : K} (hx : Ev v x ≤ 1) (hy : Ev v y ≤ 1) :
    red v x = red v y ↔ Ev v (x - y) < 1 := by
  constructor
  · intro h
    have hh := Ideal.Quotient.eq.mp h
    rw [← v.valuation_lt_one_iff_mem (K := K)] at hh
    change Ev v ((approxInt v x : K) - approxInt v y) < 1 at hh
    exact close_trans v (y := (approxInt v x : K))
      (by rw [Valuation.map_sub_swap]; exact approxInt_spec v hx)
        (close_trans v hh (approxInt_spec v hy))
  · intro h
    exact red_eq v hx (close_trans v (approxInt_spec v hy) (by rwa [Valuation.map_sub_swap]))

theorem red_int (x : 𝓞 K) : red v (x : K) = Ideal.Quotient.mk v.asIdeal x :=
  red_eq v (v.valuation_le_one _) (by simp)

@[simp] theorem red_one : red v 1 = 1 := by simpa using red_int v 1
@[simp] theorem red_zero : red v 0 = 0 := by simpa using red_int v 0

private theorem red_ne {x : K} (h : Ev v x = 1) : red v x ≠ 0 := by
  rw [← red_zero v, ne_eq, red_eq_iff v h.le (by simp), sub_zero, h]
  exact lt_irrefl _

private theorem val_approxInt {x : K} (hx : Ev v x = 1) : Ev v (approxInt v x : K) = 1 := by
  have h := approxInt_spec v hx.le
  have hi : Ev v ((approxInt v x : K) - x) < Ev v x := h.trans_eq hx.symm
  rw [← sub_add_cancel (approxInt v x : K) x, Valuation.map_add_eq_of_lt_right _ hi, hx]

theorem red_mul {x y : K} (hx : Ev v x = 1) (hy : Ev v y = 1) :
    red v (x * y) = red v x * red v y := by
  have he : Ev v (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]
  change _ = Ideal.Quotient.mk v.asIdeal _ * Ideal.Quotient.mk v.asIdeal _
  rw [← map_mul]
  apply red_eq v he.le
  exact close_mul v (approxInt_spec v hx.le) (approxInt_spec v hy.le) (val_approxInt v hy) hx

private theorem red_unit_surj (a : Res v) (ha : a ≠ 0) : ∃ y : Kˣ, Ev v (y :
    K) = 1 ∧ red v y = a := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hb : Ev v (b : K) = 1 := v.valuation_eq_one_iff_notMem.mpr
    (fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have h0 : (b : K) ≠ 0 := by intro h; rw [h, map_zero] at hb; exact zero_ne_one hb
  exact ⟨_root_.Units.mk0 _ h0, hb, red_int v b⟩

theorem red_sq_iff {x : Kˣ} (hv : ¬ Dyadic v) (hx : Ev v (x : K) = 1) :
    x ∈ locSq v ↔ IsSquare (red v x) := by
  rw [loc_iff]
  constructor
  · rintro ⟨y, hy⟩
    rw [not_dyadic hv, one_pow] at hy
    have he := (ord_zero_iff _ _).mpr (val_one _ hy)
    rw [ord_div, ord_pow, (ord_zero_iff _ _).mpr hx] at he
    have hy1 := (ord_zero_iff v y).mp (by omega)
    have hy2 : Ev v (↑(y ^ 2) : K) = 1 := by simp [hy1]
    refine ⟨red v y, ?_⟩
    rw [← red_mul v hy1 hy1, ← sq, ← _root_.Units.val_pow_eq_pow_val,
      red_eq_iff v hx.le hy2.le]
    exact (close_div v hy2).mp hy
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h => red_ne v hx (by rw [ha, h, zero_mul])
    obtain ⟨y, hy, rfl⟩ := red_unit_surj v a ha0
    have hy2 : Ev v (↑(y ^ 2) : K) = 1 := by simp [hy]
    refine ⟨y, ?_⟩
    rw [not_dyadic hv, one_pow, close_div v hy2, ← red_eq_iff v hx.le hy2.le,
      _root_.Units.val_pow_eq_pow_val, sq, red_mul v hy hy]
    exact ha

end NumberField.QuadraticTower.Internal
