/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.House
import MathlibExt.NumberTheory.SmallHouseAboveTwo.MinusEstimate
import MathlibExt.NumberTheory.SmallHouseAboveTwo.MinusFactors
import MathlibExt.NumberTheory.SmallHouseAboveTwo.PlusEstimate

/-!
# The Frobenius case

Let `β` be an algebraic integer in the maximal real subfield of a number field `K` with
`2 < house β ≤ √(663 / 125)`, let `σ` be an automorphism of `K` and let `e = 1` or `e = -1`. If
`((β ^ 2 - 2) ^ 2 - 2 - e σ (β ^ 2 - 2)) / 4` is an algebraic integer, then `house β` is one of the
five numbers of `IsExceptionalHouse` (`isExceptionalHouse_of_frobenius`). The module also proves
that some embedding attains the house (`exists_embedding_house_eq`), that `φ β ^ 2 = ‖φ β‖ ^ 2` on
the maximal real subfield (`embedding_sq_eq`), and two facts on algebraic integers with small
conjugates (`eq_zero_of_forall_norm_lt_one`, `eq_zero_or_sq_eq_one`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo

open NumberField

/-! ### The five numbers -/

/-- `IsExceptionalHouse h` says that `h` is one of the five numbers $(\sqrt 7 + \sqrt 3) / 2$,
$\sqrt 5$, $1 + 2 \cos(2\pi/7)$, $(1 + \sqrt 5) / \sqrt 2$ and $(1 + \sqrt{13}) / 2$. -/
def IsExceptionalHouse (h : ℝ) : Prop :=
  h = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨ h = Real.sqrt 5 ∨
  h = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
  h = (1 + Real.sqrt 5) / Real.sqrt 2 ∨ h = (1 + Real.sqrt 13) / 2

section
variable {K : Type*} [Field K] [NumberField K]
  {β : K} (hi : IsIntegral ℤ β) (hr : β ∈ maximalRealSubfield K)
  (hb : 2 < house β ∧ house β ≤ Real.sqrt (663 / 125))

/-! ### Conjugates and the house -/

/-- Some complex embedding `φ` of `K` attains the house of `x`: `house x = ‖φ x‖`. -/
lemma exists_embedding_house_eq (x : K) : ∃ φ : K →+* ℂ, house x = ‖φ x‖ := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ]
  exact ⟨φ, rfl⟩

/-- An algebraic integer `x` of `K` with `‖φ x‖ < 1` for every complex embedding `φ` is `0`. -/
lemma eq_zero_of_forall_norm_lt_one (x : K) (hx : IsIntegral ℤ x)
    (h : ∀ φ : K →+* ℂ, ‖φ x‖ < 1) : x = 0 := by
  obtain ⟨φ, e⟩ := exists_embedding_house_eq x
  by_contra ne
  exact (not_lt_of_ge (one_le_house_of_isIntegral hx ne)) (e ▸ h φ : house x < 1)

omit [NumberField K] in
private lemma isIntegral_two : IsIntegral ℤ (2 : K) := by
  simpa using (isIntegral_intCast (R := ℤ) (B := K) 2)

omit [NumberField K] in
private lemma isIntegral_three : IsIntegral ℤ (3 : K) := by
  simpa using (isIntegral_intCast (R := ℤ) (B := K) 3)

/-- Let `x` be an algebraic integer of `K` such that, for every complex embedding `φ`, `φ x` is a
real number `a` with `|a| ≤ 4 / 3`. Then `x = 0` or `x ^ 2 = 1`. -/
lemma eq_zero_or_sq_eq_one (x : K) (hx : IsIntegral ℤ x)
    (h : ∀ φ : K →+* ℂ, ∃ a : ℝ, φ x = a ∧ |a| ≤ 4 / 3) :
    x = 0 ∨ x ^ 2 = 1 := by
  have eq : x * (x ^ 2 - 1) ^ 2 = 0 := by
    apply eq_zero_of_forall_norm_lt_one _ (hx.mul (((hx.pow 2).sub isIntegral_one).pow 2))
    intro φ
    obtain ⟨a, ha, hb'⟩ := h φ
    rw [map_mul, map_pow, map_sub, map_pow, map_one, ha]
    norm_cast
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
    have h₀ := abs_nonneg a
    have h₁ : a ^ 2 ≤ 16 / 9 := by nlinarith [sq_abs a]
    by_cases ht : |a| ≤ 1
    · have hs : (a ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
      rcases ht.eq_or_lt with he | hl
      · have he' : a ^ 2 = 1 := by nlinarith [sq_abs a]
        norm_num [he']
      · nlinarith [mul_le_mul_of_nonneg_left hs h₀]
    · have hs : (a ^ 2 - 1) ^ 2 ≤ (7 / 9 : ℝ) ^ 2 := by
        have : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left hs h₀]
  simpa [sub_eq_zero] using eq

omit [NumberField K] in
/-- If `β` lies in the maximal real subfield of `K`, then `φ β ^ 2 = ‖φ β‖ ^ 2` for every complex
embedding `φ`. -/
lemma embedding_sq_eq (hr : β ∈ maximalRealSubfield K) (φ : K →+* ℂ) :
    φ β ^ 2 = ((‖φ β‖ ^ 2 : ℝ) : ℂ) := by
  have h := Complex.conj_eq_iff_re.mp ((mem_maximalRealSubfield_iff β).mp hr φ)
  rw [← h, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]

/-! ### Weighted products that vanish -/

/-- Let `σ` be an automorphism of `K`, let `w` be a positive real function on the complex embeddings
of `K` and let `x` be an algebraic integer with `‖φ x‖ * w φ < w (φ ∘ σ)` for every embedding `φ`.
Then `x = 0`. -/
private lemma eq_zero_of_weighted_lt (σ : K ≃+* K) (x : K) (hx : IsIntegral ℤ x)
    (w : (K →+* ℂ) → ℝ) (hw : ∀ φ, 0 < w φ)
    (h : ∀ φ : K →+* ℂ, ‖φ x‖ * w φ < w (φ.comp σ.toRingHom)) : x = 0 := by
  classical
  let f : Equiv.Perm (K →+* ℂ) :=
    { toFun := fun φ => φ.comp σ.toRingHom
      invFun := fun φ => φ.comp σ.symm.toRingHom
      left_inv := by intro φ; ext a; simp
      right_inv := by intro φ; ext a; simp }
  by_contra ne
  have aux (n : ℕ) : ∃ y : K, IsIntegral ℤ y ∧ y ≠ 0 ∧
      ∀ φ : K →+* ℂ, ‖φ y‖ * w φ < w ((f ^ (n + 1)) φ) := by
    induction n with
    | zero => exact ⟨x, hx, ne, by rw [zero_add, pow_one]; exact h⟩
    | succ n ih =>
      obtain ⟨y, hiy, hny, hy⟩ := ih
      have hiσ : IsIntegral ℤ (σ y) := hiy.map σ.toIntAlgEquiv
      refine ⟨σ y * x, hiσ.mul hx, mul_ne_zero ((map_ne_zero_iff σ σ.injective).mpr hny) ne, ?_⟩
      intro φ
      rw [map_mul, norm_mul, mul_assoc, pow_succ f (n + 1), Equiv.Perm.mul_apply]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h φ).le (norm_nonneg _)) (hy (f φ))
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite f)
  obtain ⟨y, hiy, hny, hy⟩ := aux (n - 1)
  apply hny
  apply eq_zero_of_forall_norm_lt_one _ hiy
  intro φ
  have g := hy φ
  rw [Nat.sub_add_cancel hn, he, Equiv.Perm.one_apply] at g
  exact lt_of_mul_lt_mul_right (by simpa using g : ‖φ y‖ * w φ < 1 * w φ) (hw φ).le

/-- `InRange x` says that `-2 ≤ x ≤ 413 / 125`. -/
private def InRange (x : ℝ) := -2 ≤ x ∧ x ≤ 413 / 125

omit [NumberField K] in
/-- If `u` and `z` are algebraic integers, then so are `plusProduct u z` and `minusProduct u z`. -/
private lemma isIntegral_plusProduct_minusProduct {u z : K} (hu : IsIntegral ℤ u)
    (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (plusProduct u z) ∧ IsIntegral ℤ (minusProduct u z) := by
  unfold plusProduct minusProduct
  constructor <;> repeat' first
    | assumption
    | exact isIntegral_one
    | exact isIntegral_two
    | apply IsIntegral.mul
    | apply IsIntegral.sub
    | apply IsIntegral.add

/-- Let `x` and `z` be algebraic integers and `σ` an automorphism of `K`, let `φ x = u φ` with
`InRange (u φ)` for every complex embedding `φ`, and let `z = (x ^ 2 - 2 - σ x) / 4`. Then `z = 0`,
`z = 1`, `z - x + 1 = 0`, `1 + (z - 1) (z - x) = 0` or `z (z - x + 1) - 1 = 0`. -/
private lemma plusProduct_factor_eq_zero {x z : K} (hi : IsIntegral ℤ x) (hz : IsIntegral ℤ z)
    (σ : K ≃+* K) (u : (K →+* ℂ) → ℝ) (hu : ∀ φ, InRange (u φ))
    (he : ∀ φ : K →+* ℂ, φ x = (u φ : ℂ)) (eq : z = (x ^ 2 - 2 - σ x) / 4) :
    z = 0 ∨ z = 1 ∨ z - x + 1 = 0 ∨ 1 + (z - 1) * (z - x) = 0 ∨ z * (z - x + 1) - 1 = 0 := by
  have hp (φ) : 0 < plusWeight (u φ) :=
    (abs_nonneg _).trans_lt (abs_plusProduct_mul_lt (hu φ) (hu φ))
  have h := (isIntegral_plusProduct_minusProduct hi hz).1
  have hF : plusProduct x z = 0 := by
    apply eq_zero_of_weighted_lt σ _ h (fun φ => plusWeight (u φ)) hp
    intro φ
    let ψ := φ.comp σ.toRingHom
    have he' : φ (σ x) = (u ψ : ℂ) := he ψ
    have H := abs_plusProduct_mul_lt (hu φ) (hu ψ)
    rw [abs_mul, abs_of_pos (hp φ)] at H
    have hmap : φ (plusProduct x z) = (↑(plusProduct (u φ) ((u φ ^ 2 - 2 - u ψ) / 4)) : ℂ) := by
      unfold plusProduct
      simp only [eq, map_mul, map_div₀, map_pow, map_one, map_ofNat, map_add, map_sub, he, he']
      push_cast; ring
    rw [hmap, Complex.norm_real, Real.norm_eq_abs]
    exact H
  simp only [plusProduct, mul_eq_zero, sub_eq_zero] at hF
  simp only [sub_eq_zero]
  tauto

/-- Let `x` and `z` be algebraic integers and `σ` an automorphism of `K`, let `φ x = u φ` with
`InRange (u φ)` for every complex embedding `φ`, and let `z = (x ^ 2 - 2 + σ x) / 4`. Then `z = 0`,
`z = 1`, `z - x + 1 = 0`, `1 + (z - 1) (z - x) = 0`, `z (z - x) + x - 2 = 0` or
`1 + z + (z - x) z (z ^ 2 - z - 1) = 0`. -/
private lemma minusProduct_factor_eq_zero {x z : K} (hi : IsIntegral ℤ x) (hz : IsIntegral ℤ z)
    (σ : K ≃+* K) (u : (K →+* ℂ) → ℝ) (hu : ∀ φ, InRange (u φ))
    (he : ∀ φ : K →+* ℂ, φ x = (u φ : ℂ)) (eq : z = (x ^ 2 - 2 + σ x) / 4) :
    z = 0 ∨ z = 1 ∨ z - x + 1 = 0 ∨ 1 + (z - 1) * (z - x) = 0 ∨
    z * (z - x) + x - 2 = 0 ∨ 1 + z + (z - x) * z * (z * z - z - 1) = 0 := by
  have hp (φ) : 0 < minusWeight (u φ) :=
    (abs_nonneg _).trans_lt (abs_minusProduct_mul_lt (hu φ) (hu φ))
  have hJ : minusProduct x z = 0 := by
    apply eq_zero_of_weighted_lt σ _ (isIntegral_plusProduct_minusProduct hi hz).2
      (fun φ => minusWeight (u φ)) hp
    intro φ
    let ψ := φ.comp σ.toRingHom
    have he' : φ (σ x) = (u ψ : ℂ) := he ψ
    have h := abs_minusProduct_mul_lt (hu φ) (hu ψ)
    rw [abs_mul, abs_of_pos (hp φ)] at h
    have hmap : φ (minusProduct x z) = (↑(minusProduct (u φ) ((u φ ^ 2 - 2 + u ψ) / 4)) : ℂ) := by
      unfold minusProduct
      simp only [eq, map_mul, map_div₀, map_pow, map_one, map_ofNat, map_add, map_sub, he, he']
      push_cast; ring
    rw [hmap, Complex.norm_real, Real.norm_eq_abs]
    exact h
  simp only [minusProduct, mul_eq_zero, sub_eq_zero] at hJ
  simp only [sub_eq_zero]
  tauto

/-! ### Equations for the house -/

/-- If `2 < h` and `h ^ 2 - 2 = 3`, then `IsExceptionalHouse h`. -/
private lemma isExceptionalHouse_sqrt_five {h : ℝ} (hh : 2 < h)
    (e : h ^ 2 - 2 = 3) : IsExceptionalHouse h := by
  right; left
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- If `2 < h` and `(h ^ 2 - 2) ^ 2 - 3 (h ^ 2 - 2) - 1 = 0`, then `IsExceptionalHouse h`. -/
private lemma isExceptionalHouse_sqrt_thirteen {h : ℝ} (hh : 2 < h) (e : (h ^ 2 - 2) ^ 2 - 3 *
    (h ^ 2 - 2) - 1 = 0) :
    IsExceptionalHouse h := by
  right; right; right; right
  have g : (h ^ 2 - h - 3) * (h ^ 2 + h - 3) = 0 := by linear_combination e
  have hg := (mul_eq_zero.mp g).resolve_right (by nlinarith)
  nlinarith [Real.sqrt_nonneg 13, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]

/-- If `2 < h` and `(h ^ 2 - 2) ^ 2 - (h ^ 2 - 2) - 5 = 0`, then `IsExceptionalHouse h`. -/
private lemma isExceptionalHouse_sqrt_twentyone {h : ℝ} (hh : 2 < h)
    (e : (h ^ 2 - 2) ^ 2 - (h ^ 2 - 2) - 5 = 0) :
    IsExceptionalHouse h := by
  left
  have g : (h ^ 2 - 5 / 2) ^ 2 = ((Real.sqrt 7 * Real.sqrt 3) / 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sq_sqrt
      (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  have he := (sq_eq_sq₀ (by nlinarith : 0 ≤ h ^ 2 - 5 / 2) (by positivity)).mp g
  apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ### Frobenius data -/

/-- Data for the Frobenius case: algebraic integers `x` and `z` of `K`, an automorphism `σ` of `K`,
a real number `h > 2`, real functions `u` and `t` on the complex embeddings with `φ x = u φ`,
`φ z = t φ`, `InRange (u φ)` and `u φ ≤ h ^ 2 - 2` for every embedding `φ`, and an embedding `top`
with `u top = h ^ 2 - 2`. -/
private structure FrobeniusData (K : Type*) [Field K] where
  x : K
  z : K
  σ : K ≃+* K
  h : ℝ
  u : (K →+* ℂ) → ℝ
  t : (K →+* ℂ) → ℝ
  hi : IsIntegral ℤ x
  hz : IsIntegral ℤ z
  hx : ∀ φ : K →+* ℂ, φ x = (u φ : ℂ)
  ht : ∀ φ : K →+* ℂ, φ z = (t φ : ℂ)
  hu : ∀ φ, InRange (u φ)
  hh : 2 < h
  hmax : ∀ φ, u φ ≤ h ^ 2 - 2
  top : K →+* ℂ
  eq : u top = h ^ 2 - 2

/-- The embedding `φ ∘ σ`. -/
private def FrobeniusData.next (o : FrobeniusData K) (φ : K →+* ℂ) := φ.comp o.σ.toRingHom

omit [NumberField K] in
/-- `2 < u top`. -/
private lemma FrobeniusData.two_lt_u_top (o : FrobeniusData K) : 2 < o.u o.top := by
    rw [o.eq]; nlinarith [o.hh]

omit [NumberField K] in
/-- If `P (u (next φ))` holds for every embedding `φ`, then `P (u ψ)` holds for every embedding `ψ`.
-/
private lemma FrobeniusData.forall_of_forall_next (o : FrobeniusData K) (P : ℝ → Prop)
    (h : ∀ φ, P (o.u (o.next φ))) :
    ∀ ψ, P (o.u ψ) := by
  intro ψ
  have e : o.next (ψ.comp o.σ.symm.toRingHom) = ψ := by ext a; simp [FrobeniusData.next]
  exact e ▸ h (ψ.comp o.σ.symm.toRingHom)

/-- If `y` is an algebraic integer with `φ y = f φ` and `|f φ| < 1` for every embedding `φ`, then
`f φ = 0` for every `φ`. -/
private lemma forall_eq_zero_of_abs_lt_one {y : K} {f : (K →+* ℂ) → ℝ} (hi : IsIntegral ℤ y)
    (he : ∀ φ : K →+* ℂ, φ y = (f φ : ℂ)) (hb : ∀ φ, |f φ| < 1) : ∀ φ, f φ = 0 := by
  have hy := eq_zero_of_forall_norm_lt_one y hi fun φ => by
    rw [he, Complex.norm_real, Real.norm_eq_abs]; exact hb φ
  intro φ
  apply Complex.ofReal_injective; rw [← he, hy, map_zero, Complex.ofReal_zero]

/-- If `y` is an algebraic integer with `φ y = f φ` and `|f φ| ≤ 4 / 3` for every embedding `φ`,
then each `f φ` is `0`, `1` or `-1`. -/
private lemma forall_eq_zero_or_one_or_neg_one {y : K} {f : (K →+* ℂ) → ℝ}
    (hi : IsIntegral ℤ y)
    (he : ∀ φ : K →+* ℂ, φ y = (f φ : ℂ)) (hb : ∀ φ, |f φ| ≤ 4 / 3) :
    ∀ φ, f φ = 0 ∨ f φ = 1 ∨ f φ = -1 := by
  have hy := eq_zero_or_sq_eq_one y hi fun φ => ⟨f φ, he φ, hb φ⟩
  intro φ
  have g := he φ
  rcases hy with h | h
  · left; rw [h, map_zero] at g; norm_cast at g; exact g.symm
  · right
    have e := congrArg φ h
    rw [map_pow, map_one, g] at e
    have : f φ ^ 2 = 1 := by exact_mod_cast e
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (this.trans (one_pow 2).symm)

/-- `u (next φ) = u φ ^ 2 - 2 - 4 t φ` for every embedding `φ`. -/
private def PlusRelation (o : FrobeniusData K) : Prop := ∀ φ, o.u (o.next φ) = o.u φ ^ 2 - 2 - 4 *
    o.t φ
/-- `u (next φ) = 4 t φ + 2 - u φ ^ 2` for every embedding `φ`. -/
private def MinusRelation (o : FrobeniusData K) : Prop := ∀ φ, o.u (o.next φ) = 4 * o.t φ +
    2 - o.u φ ^ 2

/-! ### Factors under the plus relation -/

/-- Under `PlusRelation`, `z = 1` gives `IsExceptionalHouse h`. -/
private lemma plus_of_z_eq_one (o : FrobeniusData K) (p : PlusRelation o)
    (e : o.z = 1) : IsExceptionalHouse o.h := by
  have f (φ) : o.u (o.next φ) = o.u φ ^ 2 - 6 := by
    have g := o.ht φ
    rw [e, map_one] at g; replace g := congrArg Complex.re g; norm_num at g; linarith [p φ]
  have hu (φ) : 2 ≤ o.u φ := by
    have h₀ := (o.hu φ).1
    have h₁ := (o.hu (o.next φ)).1
    by_contra! h
    have he : o.u φ = -2 := by nlinarith [f φ]
    have g := o.hx φ
    rw [he, Complex.ofReal_neg, Complex.ofReal_ofNat] at g
    have eq : o.x = -2 := φ.injective (by rw [g, map_neg, map_ofNat])
    have g' := o.hx o.top
    rw [eq, map_neg, map_ofNat] at g'
    replace g' := congrArg Complex.re g'; norm_num at g'; linarith [o.two_lt_u_top]
  have hv := o.forall_of_forall_next (fun a => a ≥ 2) (fun φ => hu (o.next φ))
  have hs (φ) : |o.u φ - 3| < 1 := by
    have hg := (o.hu (o.next φ)).2
    apply abs_lt.mpr
    constructor <;> nlinarith [hu φ, hv (o.next φ), f φ]
  have hf := forall_eq_zero_of_abs_lt_one (f := fun φ => o.u φ - 3) (o.hi.sub isIntegral_three)
    (fun φ => by rw [map_sub, map_ofNat, o.hx]; push_cast; rfl) hs o.top
  exact isExceptionalHouse_sqrt_five o.hh (by linarith [o.eq])

/-- Under `PlusRelation`, `z - x + 1 = 0` gives `IsExceptionalHouse h`. -/
private lemma plus_of_sub_add_one_eq_zero (o : FrobeniusData K) (p : PlusRelation o)
    (e : o.z - o.x + 1 = 0) : IsExceptionalHouse o.h := by
  have f (φ) : o.u (o.next φ) = (o.u φ - 2) ^ 2 - 2 := by
    have g := congrArg φ e
    rw [map_add, map_sub, map_one, map_zero, o.hx, o.ht] at g
    have g' : o.t φ - o.u φ + 1 = 0 := by exact_mod_cast g
    linarith [p φ]
  have hu (φ) : -31 / 100 ≤ o.u φ := by
    have h := (o.hu (o.next φ)).2
    nlinarith [f φ]
  have h (φ) : |o.u φ * (o.u φ - 1) * (o.u φ ^ 2 - 3 * o.u φ - 1)| < 1 := by
    have h1 := hu (o.next φ)
    have h2 := (o.hu φ).2
    have h3 := hu φ
    have hh : o.u φ ≤ 7 / 10 ∨ 33 / 10 ≤ o.u φ := by
      by_contra! g; nlinarith [f φ]
    rw [abs_mul]
    rcases hh with hl | hl
    · by_cases hn : 0 ≤ o.u φ
      · have ha : |o.u φ * (o.u φ - 1)| ≤ 1 / 4 := abs_le.mpr
          (by constructor <;> nlinarith [sq_nonneg (o.u φ - 1 / 2)])
        have hb : |o.u φ ^ 2 - 3 * o.u φ - 1| ≤ 3 := abs_le.mpr (by constructor <;> nlinarith)
        exact lt_of_le_of_lt (mul_le_mul ha hb (abs_nonneg _) (by norm_num)) (by norm_num)
      · have ha : |o.u φ * (o.u φ - 1)| ≤ 1 / 2 := abs_le.mpr (by constructor <;> nlinarith)
        have hb : |o.u φ ^ 2 - 3 * o.u φ - 1| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
        exact lt_of_le_of_lt (mul_le_mul ha hb (abs_nonneg _) (by norm_num)) (by norm_num)
    · have ha : |o.u φ * (o.u φ - 1)| ≤ 8 := abs_le.mpr (by constructor <;> nlinarith)
      have hb : |o.u φ ^ 2 - 3 * o.u φ - 1| ≤ 1 / 10 := abs_le.mpr (by constructor <;> nlinarith)
      exact lt_of_le_of_lt (mul_le_mul ha hb (abs_nonneg _) (by norm_num)) (by norm_num)
  have hf := forall_eq_zero_of_abs_lt_one (f := fun φ => o.u φ * (o.u φ - 1) *
    (o.u φ ^ 2 - 3 * o.u φ - 1))
    ((o.hi.mul (o.hi.sub isIntegral_one)).mul
      (((o.hi.pow 2).sub (isIntegral_three.mul o.hi)).sub isIntegral_one))
    (fun φ => by simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, o.hx]; push_cast; rfl) h
      o.top
  simp only [mul_eq_zero, sub_eq_zero] at hf
  apply isExceptionalHouse_sqrt_thirteen o.hh
  rcases hf with (h | h) | h <;> rw [← o.eq] <;> linarith [o.two_lt_u_top]

/-- If `2 < h`, `t ^ 2 = h ^ 2` and `1 + (t - 1) (t - (h ^ 2 - 2)) = 0`, then
`IsExceptionalHouse h`. -/
private lemma isExceptionalHouse_cos {h t : ℝ} (hh : 2 < h) (ht : t ^ 2 = h ^ 2)
    (ha : 1 + (t - 1) * (t - (h ^ 2 - 2)) = 0) : IsExceptionalHouse h := by
  let θ := 2 * Real.pi / 7
  let c := Real.cos θ
  have hc₁ : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := θ) (by norm_num)
      (by unfold θ; linarith [Real.pi_pos]) (by unfold θ; positivity)
    simpa [c] using this
  have hc₂ : 1 / 2 < c := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ) (y := Real.pi / 3)
      (by unfold θ; positivity) (by linarith [Real.pi_pos]) (by unfold θ; linarith [Real.pi_pos])
    simpa [c, Real.cos_pi_div_three] using this
  have hc₃ : Real.cos (2 * (2 * θ)) = Real.cos (3 * θ) := by
    rw [show 2 * (2 * θ) = 2 * Real.pi - 3 * θ by dsimp [θ]; ring, Real.cos_two_pi_sub]
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at hc₃
  have hc₄ : (c - 1) * ((1 + 2 * c) ^ 3 - 2 * (1 + 2 * c) ^ 2 - (1 + 2 * c) + 1) = 0 := by
    dsimp [c]; linear_combination hc₃
  have hc := (mul_eq_zero.mp hc₄).resolve_left (sub_ne_zero.mpr hc₁.ne)
  have ht' : t = h := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with he | he
    · exact he
    · have : 0 < (t - 1) * (t - (h ^ 2 - 2)) := mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
      linarith
  rw [ht'] at ha
  let a := 1 + 2 * c
  have h₀ : (h - a) * (h * (h - 2) + a * (a - 2) + h * a - 1) = 0 := by
    dsimp [a]; linear_combination -ha - hc
  have h₁ : 2 < a := by unfold a; linarith
  right; right; left
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (by nlinarith))

/-- If `1 + (z - 1) (z - x) = 0`, then `1 + (t φ - 1) (t φ - u φ) = 0` for every embedding `φ`. -/
private lemma one_add_mul_eq_zero_at (o : FrobeniusData K) (e : 1 + (o.z - 1) * (o.z - o.x) = 0)
    (φ : K →+* ℂ) :
    1 + (o.t φ - 1) * (o.t φ - o.u φ) = 0 := by
  have g := congrArg φ e
  simp only [map_mul, map_add, map_sub, map_one, map_zero, o.ht, o.hx] at g
  exact_mod_cast g

/-- Under `PlusRelation`, `1 + (z - 1) (z - x) = 0` gives `IsExceptionalHouse h`. -/
private lemma plus_of_one_add_mul_eq_zero (o : FrobeniusData K) (p : PlusRelation o)
    (e : 1 + (o.z - 1) * (o.z - o.x) = 0) : IsExceptionalHouse o.h := by
  let d (φ) := 2 * o.t φ - o.u φ - 1
  have ds (φ) : (d φ) ^ 2 = (o.u φ - 1) ^ 2 - 4 := by
    unfold d; linear_combination 4 * one_add_mul_eq_zero_at o e φ
  have vs (φ) : (d φ - 1) ^ 2 = o.u (o.next φ) + 2 := by
    unfold d; linear_combination 4 * one_add_mul_eq_zero_at o e φ - p φ
  have hs (φ) : o.u φ ≤ -1 ∨ 3 ≤ o.u φ := by
    by_contra! h; nlinarith [ds φ, sq_nonneg (d φ)]
  have hd (φ) : -131 / 100 ≤ d φ ∧ d φ ≤ 2 := by
    have h₁ := (o.hu (o.next φ)).2
    have h₂ := (o.hu φ).1
    have h₃ := (o.hu φ).2
    have h₄ : d φ ^ 2 ≤ 5 := by nlinarith [ds φ]
    rcases hs (o.next φ) with h | h <;> constructor <;> nlinarith [vs φ]
  have hl (φ) : -183 / 100 ≤ o.u φ := by
    obtain ⟨h1, h2⟩ := hd φ
    nlinarith [ds φ]
  have hpos (φ) : 0 ≤ o.t φ * d φ := by
    have h := one_add_mul_eq_zero_at o e φ
    rcases hs φ with h₁ | h₁
    · have ht : o.t φ < 1 := by
        by_contra! hn; nlinarith
      have hh : o.t φ * d φ * (o.t φ - 1) = o.t φ ^ 2 * (o.t φ - 2) := by
        unfold d; linear_combination o.t φ * h
      exact nonneg_of_mul_nonpos_left (hh.trans_le (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg _) (by linarith))) (by linarith)
    · have h₂ : 0 ≤ d φ := by
        have h₃ := (o.hu φ).2
        have hlo : -6 / 5 ≤ d φ := by nlinarith [ds φ]
        rcases hs (o.next φ) with hf | hf <;> nlinarith [ds φ, vs φ]
      exact mul_nonneg (by unfold d at h₂; linarith) h₂
  have ht (φ) : o.t φ * d φ < 2 := by
    have h := one_add_mul_eq_zero_at o e φ
    have h₁ := (o.hu φ).2
    have h₂ := (o.hu (o.next φ)).2
    have h₃ := hl (o.next φ)
    have h₄ := hl φ
    have h₅ := ds φ
    have h₆ := vs φ
    obtain ⟨h₇, h₈⟩ := hd φ
    have ht : 2 * o.t φ = d φ + o.u φ + 1 := by dsimp [d]; ring
    rcases hs φ with hφ | hφ
    · rcases le_total 0 (d φ) with hp | hp
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hp (show o.u φ + 1 ≤ 0 by linarith)]
      · nlinarith [mul_le_mul_of_nonpos_right (show -183 / 100 + 1 ≤ o.u φ + 1 by linarith) hp]
    · have h₉ : d φ ≤ 6 / 5 := by nlinarith
      have hg : d φ ≤ 3 / 5 := by nlinarith
      have hg' : -6 / 5 ≤ d φ := by nlinarith
      have hge : 0 ≤ d φ := by rcases hs (o.next φ) with hf | hf <;> nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (show o.u φ ≤ 413 / 125 from h₁) hge]
  have hv (φ) : |o.t φ ^ 2 - o.u φ - 2| ≤ 4 / 3 := by
    have he : o.t φ ^ 2 - o.u φ - 2 = o.t φ * d φ - 1 := by
      dsimp [d]; linear_combination -one_add_mul_eq_zero_at o e φ
    rw [he]; apply abs_le.mpr; constructor <;> linarith [hpos φ, ht φ]
  have hf := forall_eq_zero_or_one_or_neg_one (f := fun φ => o.t φ ^ 2 - o.u φ - 2)
    (((o.hz.pow 2).sub o.hi).sub isIntegral_two)
    (fun φ => by simp only [map_pow, map_sub, map_ofNat, o.ht, o.hx]; push_cast; rfl) hv o.top
  have hg : 0 < d o.top := by
    have h₁ := (o.hu o.top).2
    have h₂ : 3 ≤ o.u o.top := (hs _).resolve_left (by linarith [o.two_lt_u_top])
    rcases hs (o.next o.top) with h | h
    · by_contra! hn
      have hd₀ : d o.top = 0 := by nlinarith [vs o.top]
      have he : o.u (o.next o.top) = -1 := by nlinarith [vs o.top]
      have eq := o.hx (o.next o.top); rw [he, Complex.ofReal_neg, Complex.ofReal_one] at eq
      have eq' : o.x = -1 := (o.next o.top).injective (by rw [eq, map_neg, map_one])
      have g := o.hx o.top
      rw [eq', map_neg, map_one] at g; replace g := congrArg Complex.re g; norm_num at g; linarith
    · have h₃ : -6 / 5 ≤ d o.top := by nlinarith [ds o.top]
      nlinarith [ds o.top, vs o.top]
  have ht₀ : 0 < o.t o.top * d o.top := mul_pos (by dsimp [d] at hg; linarith [o.two_lt_u_top]) hg
  have g : o.t o.top ^ 2 - o.u o.top - 2 = o.t o.top * d o.top - 1 := by
    dsimp [d]; linear_combination -one_add_mul_eq_zero_at o e o.top
  apply isExceptionalHouse_cos o.hh (t := o.t o.top)
  · rcases hf with h | h | h <;> linarith [o.eq, ht o.top]
  · rw [← o.eq]; exact one_add_mul_eq_zero_at o e _

/-- Under `PlusRelation`, `z (z - x + 1) - 1 ≠ 0`. -/
private lemma plus_mul_sub_one_ne_zero (o : FrobeniusData K) (p : PlusRelation o) :
    o.z * (o.z - o.x + 1) - 1 ≠ 0 := by
  intro e
  let d (φ) := 2 * o.t φ + 1 - o.u φ
  have he (φ : K →+* ℂ) : o.t φ * (o.t φ - o.u φ + 1) - 1 = 0 := by
    have g := congrArg φ e
    simp only [map_sub, map_mul, map_add, map_one, map_zero, o.ht, o.hx] at g
    exact_mod_cast g
  have ds (φ) : d φ ^ 2 = (o.u φ - 1) ^ 2 + 4 := by
    dsimp [d]; linear_combination 4 * he φ
  have vs (φ) : (d φ - 1) ^ 2 = o.u (o.next φ) + 6 := by
    dsimp [d]; linear_combination 4 * he φ - p φ
  have hd (φ) : (-206 / 100 ≤ d φ ∧ d φ ≤ -2) ∨ (3 ≤ d φ ∧ d φ ≤ 361 / 100) := by
    obtain ⟨ha, hb⟩ := o.hu φ
    obtain ⟨hc, hd⟩ := o.hu (o.next φ)
    have a := ds φ; have b := vs φ
    rcases le_total (d φ) 0 with h | h
    · left; constructor <;> nlinarith [sq_nonneg (o.u φ - 1)]
    · right; constructor <;> nlinarith
  have hb (φ) : |1 + (d φ - 3) * (d φ - 4) * (d φ + 2)| ≤ 4 / 3 := by
    rcases hd φ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have g : (d φ - 3) * (d φ - 4) ≤ 31 := by nlinarith
      apply abs_le.mpr; constructor <;> nlinarith [mul_le_mul_of_nonpos_right g
        (by linarith : d φ + 2 ≤ 0)]
    · have g : -1 / 4 ≤ (d φ - 3) * (d φ - 4) := by nlinarith [sq_nonneg (d φ - 7 / 2)]
      apply abs_le.mpr; constructor <;> nlinarith [mul_le_mul_of_nonneg_right g
        (by linarith : 0 ≤ d φ + 2)]
  have hi := ((isIntegral_two.mul o.hz).add isIntegral_one).sub o.hi
  have hi4 : IsIntegral ℤ (4 : K) := by simpa using (isIntegral_intCast (R := ℤ) (B := K) 4)
  have hf := forall_eq_zero_or_one_or_neg_one
    (f := fun φ => 1 + (d φ - 3) * (d φ - 4) * (d φ + 2))
    (isIntegral_one.add (((hi.sub isIntegral_three).mul (hi.sub hi4)).mul
      (hi.add isIntegral_two)))
    (fun φ => by
      dsimp [d]; simp only [map_mul, map_sub, map_add, map_one, map_ofNat, o.hx, o.ht]
      push_cast; rfl)
    hb o.top
  have hl : 3 < d o.top := by
    have a := ds o.top; have b := vs o.top; have c := o.two_lt_u_top
    rcases hd o.top with h | h
    · nlinarith
    · rcases h.1.eq_or_lt with h' | h'
      · have hv : o.u (o.next o.top) = -2 := by nlinarith
        have eq := o.hx (o.next o.top); rw [hv, Complex.ofReal_neg, Complex.ofReal_ofNat] at eq
        have eq' : o.x = -2 := (o.next o.top).injective (by rw [eq, map_neg, map_ofNat])
        have g := o.hx o.top
        rw [eq', map_neg, map_ofNat] at g
        replace g := congrArg Complex.re g; norm_num at g; linarith
      · exact h'
  have hg : d o.top ≤ 31 / 10 := by nlinarith [ds o.top, (o.hu o.top).2, o.two_lt_u_top]
  have hq : -1 / 10 ≤ (d o.top - 3) * (d o.top - 4) := by nlinarith
  have hn : (d o.top - 3) * (d o.top - 4) * (d o.top + 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  rcases hf with h | h | h <;> nlinarith [mul_le_mul_of_nonneg_right hq
    (by linarith : 0 ≤ d o.top + 2)]

/-- Under `PlusRelation`, `IsExceptionalHouse h` holds. -/
private lemma isExceptionalHouse_of_plus (o : FrobeniusData K)
    (p : PlusRelation o) : IsExceptionalHouse o.h := by
  have eq : o.z = (o.x ^ 2 - 2 - o.σ o.x) / 4 := by
    apply o.top.injective
    have h : o.top (o.σ o.x) = (o.u (o.next o.top) : ℂ) := o.hx (o.next o.top)
    rw [o.ht, map_div₀, map_sub, map_sub, map_pow, map_ofNat, map_ofNat, o.hx, h]
    have : o.t o.top = (o.u o.top ^ 2 - 2 - o.u (o.next o.top)) / 4 := by linarith [p o.top]
    exact_mod_cast this
  rcases plusProduct_factor_eq_zero o.hi o.hz o.σ o.u o.hu o.hx eq with h | h | h | h | h
  · have he := o.ht o.top; rw [h, map_zero] at he; norm_cast at he
    exfalso; nlinarith [o.two_lt_u_top, p o.top, o.hmax (o.next o.top), o.eq]
  · exact plus_of_z_eq_one o p h
  · exact plus_of_sub_add_one_eq_zero o p h
  · exact plus_of_one_add_mul_eq_zero o p h
  · exact absurd h (plus_mul_sub_one_ne_zero o p)

/-! ### Factors under the minus relation -/

/-- Under `MinusRelation`, `z = 1` gives `IsExceptionalHouse h`. -/
private lemma minus_of_z_eq_one (o : FrobeniusData K) (p : MinusRelation o)
    (e : o.z = 1) : IsExceptionalHouse o.h := by
  have f (φ) : o.u (o.next φ) = 6 - o.u φ ^ 2 := by
    have g := o.ht φ
    rw [e, map_one] at g; replace g := congrArg Complex.re g; norm_num at g; linarith [p φ]
  have hu (φ) : -2 ≤ o.u φ ∧ o.u φ ≤ 283 / 100 := by
    exact ⟨(o.hu φ).1, by nlinarith [f φ, (o.hu (o.next φ)).1]⟩
  have hv (φ) : o.u φ ≤ -178 / 100 ∨ 178 / 100 ≤ o.u φ := by
    by_contra! h; nlinarith [f φ, (hu (o.next φ)).2]
  have hb (φ) : |(o.u φ ^ 2 - o.u φ - 5) * (o.u φ ^ 2 - 4) * (o.u φ - 2)| < 1 := by
    obtain ⟨hl, hh⟩ := hu φ
    rcases hv φ with ha | ha
    · have h1 : -(1 / 4) < (o.u φ ^ 2 - o.u φ - 5) * (o.u φ ^ 2 - 4) := by
        by_cases e : o.u φ = -2
        · rw [e]; norm_num
        nlinarith [sq_nonneg ((o.u φ ^ 2 - o.u φ - 5) + (o.u φ ^ 2 - 4))]
      have h2 : (o.u φ ^ 2 - o.u φ - 5) * (o.u φ ^ 2 - 4) < 1 / 4 := by
        have h3 : -1 / 10 ≤ o.u φ ^ 2 - o.u φ - 5 := by nlinarith
        have h4 : o.u φ ^ 2 - 4 ≤ 0 := by nlinarith
        nlinarith [mul_le_mul_of_nonpos_right h3 h4]
      apply abs_lt.mpr; constructor <;> nlinarith [mul_lt_mul_of_neg_right h1
        (by linarith : o.u φ - 2 < 0), mul_lt_mul_of_neg_right h2 (by linarith : o.u φ - 2 < 0)]
    · rw [abs_mul, abs_mul]
      rcases hv (o.next φ) with h | h
      · have ha' : 276 / 100 ≤ o.u φ := by nlinarith [f φ]
        have h₁ : |o.u φ ^ 2 - o.u φ - 5| ≤ 1 / 5 := abs_le.mpr (by constructor <;> nlinarith)
        have h₂ : |o.u φ ^ 2 - 4| ≤ 5 := abs_le.mpr (by constructor <;> nlinarith)
        have h₃ : |o.u φ - 2| ≤ 9 / 10 := abs_le.mpr (by constructor <;> linarith)
        exact lt_of_le_of_lt (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)) h₃
          (abs_nonneg _) (by norm_num)) (by norm_num)
      · have ha' : o.u φ ≤ 206 / 100 := by nlinarith [f φ]
        have h₁ : |o.u φ ^ 2 - o.u φ - 5| ≤ 4 := abs_le.mpr (by constructor <;> nlinarith)
        have h₂ : |o.u φ ^ 2 - 4| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
        have h₃ : |o.u φ - 2| ≤ 23 / 100 := abs_le.mpr (by constructor <;> linarith)
        exact lt_of_le_of_lt (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)) h₃
          (abs_nonneg _) (by norm_num)) (by norm_num)
  have hi4 : IsIntegral ℤ (4 : K) := by simpa using (isIntegral_intCast (R := ℤ) (B := K) 4)
  have hi5 : IsIntegral ℤ (5 : K) := by simpa using (isIntegral_intCast (R := ℤ) (B := K) 5)
  have hf := forall_eq_zero_of_abs_lt_one (f := fun φ => (o.u φ ^ 2 - o.u φ - 5) * (o.u φ ^ 2 - 4) *
    (o.u φ - 2))
    (((((o.hi.pow 2).sub o.hi).sub hi5).mul ((o.hi.pow 2).sub hi4)).mul (o.hi.sub isIntegral_two))
    (fun φ => by simp only [map_mul, map_sub, map_ofNat, map_pow, o.hx]; push_cast; rfl) hb o.top
  apply isExceptionalHouse_sqrt_twentyone o.hh
  rw [← o.eq]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
    (by linarith [o.two_lt_u_top]))).resolve_right
    (by nlinarith [o.two_lt_u_top])

/-- Under `MinusRelation`, `1 + (z - 1) (z - x) ≠ 0`. -/
private lemma minus_one_add_mul_ne_zero (o : FrobeniusData K) (p : MinusRelation o) :
    1 + (o.z - 1) * (o.z - o.x) ≠ 0 := by
  intro e
  have h := o.forall_of_forall_next (fun t => t ≤ 2) (fun φ => by
    have hs : (2 * o.t φ - o.u φ - 2) ^ 2 = 2 - o.u (o.next φ) := by
      linear_combination 4 * one_add_mul_eq_zero_at o e φ + p φ
    nlinarith [sq_nonneg (2 * o.t φ - o.u φ - 2)])
  exact o.two_lt_u_top.not_ge (h o.top)

/-- Under `MinusRelation`, `z (z - x) + x - 2 ≠ 0`. -/
private lemma minus_quadraticFactor_ne_zero (o : FrobeniusData K) (p : MinusRelation o) :
    o.z * (o.z - o.x) + o.x - 2 ≠ 0 := by
  intro e
  have he (φ : K →+* ℂ) : o.t φ * (o.t φ - o.u φ) + o.u φ - 2 = 0 := by
    have g := congrArg φ e
    simp only [map_mul, map_sub, map_add, map_ofNat, map_zero, o.hx, o.ht] at g
    exact_mod_cast g
  have h (φ) := quadraticFactor_estimate (o.hu φ) (o.hu (o.next φ)) (p φ) (he φ)
  have hiσ : IsIntegral ℤ (o.σ o.x) := o.hi.map o.σ.toIntAlgEquiv
  have hf := forall_eq_zero_or_one_or_neg_one (f := fun φ => o.t φ * o.t φ - 1 - o.u φ - o.u
    (o.next φ))
    ((((o.hz.mul o.hz).sub isIntegral_one).sub o.hi).sub hiσ)
    (fun φ => by
      have hσ : φ (o.σ o.x) = (o.u (o.next φ) : ℂ) := o.hx (o.next φ)
      simp only [map_mul, map_sub, map_one, o.ht, o.hx, hσ]; push_cast; rfl)
    (fun φ => (h φ).1) o.top
  have hh (φ) (hu : 2 < o.u φ) : 1 ≤ o.t φ := by
    have h₁ := (o.hu (o.next φ)).1
    have h₂ := p φ
    have h₃ := he φ
    have h₄ : 0 < o.t φ := by nlinarith
    by_contra! ht
    nlinarith [mul_pos h₄ (show 0 < o.u φ - 1 - o.t φ by linarith)]
  have high (φ) (hu : 2 < o.u φ) := (((h φ).2.resolve_left (by linarith [hh φ hu])).resolve_left
    (by linarith))
  rcases (high o.top o.two_lt_u_top).2 with ⟨ha, hb⟩ | ha | ha
  · linarith [(high (o.next o.top) (by linarith)).1]
  · linarith [o.hmax (o.next o.top), o.eq]
  · exact ha hf

/-- Under `MinusRelation`, `1 + z + (z - x) z (z ^ 2 - z - 1) ≠ 0`. -/
private lemma minus_quarticFactor_ne_zero (o : FrobeniusData K) (p : MinusRelation o) :
    1 + o.z + (o.z - o.x) * o.z * (o.z * o.z - o.z - 1) ≠ 0 := by
  intro e
  have he (φ : K →+* ℂ) : 1 + o.t φ + (o.t φ - o.u φ) * o.t φ * (o.t φ * o.t φ - o.t φ - 1) =
    0 := by
    have g := congrArg φ e
    simp only [map_mul, map_sub, map_add, map_one, map_zero, o.hx, o.ht] at g
    exact_mod_cast g
  have h (φ) := quarticFactor_estimate (o.hu φ) (o.hu (o.next φ)) (p φ) (he φ)
  have hf := forall_eq_zero_or_one_or_neg_one (f := fun φ => o.t φ * o.t φ - 3 * o.t φ + 1)
    (((o.hz.mul o.hz).sub (isIntegral_three.mul o.hz)).add isIntegral_one)
    (fun φ => by simp only [map_mul, map_sub, map_add, map_one, map_ofNat, o.ht]; push_cast; rfl)
    (fun φ => (h φ).1) o.top
  rcases (h o.top).2 with ha | ha | ha
  · linarith [o.two_lt_u_top]
  · linarith [o.hmax (o.next o.top), o.eq]
  · exact ha hf

/-- Under `MinusRelation`, `IsExceptionalHouse h` holds. -/
private lemma isExceptionalHouse_of_minus (o : FrobeniusData K)
    (p : MinusRelation o) : IsExceptionalHouse o.h := by
  have eq : o.z = (o.x ^ 2 - 2 + o.σ o.x) / 4 := by
    apply o.top.injective
    have h : o.top (o.σ o.x) = (o.u (o.next o.top) : ℂ) := o.hx (o.next o.top)
    rw [o.ht, map_div₀, map_add, map_sub, map_pow, map_ofNat, map_ofNat, o.hx, h]
    have : o.t o.top = (o.u o.top ^ 2 - 2 + o.u (o.next o.top)) / 4 := by linarith [p o.top]
    exact_mod_cast this
  rcases minusProduct_factor_eq_zero o.hi o.hz o.σ o.u o.hu o.hx eq with h | h | h | h | h | h
  · have he := o.ht o.top; rw [h, map_zero] at he; norm_cast at he
    exfalso; nlinarith [o.two_lt_u_top, p o.top, (o.hu (o.next o.top)).1]
  · exact minus_of_z_eq_one o p h
  · have hu := o.forall_of_forall_next (fun a => a ≤ 2) (fun φ => by
      have g := congrArg φ h
      rw [map_add, map_sub, map_one, map_zero, o.hx, o.ht] at g
      have g' : o.t φ - o.u φ + 1 = 0 := by exact_mod_cast g
      nlinarith [p φ, sq_nonneg (o.u φ - 2)])
    exact False.elim (o.two_lt_u_top.not_ge (hu o.top))
  · exact absurd h (minus_one_add_mul_ne_zero o p)
  · exact absurd h (minus_quadraticFactor_ne_zero o p)
  · exact absurd h (minus_quarticFactor_ne_zero o p)

/-! ### The Frobenius case -/

include hi hr hb in
/-- Let `β` be an algebraic integer in the maximal real subfield of `K` with
`2 < house β ≤ √(663 / 125)`, let `σ` be an automorphism of `K` and let `e = 1` or `e = -1`. If
`((β ^ 2 - 2) ^ 2 - 2 - e σ (β ^ 2 - 2)) / 4` is an algebraic integer, then
`IsExceptionalHouse (house β)`. -/
lemma isExceptionalHouse_of_frobenius (σ : K ≃+* K) (e : K) (he : e = 1 ∨ e = -1)
    (hz : IsIntegral ℤ (((β ^ 2 - 2) ^ 2 - 2 - e * σ (β ^ 2 - 2)) / 4)) :
    IsExceptionalHouse (house β) := by
  let x := β ^ 2 - 2
  let u (φ : K →+* ℂ) := ‖φ β‖^2 - 2
  have hx (φ : K →+* ℂ) : φ x = (u φ : ℂ) := by
    dsimp [x, u]; rw [map_sub, map_pow, map_ofNat, embedding_sq_eq hr]; push_cast; rfl
  have hσ (φ : K →+* ℂ) : φ (σ x) = (u (φ.comp σ.toRingHom) : ℂ) := hx (φ.comp σ.toRingHom)
  have hu (φ) : InRange (u φ) := by
    unfold InRange u
    have h := (Real.le_sqrt (norm_nonneg _) (by norm_num)).mp
      ((norm_embedding_le_house β φ).trans hb.2)
    constructor <;> linarith [sq_nonneg ‖φ β‖]
  have hm (φ) : u φ ≤ house β ^ 2 - 2 :=
    sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (norm_embedding_le_house β φ) 2) le_rfl
  obtain ⟨ψ, hψ⟩ := exists_embedding_house_eq β
  have htop : u ψ = house β ^ 2 - 2 := by rw [hψ]
  have hix : IsIntegral ℤ x := (hi.pow 2).sub isIntegral_two
  rcases he with rfl | rfl
  · rw [one_mul] at hz
    let t (φ : K →+* ℂ) := (u φ ^ 2 - 2 - u (φ.comp σ.toRingHom)) / 4
    have ht (φ : K →+* ℂ) : φ ((x ^ 2 - 2 - σ x) / 4) = (t φ : ℂ) := by
      rw [map_div₀, map_sub, map_sub, map_pow, map_ofNat, map_ofNat, hx, hσ]
      dsimp [t]; push_cast; rfl
    apply isExceptionalHouse_of_plus ⟨x, _, σ, house β, u, t, hix, hz, hx, ht, hu, hb.1, hm, ψ,
      htop⟩
    intro φ
    change u (φ.comp σ.toRingHom) = u φ ^ 2 - 2 - 4 * t φ
    unfold t; ring
  · rw [neg_one_mul, sub_neg_eq_add] at hz
    let t (φ : K →+* ℂ) := (u φ ^ 2 - 2 + u (φ.comp σ.toRingHom)) / 4
    have ht (φ : K →+* ℂ) : φ ((x ^ 2 - 2 + σ x) / 4) = (t φ : ℂ) := by
      rw [map_div₀, map_add, map_sub, map_pow, map_ofNat, map_ofNat, hx, hσ]
      dsimp [t]; push_cast; rfl
    apply isExceptionalHouse_of_minus ⟨x, _, σ, house β, u, t, hix, hz, hx, ht, hu, hb.1, hm, ψ,
      htop⟩
    intro φ
    change u (φ.comp σ.toRingHom) = 4 * t φ + 2 - u φ ^ 2
    unfold t; ring

end

end MathlibExt.NumberTheory.SmallHouseAboveTwo
