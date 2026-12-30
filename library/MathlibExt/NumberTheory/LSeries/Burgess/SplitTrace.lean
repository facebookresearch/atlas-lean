/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.Burgess.SimpleRootFibers
import MathlibExt.NumberTheory.HasseDavenport
import MathlibExt.NumberTheory.FunctionField.Multiplicity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Four linear shifts over a finite field

The generating polynomial for the character weights on monic polynomials has
degree at most three. Applying the simple zero bound in every finite extension
controls the three reciprocal roots independently of the character order.
-/

open Finset Polynomial Module
open scoped ComplexConjugate

namespace MulChar

private lemma geom_re_lower (z : ℂ) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    -(2 / ‖z - 1‖) ≤ (∑ i ∈ range m, z ^ i).re := by
  by_cases h : z = 1
  · simp [h]
  have hb : ‖∑ i ∈ range m, z ^ i‖ ≤ 2 / ‖z - 1‖ := by
    rw [geom_sum_eq h, norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_one]
    linarith [pow_le_one₀ (norm_nonneg z) hz (n := m)]
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1

private lemma maximal_root_le {x y z : ℂ} {C R : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hy : ‖y‖ ≤ ‖x‖) (hz : ‖z‖ ≤ ‖x‖)
    (h : ∀ n : ℕ, ‖x ^ n + y ^ n + z ^ n‖ ≤ C * R ^ n) : ‖x‖ ≤ R := by
  by_contra! hgt
  have hx := hr.trans_lt hgt
  let r := R / ‖x‖
  have hlt : r < 1 := (div_lt_one hx).mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (1 - r) + 2 / ‖y / x - 1‖ + 2 / ‖z / x - 1‖)
  have hgeom : (∑ i ∈ range m, r ^ i) ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (sub_pos.mpr hlt), ← neg_sub r, mul_neg, geom_sum_mul]
    linarith [pow_nonneg (div_nonneg hr hx.le) m]
  have hsum : ‖∑ i ∈ range m, (1 + (y / x) ^ i + (z / x) ^ i)‖ ≤ C / (1 - r) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ range m, C * r ^ i := by
        apply sum_le_sum
        intro i _
        have hxi := pow_ne_zero i (norm_pos_iff.mp hx)
        rw [div_pow, div_pow, ← div_self hxi, ← add_div, ← add_div, norm_div, norm_pow]
        unfold r
        rw [div_pow, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h i) (by positivity)
      _ ≤ _ := by rw [← Finset.mul_sum, div_eq_mul_one_div C]; gcongr
  have hreal := (Complex.re_le_norm _).trans hsum
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_one, Complex.add_re,
    Complex.add_re, Complex.natCast_re] at hreal
  linarith [geom_re_lower (y / x) (by rw [norm_div]; exact (div_le_one hx).mpr hy) m,
    geom_re_lower (z / x) (by rw [norm_div]; exact (div_le_one hx).mpr hz) m]

private lemma sum_three_roots_le {x y z : ℂ} {C R : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C)
    (h : ∀ n : ℕ, ‖x ^ n + y ^ n + z ^ n‖ ≤ C * R ^ n) : ‖x + y + z‖ ≤ 3 * R := by
  have hm : max (max ‖x‖ ‖y‖) ‖z‖ ≤ R := by
    rcases le_total (max ‖x‖ ‖y‖) ‖z‖ with hz | hz
    · rw [max_eq_right hz]
      apply maximal_root_le hr hc (le_max_left _ _ |>.trans hz) (le_max_right _ _ |>.trans hz)
      intro n
      simpa only [add_assoc, add_left_comm, add_comm] using h n
    rw [max_eq_left hz]
    rcases le_total ‖y‖ ‖x‖ with hx | hx
    · rw [max_eq_left hx] at hz ⊢
      exact maximal_root_le hr hc hx hz h
    rw [max_eq_right hx] at hz ⊢
    apply maximal_root_le hr hc hx hz
    intro n
    simpa only [add_comm (y ^ n) (x ^ n)] using h n
  simp only [max_le_iff] at hm
  linarith [norm_add_le x y, norm_add_le (x + y) z]

private lemma cubic_powers (A B : ℕ → ℂ) (ha : A 0 = 1) (h₄ : ∀ n, A (n + 4) = 0)
    (h : ∀ n : ℕ, (n : ℂ) * A n = ∑ k ∈ Icc 1 n, B k * A (n - k)) :
    ∃ x y z : ℂ, ∀ n : ℕ, 0 < n → -B n = x ^ n + y ^ n + z ^ n := by
  let P : Cubic ℂ := ⟨1, A 1, A 2, A 3⟩
  have hp : P.a ≠ 0 := one_ne_zero
  obtain ⟨x, y, z, hxyz⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) hp).mp
    (IsAlgClosed.splits _)
  have ha₁ : A 1 = -(x + y + z) := by simpa [P] using Cubic.b_eq_three_roots hp hxyz
  have ha₂ : A 2 = x * y + x * z + y * z := by simpa [P] using Cubic.c_eq_three_roots hp hxyz
  have ha₃ : A 3 = -(x * y * z) := by simpa [P] using Cubic.d_eq_three_roots hp hxyz
  have hb₁ := h 1
  have hb₂ := h 2
  have hb₃ := h 3
  norm_num [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, ha] at hb₁ hb₂ hb₃
  have h₁ : B 1 = -(x + y + z) := hb₁.symm.trans ha₁
  have h₂ : B 2 = -(x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [ha₂, h₁, ha₁] at hb₂
    linear_combination -hb₂
  have h₃ : B 3 = -(x ^ 3 + y ^ 3 + z ^ 3) := by
    rw [ha₃, h₁, h₂, ha₁, ha₂] at hb₃
    linear_combination -hb₃
  refine ⟨x, y, z, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [h₁]
    | 2 => simp [h₂]
    | 3 => simp [h₃]
    | n + 4 =>
      have hz : (∑ k ∈ Icc 1 n, B k * A (n + 4 - k)) = 0 := by
        apply sum_eq_zero
        intro k hk
        have := (mem_Icc.mp hk).2
        rw [show n + 4 - k = n - k + 4 by omega, h₄, mul_zero]
      have he := h (n + 4)
      rw [h₄, mul_zero, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
        sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), hz, zero_add,
        show n + 4 - (n + 1) = 3 by omega, show n + 4 - (n + 2) = 2 by omega,
        show n + 4 - (n + 3) = 1 by omega, Nat.sub_self, ha, mul_one, ha₁, ha₂, ha₃,
        neg_eq_iff_eq_neg.mp (ih (n + 1) (by omega) (by omega)),
        neg_eq_iff_eq_neg.mp (ih (n + 2) (by omega) (by omega)),
        neg_eq_iff_eq_neg.mp (ih (n + 3) (by omega) (by omega))] at he
      simp only [pow_add] at he ⊢
      linear_combination he

private lemma cubic_bound (A B : ℕ → ℂ) (ha : A 0 = 1) (h₄ : ∀ n, A (n + 4) = 0)
    (h : ∀ n : ℕ, (n : ℂ) * A n = ∑ k ∈ Icc 1 n, B k * A (n - k))
    {C R : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hb : ∀ n : ℕ, 0 < n → ‖B n‖ ≤ C * R ^ n) :
    ‖B 1‖ ≤ 3 * R := by
  obtain ⟨x, y, z, ht⟩ := cubic_powers A B ha h₄ h
  rw [← norm_neg, ht 1 one_pos, pow_one, pow_one, pow_one]
  apply sum_three_roots_le hr (show 0 ≤ C + 3 by positivity)
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
    simpa using hc
  rw [← ht n hn, norm_neg]
  exact (hb n hn).trans (by gcongr; linarith)

variable {F : Type*} [Field F]

private noncomputable def shiftWeight (χ : MulChar F ℂ) (a b c d : F) : (F → F) →* ℂ where
  toFun f := χ (f a) * χ (f b) * conj (χ (f c) * χ (f d))
  map_one' := by simp
  map_mul' f g := by simp only [Pi.mul_apply, map_mul]; ring

private lemma shift_monic_sum_zero [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) {a b c d : F} (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d)
    (n : ℕ) : (∑ p ∈ MetaMathlibExt.fixedDegreeMonic F (n + 4),
      shiftWeight χ a b c d (fun t => p.eval t)) = 0 := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  let g : F[X] := (X - C b) * (X - C c) * (X - C d)
  have hg : g.eval a ≠ 0 := by simp [g, sub_ne_zero.mpr hb, sub_ne_zero.mpr hc, sub_ne_zero.mpr hd]
  have hdeg : g.natDegree ≤ 3 := by
    unfold g
    refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
    rw [natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  let T (v : F) (p : F[X]) := p + C ((v - 1) * p.eval a / g.eval a) * g
  have ha (v : F) (p : F[X]) : (T v p).eval a = v * p.eval a := by
    simp only [T, eval_add, eval_mul, eval_C, div_mul_cancel₀ _ hg]
    ring
  have ht (v : F) (p) (hp : p ∈ MetaMathlibExt.fixedDegreeMonic F (n + 4)) :
      T v p ∈ MetaMathlibExt.fixedDegreeMonic F (n + 4) := by
    obtain ⟨hm, h⟩ := MetaMathlibExt.mem_fixedDegreeMonic.mp hp
    have hl : (C ((v - 1) * p.eval a / g.eval a) * g).natDegree < p.natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by omega)
    exact MetaMathlibExt.mem_fixedDegreeMonic.mpr
      ⟨hm.add_of_left (degree_lt_degree hl), (natDegree_add_eq_left_of_natDegree_lt hl).trans h⟩
  have hi (v w : F) (h : w * v = 1) (p : F[X]) : T w (T v p) = p := by
    change T v p + C ((w - 1) * (T v p).eval a / g.eval a) * g = p
    rw [ha]
    unfold T
    rw [add_assoc, ← add_mul, ← map_add, ← add_div]
    rw [show (v - 1) * p.eval a + (w - 1) * (v * p.eval a) = 0 by
      linear_combination p.eval a * h, zero_div, map_zero, zero_mul, add_zero]
  apply eq_zero_of_mul_eq_self_left hu
  rw [Finset.mul_sum]
  apply sum_nbij' (T u) (T ↑(u⁻¹)) (ht _) (ht _)
    (fun p _ => hi _ _ (by simp) p) (fun p _ => hi _ _ (by simp) p)
  intro p _
  simp only [shiftWeight, MonoidHom.coe_mk, OneHom.coe_mk, ha, map_mul]
  simp [T, g, mul_assoc]

private lemma order_norm_lift [Finite F] (χ : MulChar F ℂ) (E : Type*) [Field E]
    [Algebra F E] [Finite E] : orderOf (χ.normLift E) = orderOf χ := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [MulChar.eq_one_iff, MulChar.eq_one_iff]
  simp only [MulChar.pow_apply_coe, normLift_apply]
  constructor
  · intro h a
    obtain ⟨x, hx⟩ := FiniteField.norm_surjective F E a.val
    have hx₀ : x ≠ 0 := by
      rintro rfl
      exact a.ne_zero (hx.symm.trans (by simp))
    rw [← hx]
    exact h (Units.mk0 _ hx₀)
  · intro h a
    exact h (Units.map (Algebra.norm F) a)

private lemma shift_bound [Fintype F] {r D : ℕ} (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (hr : orderOf χ = r) (hD : D = 2 + 2 * r) {a b c d : F}
    (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    ‖∑ x : F, shiftWeight χ a b c d (fun t => t - x)‖ ≤
      ((4 * (1 + D + 4 * r ^ 2 * (1 + r * D)) + D : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  let g : F[X] := (X + C (b - a)) * ((X + C (c - a)) * (X + C (d - a))) ^ (r - 1)
  have hg : constantCoeff g ≠ 0 := by
    simp only [g, map_mul, map_pow, map_add, constantCoeff_apply, coeff_X_zero,
      coeff_C_zero, zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr hb.symm)
      (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hc.symm) (sub_ne_zero.mpr hd.symm)))
  have ht : (X * g).natTrailingDegree = 1 := by
    rw [natTrailingDegree_mul X_ne_zero (by intro h; simp [h] at hg), natTrailingDegree_X,
      natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg, add_zero]
  have hdeg : (X * g).natDegree ≤ D := by
    unfold g
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add_left natDegree_mul_le _).trans
    rw [natDegree_X, natDegree_X_add_C, natDegree_pow]
    have h := natDegree_mul_le (p := X + C (c - a)) (q := X + C (d - a))
    rw [natDegree_X_add_C, natDegree_X_add_C] at h
    have := Nat.mul_le_mul_left (r - 1) h
    omega
  have hpow (z : F) : χ z ^ (r - 1) = conj (χ z) := by
    have hr₁ : r ≠ 1 := hr ▸ orderOf_eq_one_iff.not.mpr hχ
    have hr₀ : 0 < r := hr ▸ χ.orderOf_pos
    have he : χ ^ (r - 1) = χ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hr₀, ← hr, pow_orderOf_eq_one]
    rw [← χ.pow_apply' (by omega : r - 1 ≠ 0), he, ← χ.star_apply', Complex.star_def]
  convert norm_sum_mulChar_eval_le χ hχ hr _ ht hdeg using 2
  apply Fintype.sum_equiv (Equiv.subLeft a)
  intro x
  change χ (a - x) * χ (b - x) * conj (χ (c - x) * χ (d - x)) =
    χ (eval (a - x) (X * g))
  simp only [g, eval_mul, eval_X, eval_add, eval_C, eval_pow,
    show a - x + (b - a) = b - x by ring, show a - x + (c - a) = c - x by ring,
    show a - x + (d - a) = d - x by ring, map_mul, map_pow, mul_pow, hpow, mul_assoc]

private lemma shift_monic_sum_one [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (a b c d : F) :
    (∑ p ∈ MetaMathlibExt.fixedDegreeMonic F 1, shiftWeight χ a b c d (fun t => p.eval t)) =
      ∑ x : F, χ (x + a) * χ (x + b) * conj (χ (x + c) * χ (x + d)) := by
  symm
  apply sum_nbij' (fun x => X + C x) (fun p => constantCoeff p)
  · intro x _
    rw [MetaMathlibExt.mem_fixedDegreeMonic]
    exact ⟨monic_X_add_C _, natDegree_X_add_C _⟩
  · exact fun _ _ => mem_univ _
  · simp
  · intro p hp
    obtain ⟨v, rfl⟩ := (MetaMathlibExt.mem_fixedDegreeMonic_iff _ _ _).mp hp
    simp
  · intro x _
    simp [shiftWeight, add_comm x]

/-- Over a finite field, the complete four-shift correlation of a nontrivial
multiplicative character is at most three times the square root of the field
size in absolute value if the first shift differs from each of the others.
The other three shifts need not be distinct. -/
public theorem norm_sum_four_shifts_le [Fintype F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    {a b c d : F} (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    ‖∑ x : F, χ (x + a) * χ (x + b) * conj (χ (x + c) * χ (x + d))‖ ≤
      3 * Real.sqrt (Fintype.card F) := by
  classical
  let W := shiftWeight χ a b c d
  let s := MetaMathlibExt.fixedDegreeMonic F
  let A (n : ℕ) := ∑ p ∈ s n, W (fun t => p.eval t)
  obtain ⟨B, he, hB⟩ := HasseDavenport.monic_sum_recurrence.{_, _, 0} W s
    (fun _ _ => MetaMathlibExt.mem_fixedDegreeMonic)
  have ha : A 0 = 1 := by
    simp only [A, s, MetaMathlibExt.fixedDegreeMonic_zero, sum_singleton, eval_one]
    exact W.map_one
  have h₁ : A 1 = B 1 := by
    simpa [show (∑ p ∈ s 0, W (fun t => p.eval t)) = 1 from ha] using he 1
  rw [← shift_monic_sum_one χ a b c d]
  change ‖A 1‖ ≤ _
  rw [h₁]
  let r := orderOf χ
  let D := 2 + 2 * r
  let K := 4 * (1 + D + 4 * r ^ 2 * (1 + r * D)) + D
  apply cubic_bound A B ha (shift_monic_sum_zero χ hχ hb hc hd) he
    (Real.sqrt_nonneg _) (Nat.cast_nonneg K)
  intro n hn
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
  have := Fact.mk hp
  let E := FiniteField.Extension F (ringChar F) n
  let := Fintype.ofFinite E
  have hext : finrank F E = n := FiniteField.finrank_extension _ _ _
  have hcE : Fintype.card E = Fintype.card F ^ n := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact FiniteField.natCard_extension F (ringChar F) n
  have hsqrt : Real.sqrt (Fintype.card E) = Real.sqrt (Fintype.card F) ^ n := by
    rw [hcE, Nat.cast_pow, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      pow_right_comm, Real.sq_sqrt (by positivity)]
  let i := algebraMap F E
  have hr : orderOf (χ.normLift E) = r := order_norm_lift χ E
  have hne : χ.normLift E ≠ 1 := by
    apply orderOf_eq_one_iff.not.mp
    rw [hr]
    exact orderOf_eq_one_iff.not.mpr hχ
  have hsum := hB E
  rw [hext] at hsum
  rw [hsum, ← hsqrt]
  exact shift_bound (χ.normLift E) hne hr rfl (i.injective.ne hb)
    (i.injective.ne hc) (i.injective.ne hd)

end MulChar
