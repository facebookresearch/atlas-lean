/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.SignedMoments
import MathlibExt.RepresentationTheory.CharacterInnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Norm estimates for integral character expansions

For a real trace `f` of absolute value at most two vanishing somewhere, integrality
forces its squared norm to be at most three. If the squared norm is three then `3 - f²`
has mean zero and squared norm at most three. Equality in this second bound restricts
`f` pointwise to the values `0`, `2` and `-2`.
-/

noncomputable section
namespace BrauerSuzuki

open Finset BurnsidePaqb
open scoped ComplexConjugate

variable {G : Type} [Group G] [Fintype G]

/-- Conditions on a class function `f` at an element `t` of a finite group. Its values
are real and bounded in absolute value by two. It is invariant under inversion, has mean
zero, vanishes somewhere, and takes the values `2`, `-2`, `2` at `1`, `t`, `g*t*g⁻¹*t`
respectively for every `g`. Multiplication by `f` has integral irreducible coefficients. -/
public structure TraceData (t : G) (f : G → ℂ) : Prop where
  central : IsClassFun G f
  inv : ∀ g, f g⁻¹ = f g
  bound : ∀ g, ∃ r : ℝ, f g = (r : ℂ) ∧ -2 ≤ r ∧ r ≤ 2
  zero : ∃ g, f g = 0
  mean : coord (Irr.triv G) f = 0
  one : f 1 = 2
  at_t : f t = -2
  product : ∀ g, f (g * t * g⁻¹ * t) = 2
  integral : ∀ i j : Irr G, ∃ a : ℤ, coord j (f * Irr.charFun G i) = (a : ℂ)

/-- For a class function on a finite group with integral irreducible coefficients `z`, the
unnormalized sum of squared absolute values equals the group order times the sum of `z²`. -/
public theorem sum_norm_sq (f : G → ℂ) (hf : IsClassFun G f) (z : Irr G → ℤ)
    (hz : ∀ i, coord i f = (z i : ℂ)) :
    ∑ g, ‖f g‖ ^ 2 = (Nat.card G : ℝ) * (↑(∑ i, z i ^ 2) : ℝ) := by
  have hexp : f = ∑ i, (z i : ℂ) • Irr.charFun G i := by
    calc
      _ = ∑ i, coord i f • Irr.charFun G i := classfun_expand G hf
      _ = _ := by simp_rw [hz]
  have hc (i : Irr G) (g : G) : conj (Irr.charFun G i g) = Irr.charFun G i g⁻¹ := by
    rw [Irr.charFun_eq_repBundle_char, Irr.charFun_eq_repBundle_char]
    exact (CharacterTheory.char_inv_eq_conj _ _).symm
  have ht (i : Irr G) : ∑ g, f g * Irr.charFun G i g⁻¹ = (Nat.card G : ℂ) * z i := by
    rw [← hz]
    change _ = _ * ((Nat.card G : ℂ)⁻¹ * _)
    rw [mul_inv_cancel_left₀ (NeZero.ne _)]
  apply Complex.ofReal_injective
  calc
    _ = ∑ g, f g * conj (f g) := by simp only [Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.mul_conj']
    _ = ∑ g, ∑ i, (z i : ℂ) * (f g * Irr.charFun G i g⁻¹) := by
      apply sum_congr rfl
      intro g _
      have hh := congrArg (starRingEnd ℂ) (congrFun hexp g)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
        hc] at hh
      rw [hh, mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, ht]
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring

variable {t : G} {f : G → ℂ}

/-- The integral coefficients of a trace satisfying `TraceData` have sum of squares at
most three because the absolute value bound is strict at a zero. -/
public theorem TraceData.norm_le (h : TraceData t f) (x : Irr G → ℤ)
    (hx : ∀ i, coord i f = (x i : ℂ)) : ∑ i, x i ^ 2 ≤ 3 := by
  have ht : ∑ g, ‖f g‖ ^ 2 < ∑ _g : G, (4 : ℝ) := by
    obtain ⟨x, hx⟩ := h.zero
    refine sum_lt_sum (fun g _ => ?_) ⟨x, mem_univ _, by simp [hx]⟩
    obtain ⟨r, hr, hl, hu⟩ := h.bound g
    rw [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  rw [sum_norm_sq f h.central x hx, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at ht
  have hlt : ∑ i, x i ^ 2 < 4 := by
    exact_mod_cast lt_of_mul_lt_mul_left ht (by positivity : (0 : ℝ) ≤ Nat.card G)
  omega

/-- If the integral coefficients of a trace satisfying `TraceData` have sum of squares
three, then `3 - f²` has mean zero. -/
public theorem TraceData.aux_mean (h : TraceData t f) (x : Irr G → ℤ)
    (hx : ∀ i, coord i f = (x i : ℂ)) (hn : ∑ i, x i ^ 2 = 3) :
    coord (Irr.triv G) (aux f) = 0 := by
  classical
  have he : (∑ g, f g * f g : ℂ) = (Nat.card G : ℂ) * 3 := by
    have hsum := congrArg Complex.ofReal (sum_norm_sq f h.central x hx)
    rw [hn, Complex.ofReal_sum] at hsum
    convert hsum using 1
    · apply sum_congr rfl
      intro g _
      obtain ⟨r, hr, _, _⟩ := h.bound g
      rw [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, sq]
    · push_cast; rfl
  rw [aux, map_sub, map_smul, coord_one]
  simp only [↓reduceIte, smul_eq_mul, mul_one]
  change 3 - (Nat.card G : ℂ)⁻¹ * ∑ g, f g * f g * Irr.charFun G (Irr.triv G) g⁻¹ = 0
  simp only [Irr.charFun_triv, mul_one, he, inv_mul_cancel_left₀ (NeZero.ne _), sub_self]

private lemma bound_aux (h : TraceData t f) (g : G) :
    ‖aux f g‖ ^ 2 ≤ 9 - 2 * ‖f g‖ ^ 2 ∧
    (‖aux f g‖ ^ 2 = 9 - 2 * ‖f g‖ ^ 2 → f g = 2 ∨ f g = -2 ∨ f g = 0) := by
  obtain ⟨r, hr, hl, hu⟩ := h.bound g
  have ha : aux f g = ((3 - r ^ 2 : ℝ) : ℂ) := by simp [aux, hr, sq]
  rw [hr, ha, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  have hle : r ^ 2 ≤ 4 := by nlinarith
  constructor
  · nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hle)]
  · intro he
    have hh : r ^ 2 * ((r - 2) * (r + 2)) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hh with hz | hz
    · simp [sq_eq_zero_iff.mp hz]
    · rcases mul_eq_zero.mp hz with he | he
      · simp [sub_eq_zero.mp he]
      · simp [eq_neg_of_add_eq_zero_left he]

/-- If the integral coefficients of a trace satisfying `TraceData` have sum of squares
three, the integral coefficients of `3 - f²` have sum of squares at most three, with
equality only if the trace takes its values in `{2,-2,0}`. -/
public theorem TraceData.aux_norm (h : TraceData t f) (x p : Irr G → ℤ)
    (hx : ∀ i, coord i f = (x i : ℂ)) (hp : ∀ i, coord i (aux f) = (p i : ℂ))
    (hn : ∑ i, x i ^ 2 = 3) : ∑ i, p i ^ 2 ≤ 3 ∧
      (∑ i, p i ^ 2 = 3 → ∀ g, f g = 2 ∨ f g = -2 ∨ f g = 0) := by
  have hc : IsClassFun G (aux f) := fun g y => by simp [aux, h.central g y]
  have he : ∑ g, (9 - 2 * ‖f g‖ ^ 2) = (Nat.card G : ℝ) * 3 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
      sum_norm_sq f h.central x hx, hn, ← Nat.card_eq_fintype_card]
    push_cast
    ring
  have hl (g : G) (_ : g ∈ univ) : ‖aux f g‖ ^ 2 ≤ 9 - 2 * ‖f g‖ ^ 2 := (bound_aux h g).1
  have hle := sum_le_sum hl
  rw [sum_norm_sq _ hc p hp, he] at hle
  have hnG : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hh := le_of_mul_le_mul_left hle hnG
  refine ⟨by exact_mod_cast hh, fun heq g => (bound_aux h g).2 ?_⟩
  apply (sum_eq_sum_iff_of_le hl).mp _ g (mem_univ _)
  rw [he, sum_norm_sq _ hc p hp, heq]
  norm_num

end BrauerSuzuki
