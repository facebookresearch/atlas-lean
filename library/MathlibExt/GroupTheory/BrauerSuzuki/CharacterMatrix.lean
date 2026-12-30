/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.SmallSupport
import MathlibExt.RepresentationTheory.CharacterInnerProduct
import Mathlib.Tactic.Linarith

/-!
# The matrix of multiplication by the trace

Use the unsigned character basis throughout, including when the two triples overlap.
The matrix is symmetric since `f` is invariant under inversion. Its action on the two
short expansions follows from `f³ = 4f` and its action on the three moments follows
from the values of `f` on their respective supports.
-/

noncomputable section
namespace BrauerSuzuki

open Finset BurnsidePaqb

variable {G : Type} [Group G] [Fintype G] {t : G} {f : G → ℂ}

private lemma symmetric (h : TraceData t f) (a : Coefficients f) (i j : Irr G) :
    a.M i j = a.M j i := by
  apply Int.cast_injective (α := ℂ)
  rw [← a.hm, ← a.hm]
  change (Nat.card G : ℂ)⁻¹ * (∑ g, f g * Irr.charFun G i g * Irr.charFun G j g⁻¹) =
    (Nat.card G : ℂ)⁻¹ * (∑ g, f g * Irr.charFun G j g * Irr.charFun G i g⁻¹)
  congr 1
  apply Fintype.sum_equiv (Equiv.inv G)
  intro g
  simp [h.inv, mul_comm, mul_assoc, mul_left_comm]

/-- The squared norm formula from `BurnsidePaqb.charInner_orth`, expressed using
`sum_norm_sq` for the single nonzero coefficient. -/
private lemma norm_char (i : Irr G) : ∑ g, ‖Irr.charFun G i g‖ ^ 2 = (Nat.card G : ℝ) := by
  classical
  let z (j : Irr G) : ℤ := if i = j then 1 else 0
  have hz (j) : coord j (Irr.charFun G i) = (z j : ℂ) := by
    have h : coord j (Irr.charFun G i) = if i = j then 1 else 0 := charInner_orth G i j
    rw [h]
    unfold z
    split <;> simp
  rw [sum_norm_sq _ (Irr.charFun_classfun G i) z hz]
  simp [z, ite_pow]

private lemma row_norm (h : TraceData t f) (a : Coefficients f) (i : Irr G) :
    ∑ j, a.M i j ^ 2 ≤ 4 := by
  have hc : IsClassFun G (f * Irr.charFun G i) := fun g y => by
    simp only [Pi.mul_apply, h.central g y, Irr.charFun_classfun]
  have hl : ∑ g, ‖(f * Irr.charFun G i) g‖ ^ 2 ≤ ∑ g, 4 * ‖Irr.charFun G i g‖ ^ 2 := by
    apply sum_le_sum
    intro g _
    obtain ⟨r, hr, h1, h2⟩ := h.bound g
    rw [Pi.mul_apply, norm_mul, mul_pow, hr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [sum_norm_sq _ hc (a.M i) (a.hm i), ← mul_sum, norm_char, mul_comm (4 : ℝ)] at hl
  have hh : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  exact_mod_cast le_of_mul_le_mul_left hl hh

private lemma matrix_mul (h : TraceData t f) (a : Coefficients f)
    (u : G → ℂ) (hu : IsClassFun G u) (z : Irr G → ℤ) (hz : ∀ j, coord j u = (z j : ℂ))
    (i : Irr G) : (↑(∑ j, a.M i j * z j) : ℂ) = coord i (f * u) := by
  have hu' : u = ∑ j, coord j u • Irr.charFun G j := classfun_expand G hu
  rw [hu']
  simp only [mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hz, a.hm, Int.cast_sum,
    Int.cast_mul]
  apply sum_congr rfl
  intro j _
  rw [symmetric h a i j, mul_comm]

open scoped Classical in
/-- For a trace satisfying `TraceData` that takes only the values `2`, `-2` and `0`,
the matrix of multiplication by the trace is symmetric with row squared norms at most
four. It takes the unit to `x`, takes `x` to three times the unit minus `p`, and takes
`p` to `-x`. In particular `x` and `p` are orthogonal. -/
public theorem TraceData.matrix_identities (h : TraceData t f) (a : Coefficients f)
    (hv : ∀ g, f g = 2 ∨ f g = -2 ∨ f g = 0) :
    (∑ i, a.x i * a.p i = 0) ∧ (∀ i j, a.M i j = a.M j i) ∧
    (∀ i, ∑ j, a.M i j ^ 2 ≤ 4) ∧ (∀ i, a.M i (Irr.triv G) = a.x i) ∧
    (∀ i, ∑ j, a.M i j * a.x j = (if i = Irr.triv G then 3 else 0) - a.p i) ∧
    (∀ i, ∑ j, a.M i j * a.p j = -a.x i) := by
  have he (i : Irr G) : a.M (Irr.triv G) i = a.x i := by
    apply Int.cast_injective (α := ℂ)
    rw [← a.hm, ← a.hx, show Irr.charFun G (Irr.triv G) = 1 from funext (Irr.charFun_triv G),
      mul_one]
  have haux : f * aux f = -f := by
    funext g
    rcases hv g with hg | hg | hg <;> norm_num [aux, hg]
  have hp (i : Irr G) : ∑ j, a.M i j * a.p j = -a.x i := by
    apply Int.cast_injective (α := ℂ)
    have hc : IsClassFun G (aux f) := fun g y => by simp [aux, h.central g y]
    rw [matrix_mul h a _ hc _ a.hp, haux, map_neg, a.hx, Int.cast_neg]
  refine ⟨?_, symmetric h a, row_norm h a, fun i => (symmetric h a i _).trans (he i), ?_, hp⟩
  · have h0 : a.x (Irr.triv G) = 0 := Int.cast_eq_zero.mp ((a.hx _).symm.trans h.mean)
    simpa only [he, h0, neg_zero] using hp (Irr.triv G)
  · intro i
    apply Int.cast_injective (α := ℂ)
    rw [matrix_mul h a _ h.central _ a.hx, Int.cast_sub, ← a.hp, aux, map_sub, map_smul,
      smul_eq_mul, coord_one]
    by_cases hi : i = Irr.triv G
    · subst i; norm_num
    · simp [hi, Ne.symm hi]

/-- With the moments at `t` and the integral coefficients of a trace satisfying `TraceData`,
the three moments of `x` are `(2,-2,2)` and those of `p` are `(-1,-1,-1)`. The degree,
trace and product average vectors are eigenvectors of `M` for `2`, `-2` and `2`. -/
public theorem TraceData.moment_identities (h : TraceData t f) (a : Coefficients f)
    (m : Moments G t) :
    (∑ i, (a.x i : ℚ) * m.d i = 2) ∧ (∑ i, (a.x i : ℚ) * m.s i = -2) ∧
    (∑ i, (a.x i : ℚ) * m.w i = 2) ∧ (∑ i, (a.p i : ℚ) * m.d i = -1) ∧
    (∑ i, (a.p i : ℚ) * m.s i = -1) ∧ (∑ i, (a.p i : ℚ) * m.w i = -1) ∧
    (∀ i, ∑ j, (a.M i j : ℚ) * m.d j = 2 * m.d i) ∧
    (∀ i, ∑ j, (a.M i j : ℚ) * m.s j = -2 * m.s i) ∧
    (∀ i, ∑ j, (a.M i j : ℚ) * m.w j = 2 * m.w i) := by
  have hc : IsClassFun G (aux f) := fun g y => by simp [aux, h.central g y]
  have hm (i : Irr G) : IsClassFun G (f * Irr.charFun G i) := fun g y => by
    simp only [Pi.mul_apply, h.central g y, Irr.charFun_classfun]
  refine ⟨apply_expansion (LinearMap.proj 1) m.d m.degree h.central a.x a.hx _ (by simp [h.one]),
    apply_expansion (LinearMap.proj t) m.s m.trace h.central a.x a.hx _ (by simp [h.at_t]),
    apply_expansion (pairMoment t) m.w m.pair h.central a.x a.hx _
      (by rw [pair_const _ _ _ h.product]; norm_num),
    apply_expansion (LinearMap.proj 1) m.d m.degree hc a.p a.hp _ (by norm_num [aux, h.one]),
    apply_expansion (LinearMap.proj t) m.s m.trace hc a.p a.hp _ (by norm_num [aux, h.at_t]),
    apply_expansion (pairMoment t) m.w m.pair hc a.p a.hp _
      (pair_const _ _ _ (fun g => by norm_num [aux, h.product])), ?_, ?_, ?_⟩
  · intro i
    apply apply_expansion (LinearMap.proj 1) _ m.degree (hm i) _ (a.hm i)
    simp [h.one, m.degree]
  · intro i
    apply apply_expansion (LinearMap.proj t) _ m.trace (hm i) _ (a.hm i)
    simp [h.at_t, m.trace]
  · intro i
    apply apply_expansion (pairMoment t) _ m.pair (hm i) _ (a.hm i)
    rw [Rat.cast_mul, m.pair]
    simp only [pairMoment, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, h.product, ← mul_sum]
    push_cast
    ring

end BrauerSuzuki
