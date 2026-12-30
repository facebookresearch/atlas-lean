/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The half-power splitting polynomial over a finite field

Over a field of odd order, the polynomial vanishes on the nonzero squares. Its roots are
precisely half of the multiplicative group, not half of the whole field.
-/

open Polynomial
open scoped ENNReal

namespace FiniteField

/-- **The half-power splitting polynomial.** For a finite field $F$ of order $q$, set
$M_1(T)=T^{(q-1)/2}-1$ in $F[T]$, using the integer quotient for the exponent.

Source: [V. Shoup, *A Computational Introduction to Number Theory and Algebra*
(§20.5, Stage 2, pp. 540–541)][shoup2008ntb] (not read; unverified). -/
@[expose] public noncomputable def halfPowerPolynomial (F : Type*) [Field F] [Fintype F] : F[X] :=
  X ^ ((Fintype.card F - 1) / 2) - 1

local notation "M₁" => halfPowerPolynomial
local notation "q" => Fintype.card

private theorem eval_halfPower {F : Type*} [Field F] [Fintype F] (a : F) :
    (M₁ F).eval a = a ^ ((q F - 1) / 2) - 1 := by
  change (X ^ ((q F - 1) / 2) - 1 : F[X]).eval a = _
  simp

private theorem ncard_halfPower_roots {F : Type*} [Field F] [Fintype F] (hq : Odd (q F)) :
    {a : F | (M₁ F).eval a = 0}.ncard = (q F - 1) / 2 := by
  obtain ⟨k, hk⟩ := hq
  have hsize := Fintype.one_lt_card (α := F)
  have hpos : 0 < (q F - 1) / 2 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hgen : IsPrimitiveRoot (g : F) (q F - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf, hg, Nat.card_units,
      Nat.card_eq_fintype_card]
  have hprim := hgen.pow_of_dvd (by decide : 2 ≠ 0) ⟨k, by omega⟩
  have hroots : {a : F | (M₁ F).eval a = 0} =
      (nthRootsFinset ((q F - 1) / 2) (1 : F) : Set F) := by
    ext a
    simp [eval_halfPower, sub_eq_zero, mem_nthRootsFinset hpos]
  rw [hroots, Set.ncard_coe_finset, hprim.card_nthRootsFinset]

private theorem halfPower_values {F : Type*} [Field F] [Fintype F] (hq : Odd (q F)) :
    {a : F | (M₁ F).eval a = 0} = {a | a ≠ 0 ∧ IsSquare a} ∧
    (M₁ F).eval 0 = -1 ∧ ∀ a : F, ¬IsSquare a → (M₁ F).eval a = -2 := by
  obtain ⟨k, hk⟩ := hq
  have hsize := Fintype.one_lt_card (α := F)
  have hchar : ringChar F ≠ 2 := fun h ↦ by
    have heven := even_card_iff_char_two.mp h
    omega
  have hhalf : (q F - 1) / 2 = q F / 2 := by omega
  have hzero : (M₁ F).eval 0 = -1 := by
    simp [eval_halfPower, zero_pow (by omega : (q F - 1) / 2 ≠ 0)]
  refine ⟨?_, hzero, ?_⟩
  · ext a
    by_cases ha : a = 0
    · simp [ha, hzero]
    · simp [eval_halfPower, sub_eq_zero, ha, hhalf, isSquare_iff hchar ha]
  · intro a hns
    have ha : a ≠ 0 := fun h ↦ hns (h ▸ IsSquare.zero)
    have hneg := (pow_dichotomy hchar ha).resolve_left (hns ∘ (isSquare_iff hchar ha).mpr)
    rw [eval_halfPower, hhalf, hneg]
    ring

private theorem uniform_mass_of_double_ncard {F : Type*} [Fintype F] [Nonempty F]
    {s : Set F} {n : ℕ} (hn : 2 * s.ncard = n) :
    (PMF.uniformFintype F).toOuterMeasure s = n / (2 * (q F : ℝ≥0∞)) := by
  classical
  rw [PMF.toOuterMeasure_uniformFintype_apply, Set.fintypeCard_eq_ncard, ← hn, Nat.cast_mul,
    Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by norm_num) ENNReal.ofNat_ne_top]

/-- **Roots and event probabilities of the half-power splitting polynomial.** Let $F$ be a finite
field of odd order $q$, and write $M_1(T)=T^{(q-1)/2}-1$. Its roots are exactly the nonzero
squares, numbering $(q-1)/2$. The remaining $(q+1)/2$ elements are zero, where $M_1(0)=-1$, and
the $(q-1)/2$ nonsquares, where $M_1(a)=-2$. A uniform draw from $F$ is a root with probability
$(q-1)/(2q)$ and a nonroot with probability $(q+1)/(2q)$.

Source: derived here for the polynomial in [V. Shoup, *A Computational Introduction to Number
Theory and Algebra* (§20.4.2, eq. (20.5), pp. 535–536; §20.5, Stage 2, pp. 540–541)][shoup2008ntb]
(not read; unverified). -/
public theorem halfPowerPolynomial_root_distribution {F : Type*} [Field F] [Fintype F]
    (hq : Odd (q F)) :
    {a : F | (M₁ F).eval a = 0} = {a | a ≠ 0 ∧ IsSquare a} ∧
    {a : F | (M₁ F).eval a = 0}.ncard = (q F - 1) / 2 ∧
    {a : F | (M₁ F).eval a ≠ 0}.ncard = (q F + 1) / 2 ∧
    (M₁ F).eval 0 = -1 ∧ (∀ a : F, ¬IsSquare a → (M₁ F).eval a = -2) ∧
    {a : F | ¬IsSquare a}.ncard = (q F - 1) / 2 ∧
    (PMF.uniformFintype F).toOuterMeasure {a | (M₁ F).eval a = 0} =
      (q F - 1) / (2 * (q F : ℝ≥0∞)) ∧
    (PMF.uniformFintype F).toOuterMeasure {a | (M₁ F).eval a ≠ 0} =
      (q F + 1) / (2 * (q F : ℝ≥0∞)) := by
  obtain ⟨hroots, hzero, hns⟩ := halfPower_values hq
  have hcount := ncard_halfPower_roots hq
  obtain ⟨k, hk⟩ := hq
  let Z := {a : F | (M₁ F).eval a = 0}
  have hnon : Zᶜ.ncard = (q F + 1) / 2 := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, hcount]
    omega
  have hremove : {a : F | ¬IsSquare a} = Zᶜ \ {0} := by
    rw [show Z = _ from hroots]
    ext a
    by_cases ha : a = 0 <;> simp [ha, IsSquare.zero]
  have hmem : 0 ∈ Zᶜ := by simpa [Z] using hzero.trans_ne (neg_ne_zero.mpr one_ne_zero)
  refine ⟨hroots, hcount, hnon, hzero, hns, ?_, ?_, ?_⟩
  · rw [hremove, Set.ncard_sdiff_singleton_of_mem hmem, hnon]
    omega
  · have hdouble : 2 * Z.ncard = q F - 1 := by rw [hcount]; omega
    simpa only [ENNReal.natCast_sub, Nat.cast_one] using uniform_mass_of_double_ncard hdouble
  · have hdouble : 2 * {a : F | (M₁ F).eval a ≠ 0}.ncard = q F + 1 := by
      change 2 * Zᶜ.ncard = q F + 1
      omega
    simpa only [Nat.cast_add, Nat.cast_one] using uniform_mass_of_double_ncard hdouble

end FiniteField
