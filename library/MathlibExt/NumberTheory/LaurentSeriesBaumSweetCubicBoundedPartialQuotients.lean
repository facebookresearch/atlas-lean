/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotients
import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsBaumSweetXCubicPartialQuotientDegreeLeTwo
import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties
import MathlibExt.RingTheory.MvPowerSeries.AdicComplete
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.ComputeDegree

/-!
# Bounded partial quotients of the Baum–Sweet cubics

Substituting a nonconstant polynomial for the inverse Laurent variable preserves polynomial
parts: it sends polynomials to polynomials and strictly positive-order tails to such tails.
Hence it commutes with the continued fraction algorithm. The cubic has a unique Laurent root,
so substituting in the degree-two bound for the variable gives the bound `2 * p.natDegree`.
-/

namespace MetaMathlibExt

noncomputable section

open HahnSeries

private abbrev F := ZMod 2
private abbrev L := LaurentSeries F
private abbrev S := PowerSeries F
private abbrev incl : S →+* L := HahnSeries.ofPowerSeries ℤ F

private theorem incl_X : incl PowerSeries.X = single (1 : ℤ) (1 : F) :=
  PowerSeries.coe_X

private theorem incl_injective : Function.Injective incl :=
  IsFractionRing.injective S L

-- Integral Laurent series are precisely the images of power series.
private theorem integral_rep {a : L} (ha : 0 ≤ a.order) : ∃ s : S, incl s = a := by
  refine ⟨PowerSeries.mk (fun n => a.coeff n), ?_⟩
  ext m
  change ((PowerSeries.mk (fun n => a.coeff n) : S) : L).coeff m = _
  rw [PowerSeries.coeff_coe]
  split_ifs with hm
  · exact (coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm ha)).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (le_of_not_gt hm)]

private theorem incl_coeff_zero (s : S) : (incl s).coeff 0 = PowerSeries.constantCoeff s := by
  change (s : L).coeff 0 = _
  simp [PowerSeries.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem positive_rep {a : L} (ha : 0 < a.orderTop) :
    ∃ s : S, incl s = a ∧ PowerSeries.constantCoeff s = 0 := by
  by_cases hz : a = 0
  · exact ⟨0, (map_zero incl).trans hz.symm, map_zero _⟩
  have ho := (zero_lt_orderTop_iff hz).mp ha
  obtain ⟨s, hs⟩ := integral_rep ho.le
  exact ⟨s, hs, by rw [← incl_coeff_zero, hs]; exact coeff_eq_zero_of_lt_order ho⟩

private theorem coeff_zero_of_positive_subst {t : S} (ht : PowerSeries.constantCoeff t = 0)
    (s : S) (hs : PowerSeries.constantCoeff s = 0) (m : ℤ) (hm : m ≤ 0) :
    (incl (PowerSeries.subst t s)).coeff m = 0 := by
  rcases lt_or_eq_of_le hm with hm | rfl
  · change ((PowerSeries.subst t s : S) : L).coeff m = 0
    simp [PowerSeries.coeff_coe, hm]
  · rw [incl_coeff_zero, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero ht]
    simpa using hs

-- Extend the power-series substitution to the fraction field. A nonzero series is a unit
-- times a power of X, so it cannot be killed by substituting a nonzero parameter.
private theorem substitution {t : S} (ht : PowerSeries.constantCoeff t = 0) (hne : incl t ≠ 0) :
    ∃ φ : L →+* L, φ (single (1 : ℤ) (1 : F)) = incl t ∧
      ∀ a : L, 0 < a.orderTop → ∀ m : ℤ, m ≤ 0 → (φ a).coeff m = 0 := by
  let ht' := PowerSeries.HasSubst.of_constantCoeff_zero' ht
  let σ : S →+* L := incl.comp (PowerSeries.substAlgHom ht').toRingHom
  have hX : σ PowerSeries.X = incl t := by simp [σ, PowerSeries.substAlgHom_X]
  have hinj : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro a h
    by_contra ha
    have hirr : Irreducible (PowerSeries.X : S) := PowerSeries.irreducible_X
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hirr
    rw [map_mul, map_pow, hX] at h
    exact mul_ne_zero ((u.isUnit.map σ).ne_zero) (pow_ne_zero n hne) h
  let φ : L →+* L := IsFractionRing.lift hinj
  have hφ (s : S) : φ (incl s) = σ s := by
    change IsFractionRing.lift hinj (algebraMap S L s) = σ s
    exact IsFractionRing.lift_algebraMap _ _
  refine ⟨φ, by rw [← incl_X, hφ, hX], ?_⟩
  intro a ha m hm
  obtain ⟨s, rfl, hs⟩ := positive_rep ha
  rw [hφ]
  change (incl (PowerSeries.substAlgHom ht' s)).coeff m = 0
  rw [PowerSeries.coe_substAlgHom]
  exact coeff_zero_of_positive_subst ht s hs m hm

private theorem map_polynomial (φ : L →+* L) (p : Polynomial F)
    (hφ : φ (laurentInvVar F) = polyToLaurentInv p) (B : Polynomial F) :
    φ (polyToLaurentInv B) = polyToLaurentInv (B.comp p) := by
  induction B using Polynomial.induction_on' with
  | add B C hB hC => simp only [Polynomial.add_comp, polyToLaurentInv_add, map_add, hB, hC]
  | monomial n c =>
    rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) c with rfl | rfl
    · simp [polyToLaurentInv]
    · rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simpa [polyToLaurentInv, Polynomial.comp] using congrArg (· ^ n) hφ

private theorem polynomial_supported (B : Polynomial F) (m : ℤ) (hm : 0 < m) :
    (polyToLaurentInv B).coeff m = 0 := by
  induction B using Polynomial.induction_on' with
  | add B C hB hC => simp [polyToLaurentInv_add, coeff_add, hB, hC]
  | monomial n c =>
    simp [polyToLaurentInv, Polynomial.aeval_monomial, LaurentSeries.algebraMap_apply,
      C_apply, laurentInvVar, single_pow, single_mul_single,
      show m ≠ -(n : ℤ) by omega]

private theorem remainder_positive (a : L) : 0 < (a - laurentPolyPart a).orderTop := by
  apply lt_of_lt_of_le (show (0 : WithTop ℤ) < 1 by decide)
  rw [le_orderTop_iff_forall]
  intro m hm
  have hm' : m ≤ 0 := by have := WithTop.coe_lt_coe.mp hm; omega
  simp [coeff_sub, laurentPolyPart_coeff, hm']

private theorem map_part (φ : L →+* L) (p : Polynomial F)
    (hx : φ (laurentInvVar F) = polyToLaurentInv p)
    (ht : ∀ a : L, 0 < a.orderTop → ∀ m : ℤ, m ≤ 0 → (φ a).coeff m = 0)
    (a : L) : laurentPolyPart (φ a) = φ (laurentPolyPart a) := by
  obtain ⟨B, hB⟩ := exists_polyToLaurentInv_eq_laurentConvNum a 1
  change polyToLaurentInv B = laurentPolyPart a at hB
  ext m
  rw [laurentPolyPart_coeff]
  split_ifs with hm
  · have h := ht _ (remainder_positive a) m hm
    rwa [map_sub, coeff_sub, sub_eq_zero] at h
  · rw [← hB, map_polynomial φ p hx, polynomial_supported _ _ (lt_of_not_ge hm)]

-- Lift the simple root 1 modulo the power-series variable.
private theorem variable_root : ∃ g : L, laurentInvVar F * g ^ 3 + g + laurentInvVar F = 0 := by
  let I := IsLocalRing.maximalIdeal S
  have : IsAdicComplete (IsLocalRing.maximalIdeal F) F := by
    have hbot : IsLocalRing.maximalIdeal F = ⊥ := by
      apply le_antisymm _ bot_le
      intro c hc
      by_contra hn
      exact (show ¬ IsUnit c from hc) (isUnit_iff_ne_zero.mpr hn)
    rw [hbot]
    infer_instance
  have : IsAdicComplete I S := MvPowerSeries.isAdicComplete_maximalIdeal
  let G : Polynomial S := Polynomial.X ^ 3 + Polynomial.C PowerSeries.X * Polynomial.X + 1
  have hmon : G.Monic := by
    change G.coeff G.natDegree = 1
    have hdeg : G.natDegree = 3 := by unfold G; compute_degree!
    have hc : (1 : Polynomial S).coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
    rw [hdeg]
    dsimp only [G]
    rw [Polynomial.coeff_add, hc, add_zero]
    simp [Polynomial.coeff_X_pow]
  have htwo : (2 : S) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (PowerSeries.C : F →+* S) (by decide : (2 : F) = 0)
  have hval : G.eval 1 ∈ I := by
    have he : G.eval 1 = PowerSeries.X := by
      simp only [G, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, one_pow, mul_one]
      linear_combination htwo
    rw [he]
    exact PowerSeries.irreducible_X.not_isUnit
  have hd : IsUnit (G.derivative.eval 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    norm_num [G, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_mul]
    rw [show (3 : S) = 1 by linear_combination htwo, map_one]
  have hH := IsAdicComplete.henselianRing S I
  obtain ⟨s, hs, _⟩ := hH.is_henselian G hmon 1 hval (hd.map (Ideal.Quotient.mk I))
  have he : s ^ 3 + PowerSeries.X * s + 1 = 0 := by simpa [G] using hs
  have hm := congrArg incl he
  simp only [map_add, map_mul, map_pow, map_one, map_zero, incl_X] at hm
  refine ⟨incl s, ?_⟩
  have hx := laurentInvVar_mul_single_one (K := F)
  linear_combination laurentInvVar F * hm - incl s * hx

-- Each Laurent root is integral. Reducing two roots modulo X then shows that the
-- quadratic factor in their difference has constant term one.
private theorem root_integral (t f : L) (ht : t ≠ 0) (hto : 0 < t.order)
    (hf : f ^ 3 + t * f + 1 = 0) : 0 ≤ f.order := by
  have hfn : f ≠ 0 := by rintro rfl; simp at hf
  have he : t * f + 1 = -(f ^ 3) := by linear_combination hf
  have hmin := min_order_le_order_add (x := t * f) (y := 1)
    (he.trans_ne (neg_ne_zero.mpr (pow_ne_zero 3 hfn)))
  rw [he, order_neg, order_pow, nsmul_eq_mul, order_mul ht hfn, order_one] at hmin
  omega

private theorem root_unique (t : S) (ht : PowerSeries.constantCoeff t = 0)
    (hn : incl t ≠ 0) (ho : 0 < (incl t).order) (f g : L)
    (hf : f ^ 3 + incl t * f + 1 = 0) (hg : g ^ 3 + incl t * g + 1 = 0) : f = g := by
  obtain ⟨u, rfl⟩ := integral_rep (root_integral _ _ hn ho hf)
  obtain ⟨v, rfl⟩ := integral_rep (root_integral _ _ hn ho hg)
  have pull (w : S) (hw : incl w ^ 3 + incl t * incl w + 1 = 0) :
      w ^ 3 + t * w + 1 = 0 := incl_injective (by simpa only [map_add, map_pow, map_mul,
        map_one, map_zero] using hw)
  have residue (w : S) (hw : w ^ 3 + t * w + 1 = 0) : PowerSeries.constantCoeff w = 1 := by
    have h := congrArg PowerSeries.constantCoeff hw
    simp only [map_add, map_pow, map_mul, map_one, map_zero, ht, zero_mul, add_zero] at h
    exact (by decide : ∀ c : F, c ^ 3 + 1 = 0 → c = 1) _ h
  have hu := pull u hf
  have hv := pull v hg
  have hfac : (u - v) * (u ^ 2 + u * v + v ^ 2 + t) = 0 := by linear_combination hu - hv
  rcases mul_eq_zero.mp hfac with h | h
  · exact congrArg incl (sub_eq_zero.mp h)
  · have he := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_add, map_add, map_mul, map_pow, map_pow, ht, residue _ hu,
      residue _ hv, map_zero] at he
    exact False.elim ((by decide : ¬ ((1 : F) ^ 2 + 1 * 1 + 1 ^ 2 + 0 = 0)) he)

/-- **Baum–Sweet: cubics with bounded partial quotients.** Let $p \in \mathbb{F}_2[x]$ have degree
at least $1$. If $f \in \mathbb{F}_2((x^{-1}))$ satisfies $f^3 + p^{-1} f + 1 = 0$, then $f$ has
bounded partial quotients.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 1 (quoting Baum and Sweet, Corollary 3) (`integers-2026-A57-thm-1`). -/
public theorem baumSweet_cubic_boundedPartialQuotients (p : Polynomial (ZMod 2))
    (hp : 1 ≤ p.natDegree) (f : LaurentSeries (ZMod 2))
    (hf : f ^ 3 + (polyToLaurentInv p)⁻¹ * f + 1 = 0) :
    LaurentHasBoundedPartialQuotients f := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  have hpn := polyToLaurentInv_ne_zero p hn
  have ho : 0 < (polyToLaurentInv p)⁻¹.order := by
    have h := order_mul hpn (inv_ne_zero hpn)
    rw [mul_inv_cancel₀ hpn, order_one, order_polyToLaurentInv] at h
    omega
  have htop := (zero_lt_orderTop_iff (inv_ne_zero hpn)).mpr ho
  obtain ⟨t, ht, hc⟩ := positive_rep htop
  obtain ⟨φ, hφ, htail⟩ := substitution hc (ht.trans_ne (inv_ne_zero hpn))
  have hx : φ (laurentInvVar F) = polyToLaurentInv p := by
    have h := congrArg φ (laurentInvVar_mul_single_one (K := F))
    rw [map_mul, hφ, ht, map_one] at h
    simpa [mul_assoc, hpn] using congrArg (· * polyToLaurentInv p) h
  obtain ⟨g, hg⟩ := variable_root
  have hs : f = φ g := by
    apply root_unique t hc (ht.trans_ne (inv_ne_zero hpn)) (by rwa [ht])
    · rwa [ht]
    · have h := congrArg φ hg
      simp only [map_add, map_mul, map_pow, map_zero, hx] at h
      rw [ht]
      apply mul_left_cancel₀ hpn
      rw [mul_zero, mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hpn, one_mul, mul_one]
      exact h
  have hpart := map_part φ p hx htail
  have hcomplete (n : ℕ) : laurentCompleteQuotient f n = φ (laurentCompleteQuotient g n) := by
    induction n with
    | zero => exact hs
    | succ n ih => simp only [laurentCompleteQuotient, ih, hpart, map_inv₀, map_sub]
  refine ⟨2 * (p.natDegree : ℤ), ?_⟩
  intro n m hm
  obtain ⟨B, hB⟩ := exists_polyToLaurentInv_eq_laurentConvNum (laurentCompleteQuotient g n) 1
  change polyToLaurentInv B = laurentPartialQuotient g n at hB
  have hdeg : B.natDegree ≤ 2 := by
    by_contra! h
    have hb : B ≠ 0 := by rintro rfl; simp at h
    have hne := coeff_order_eq_zero.not.mpr (polyToLaurentInv_ne_zero B hb)
    rw [order_polyToLaurentInv, hB] at hne
    exact hne (baumSweet_x_cubic_partialQuotient_degree_le_two g hg n _ (by omega))
  have hid : laurentPartialQuotient f n = polyToLaurentInv (B.comp p) := by
    rw [laurentPartialQuotient, hcomplete, hpart, ← map_polynomial φ p hx, hB]
    rfl
  rw [hid]
  apply coeff_eq_zero_of_lt_order
  rw [order_polyToLaurentInv, Polynomial.natDegree_comp]
  push_cast
  nlinarith only [hm, mul_le_mul_of_nonneg_right (show (B.natDegree : ℤ) ≤ 2 by exact_mod_cast hdeg)
    (show 0 ≤ (p.natDegree : ℤ) by positivity)]

end

end MetaMathlibExt
