/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula

/-!
# Square classes of $\mathbb{Q}_p$

Every nonzero element of $\mathbb{Q}_p$ is $p^r u$ with $r \in \mathbb{Z}$ and $u$ a unit of
$\mathbb{Z}_p$. This file decides when such an element is a square and describes the group
$\mathbb{Q}_p^\times / \mathbb{Q}_p^{\times 2}$ of square classes.

## Main results

* `Padic.isSquare_zpow_mul_iff`: for every prime $p$, $p^r u$ is a square in $\mathbb{Q}_p$ if
  and only if $r$ is even and $u$ is a square in $\mathbb{Z}_p$.
* `Padic.isSquare_zpow_mul_iff_of_ne_two`: for odd $p$, $p^r u$ is a square in $\mathbb{Q}_p$ if
  and only if $r$ is even and $u$ is a square modulo $p$.
* `Padic.isSquare_two_zpow_mul_iff`: $2^r u$ is a square in $\mathbb{Q}_2$ if and only if $r$ is
  even and $u \equiv 1 \pmod 8$.
* `Padic.nonempty_mulEquiv_units_quotient_squares_of_ne_two`,
  `Padic.card_units_quotient_squares_of_ne_two`: for odd $p$,
  $\mathbb{Q}_p^\times / \mathbb{Q}_p^{\times 2} \simeq (\mathbb{Z}/2\mathbb{Z})^2$, a group of
  order $4$.
* `Padic.nonempty_mulEquiv_units_quotient_squares_two`, `Padic.card_units_quotient_squares_two`:
  $\mathbb{Q}_2^\times / \mathbb{Q}_2^{\times 2} \simeq (\mathbb{Z}/2\mathbb{Z})^3$, a group of
  order $8$.

The odd-prime unit lifting lemma is `PadicInt.isSquare_of_isSquare_toZMod`; the dyadic unit
criterion is `PadicInt.isSquare_unit_iff_toZModPow_three_eq_one`.

## References

* A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT, Fall 2013, Problem Set #4,
  Problem 3(a) and 3(b), p. 2,
  <https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>;
  and Lecture #10, §10.1, p. 1,
  <https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/196f7a627ae6d75ab009bbef96e7c8c9_MIT18_782F13_lec10.pdf>.
* K. Conrad, *Hensel's lemma*, Example 2.9, p. 4, and Theorem 4.5, p. 7,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>.
-/

set_option autoImplicit false

@[expose] public section

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

private theorem natCast_p_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem one_lt_p_real : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

private theorem p_real_ne_zero : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

private theorem zpow_injective_real : Function.Injective fun n : ℤ ↦ (p : ℝ) ^ n :=
  zpow_right_injective₀ (by linarith [one_lt_p_real (p := p)]) (one_lt_p_real (p := p)).ne'

private theorem norm_unit (u : ℤ_[p]ˣ) : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := by
  rw [PadicInt.norm_coe]
  exact PadicInt.isUnit_iff.1 u.isUnit

private theorem norm_zpow_p (r : ℤ) : ‖(p : ℚ_[p]) ^ r‖ = (p : ℝ) ^ (-r) := by
  rw [norm_zpow, Padic.norm_p, inv_zpow']

private theorem valuation_unit (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
  have h := Padic.norm_eq_zpow_neg_valuation
    (show ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 by rw [← norm_ne_zero_iff, norm_unit]; exact one_ne_zero)
  rw [norm_unit, ← zpow_zero (p : ℝ)] at h
  have := zpow_injective_real (p := p) h
  omega

/-- **Squares of $\mathbb{Q}_p$ from squares of units.** Let $p$ be a prime, $r \in \mathbb{Z}$ and
$u$ a unit of $\mathbb{Z}_p$. Then $p^r u$ is a square in $\mathbb{Q}_p$ if and only if $r$ is
even and $u$ is a square in $\mathbb{Z}_p$.

This common reduction is proved here.

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Problem Set 4](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>),
Problem 3(a,b), for the separate odd-prime and dyadic criteria. -/
theorem isSquare_zpow_mul_iff (r : ℤ) (u : ℤ_[p]ˣ) :
    IsSquare ((p : ℚ_[p]) ^ r * ((u : ℤ_[p]) : ℚ_[p])) ↔ Even r ∧ IsSquare (u : ℤ_[p]) := by
  have hp0 := natCast_p_ne_zero (p := p)
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h := congrArg norm hy
      rw [mul_zero, norm_zero, norm_mul, norm_unit, mul_one, norm_zpow_p] at h
      exact (zpow_pos (by linarith [one_lt_p_real (p := p)]) _).ne' h
    set k := y.valuation with hk
    have hny : ‖y‖ = (p : ℝ) ^ (-k) := Padic.norm_eq_zpow_neg_valuation hy0
    have hr : r = k + k := by
      have h := congrArg norm hy
      rw [norm_mul, norm_unit, mul_one, norm_zpow_p, norm_mul, hny,
        ← zpow_add₀ p_real_ne_zero] at h
      have := zpow_injective_real (p := p) h
      omega
    refine ⟨⟨k, hr⟩, ?_⟩
    set z := y * (p : ℚ_[p]) ^ (-k) with hz
    have hzz : z * z = ((u : ℤ_[p]) : ℚ_[p]) := by
      have hpk : (p : ℚ_[p]) ^ k ≠ 0 := zpow_ne_zero _ hp0
      rw [hz, zpow_neg]
      have hy' : y * y = (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ k * ((u : ℤ_[p]) : ℚ_[p]) := by
        rw [← hy, hr, zpow_add₀ hp0]
      field_simp
      linear_combination hy'
    have hnz : ‖z‖ ≤ 1 := by
      have h := congrArg norm hzz
      rw [norm_mul, norm_unit] at h
      nlinarith [norm_nonneg z]
    refine ⟨⟨z, hnz⟩, ?_⟩
    exact Subtype.ext hzz.symm
  · rintro ⟨⟨k, rfl⟩, ⟨s, hs⟩⟩
    refine ⟨(p : ℚ_[p]) ^ k * (s : ℚ_[p]), ?_⟩
    rw [hs, PadicInt.coe_mul, zpow_add₀ hp0]
    ring

/-- **Squares of $\mathbb{Q}_p$ for odd $p$.** Let $p$ be an odd prime, $r \in \mathbb{Z}$ and $u$
a unit of $\mathbb{Z}_p$. Then $p^r u$ is a square in $\mathbb{Q}_p$ if and only if $r$ is even and
the residue of $u$ is a square modulo $p$.

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Problem Set 4](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>),
Problem 3(a) (odd-prime criterion and square-class group).

Source: K. Conrad, [Hensel's Lemma](<https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>),
Example 2.9 (the unit case $r=0$). -/
theorem isSquare_zpow_mul_iff_of_ne_two (hp2 : p ≠ 2) (r : ℤ) (u : ℤ_[p]ˣ) :
    IsSquare ((p : ℚ_[p]) ^ r * ((u : ℤ_[p]) : ℚ_[p])) ↔
      Even r ∧ IsSquare (PadicInt.toZMod (u : ℤ_[p])) := by
  rw [isSquare_zpow_mul_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.map PadicInt.toZMod, fun h ↦ ?_⟩
  exact PadicInt.isSquare_of_isSquare_toZMod hp2 (u.isUnit.map PadicInt.toZMod).ne_zero h

/-- **Squares of $\mathbb{Q}_2$.** Let $r \in \mathbb{Z}$ and $u$ a unit of $\mathbb{Z}_2$. Then
$2^r u$ is a square in $\mathbb{Q}_2$ if and only if $r$ is even and $u \equiv 1 \pmod 8$.

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Problem Set 4](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>),
Problem 3(b) (dyadic criterion and square-class group).

Source: K. Conrad, [Hensel's Lemma](<https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>),
Theorem 4.5 (the unit case $r=0$). -/
theorem isSquare_two_zpow_mul_iff (r : ℤ) (u : ℤ_[2]ˣ) :
    IsSquare ((2 : ℚ_[2]) ^ r * ((u : ℤ_[2]) : ℚ_[2])) ↔
      Even r ∧ PadicInt.toZModPow 3 (u : ℤ_[2]) = 1 := by
  have h := isSquare_zpow_mul_iff (p := 2) r u
  rw [Nat.cast_ofNat] at h
  rw [h, PadicInt.isSquare_unit_iff_toZModPow_three_eq_one]

/-! ### The groups of square classes -/

private theorem mem_range_powMonoidHom_two_iff (x : ℚ_[p]ˣ) :
    x ∈ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range ↔ IsSquare (x : ℚ_[p]) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [pow_two]⟩
  · rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by simp at hs)
    exact ⟨Units.mk0 s hs0, Units.ext (by simp [pow_two, hs])⟩

/-- The sign $(-1)^{v(x)}$ of the valuation of $x$. -/
private noncomputable def valSign : ℚ_[p]ˣ →* ℤˣ where
  toFun x := (-1) ^ (x : ℚ_[p]).valuation
  map_one' := by simp [Padic.valuation_one]
  map_mul' x y := by rw [Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero, zpow_add]

private theorem neg_one_zpow_eq_one_iff (n : ℤ) : (-1 : ℤˣ) ^ n = 1 ↔ Even n := by
  rcases Int.even_or_odd n with h | h
  · simp [h, h.neg_one_zpow]
  · rw [h.neg_one_zpow, ← Int.not_odd_iff_even]
    simp only [h, not_true_eq_false, iff_false]
    decide

private theorem valSign_eq_one_iff (x : ℚ_[p]ˣ) :
    valSign x = 1 ↔ Even (x : ℚ_[p]).valuation :=
  neg_one_zpow_eq_one_iff _

private theorem norm_mul_zpow_neg_valuation (x : ℚ_[p]ˣ) :
    ‖(x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation)‖ = 1 := by
  rw [norm_mul, norm_zpow_p, Padic.norm_eq_zpow_neg_valuation x.ne_zero, neg_neg,
    ← zpow_add₀ p_real_ne_zero, neg_add_cancel, zpow_zero]

/-- The unit $x p^{-v(x)}$ of $\mathbb{Z}_p$. -/
private noncomputable def unitPart : ℚ_[p]ˣ →* ℤ_[p]ˣ where
  toFun x := PadicInt.mkUnits (norm_mul_zpow_neg_valuation x)
  map_one' := Units.ext <| Subtype.ext <| by simp [Padic.valuation_one]
  map_mul' x y := Units.ext <| Subtype.ext <| by
    simp only [Units.val_mul, PadicInt.coe_mul, PadicInt.mkUnits_eq]
    rw [Padic.valuation_mul x.ne_zero y.ne_zero, neg_add, zpow_add₀ natCast_p_ne_zero]
    ring

private theorem coe_unitPart (x : ℚ_[p]ˣ) :
    (((unitPart x : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      (x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation) :=
  PadicInt.mkUnits_eq (norm_mul_zpow_neg_valuation x)

private theorem eq_zpow_mul_unitPart (x : ℚ_[p]ˣ) :
    (x : ℚ_[p]) =
      (p : ℚ_[p]) ^ (x : ℚ_[p]).valuation * (((unitPart x : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
  rw [coe_unitPart, zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ natCast_p_ne_zero),
    mul_one]

private theorem isSquare_iff_unitPart (x : ℚ_[p]ˣ) :
    IsSquare (x : ℚ_[p]) ↔
      Even (x : ℚ_[p]).valuation ∧ IsSquare ((unitPart x : ℤ_[p]ˣ) : ℤ_[p]) := by
  conv_lhs => rw [eq_zpow_mul_unitPart x]
  exact isSquare_zpow_mul_iff _ _

/-- The unit of $\mathbb{Q}_p$ given by a unit of $\mathbb{Z}_p$. -/
private noncomputable abbrev ofUnit (u : ℤ_[p]ˣ) : ℚ_[p]ˣ :=
  Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom u

private theorem valuation_ofUnit (u : ℤ_[p]ˣ) : ((ofUnit u : ℚ_[p]ˣ) : ℚ_[p]).valuation = 0 :=
  valuation_unit u

private theorem valSign_ofUnit (u : ℤ_[p]ˣ) : valSign (ofUnit u) = 1 := by
  rw [valSign_eq_one_iff, valuation_ofUnit]
  exact ⟨0, rfl⟩

private theorem unitPart_ofUnit (u : ℤ_[p]ˣ) : unitPart (ofUnit u) = u :=
  Units.ext <| Subtype.ext <| by
    rw [coe_unitPart, valuation_ofUnit, neg_zero, zpow_zero, mul_one]
    rfl

/-- The unit $p$ of $\mathbb{Q}_p$. -/
private noncomputable abbrev unitP : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) natCast_p_ne_zero

private theorem valSign_unitP : valSign (unitP (p := p)) = -1 := by
  change (-1 : ℤˣ) ^ (p : ℚ_[p]).valuation = -1
  rw [Padic.valuation_p, zpow_one]

private theorem unitPart_unitP : unitPart (unitP (p := p)) = 1 :=
  Units.ext <| Subtype.ext <| by
    rw [coe_unitPart]
    change (p : ℚ_[p]) * (p : ℚ_[p]) ^ (-(p : ℚ_[p]).valuation) = 1
    rw [Padic.valuation_p, zpow_neg_one, mul_inv_cancel₀ natCast_p_ne_zero]

/-- Every element of `ℤˣ` is `1` or `-1`, so a subgroup containing `-1` is everything. -/
private theorem forall_mem_of_neg_one_mem {G : Type*} [Group G] (H : Subgroup G) (f : ℤˣ → G)
    (hf1 : f 1 = 1) (hf : f (-1) ∈ H) (a : ℤˣ) : f a ∈ H := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · rw [hf1]; exact H.one_mem
  · exact hf

/-! #### Odd primes -/

/-- The homomorphism $p^r u \mapsto ((-1)^r, (\bar u / p))$. -/
private noncomputable def oddHom : ℚ_[p]ˣ →* ℤˣ × ℤˣ :=
  valSign.prod ((quadraticChar (ZMod p)).toUnitHom.comp
    ((Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom).comp unitPart))

private theorem quadraticChar_toUnitHom_eq_one_iff (w : (ZMod p)ˣ) :
    (quadraticChar (ZMod p)).toUnitHom w = 1 ↔ IsSquare (w : ZMod p) := by
  rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
  exact quadraticChar_one_iff_isSquare w.ne_zero

private theorem ker_oddHom (hp2 : p ≠ 2) :
    oddHom.ker = (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range := by
  ext x
  rw [MonoidHom.mem_ker, mem_range_powMonoidHom_two_iff, isSquare_iff_unitPart]
  simp only [oddHom, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.mk_eq_one,
    valSign_eq_one_iff, quadraticChar_toUnitHom_eq_one_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.map PadicInt.toZMod⟩
  exact PadicInt.isSquare_of_isSquare_toZMod hp2 ((unitPart x).isUnit.map PadicInt.toZMod).ne_zero h

private theorem oddHom_surjective (hp2 : p ≠ 2) : Function.Surjective (oddHom (p := p)) := by
  -- A unit of `ℤ_[p]` whose residue is not a square.
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨w, hw⟩ := ZMod.ringHom_surjective PadicInt.toZMod n
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, by rw [mul_zero]⟩
  have hwu : IsUnit w := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, hw]
    exact hn0
  have h1 : oddHom (unitP (p := p)) = (-1, 1) := by
    simp only [oddHom, MonoidHom.prod_apply, MonoidHom.comp_apply, valSign_unitP,
      unitPart_unitP, map_one]
  have h2 : oddHom (ofUnit hwu.unit) = (1, -1) := by
    simp only [oddHom, MonoidHom.prod_apply, MonoidHom.comp_apply, valSign_ofUnit,
      unitPart_ofUnit, Prod.mk.injEq, true_and]
    rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_neg, Units.val_one]
    change quadraticChar (ZMod p) (PadicInt.toZMod w) = -1
    rw [hw, quadraticChar_neg_one_iff_not_isSquare]
    exact hn
  rintro ⟨a, b⟩
  rw [← MonoidHom.mem_range]
  have ha := forall_mem_of_neg_one_mem oddHom.range (fun a ↦ (a, 1)) rfl ⟨_, h1⟩ a
  have hb := forall_mem_of_neg_one_mem oddHom.range (fun b ↦ (1, b)) rfl ⟨_, h2⟩ b
  simpa using oddHom.range.mul_mem ha hb

/-- `ℤˣ` and `ZMod 2` are both groups of order two. -/
private noncomputable def unitsIntMulEquiv : ℤˣ ≃* Multiplicative (ZMod 2) :=
  mulEquivOfPrimeCardEq (p := 2) (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int])
    (by rw [Nat.card_eq_fintype_card]; rfl)

/-- **Square classes of $\mathbb{Q}_p$ for odd $p$.** For an odd prime $p$, the group
$\mathbb{Q}_p^\times / \mathbb{Q}_p^{\times 2}$ is isomorphic to $(\mathbb{Z}/2\mathbb{Z})^2$.

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Problem Set 4](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>),
Problem 3(a) (odd-prime criterion and square-class group).

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Lecture 10](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/196f7a627ae6d75ab009bbef96e7c8c9_MIT18_782F13_lec10.pdf>),
§10.1, p. 1 (the isomorphism type). -/
theorem nonempty_mulEquiv_units_quotient_squares_of_ne_two (hp2 : p ≠ 2) :
    Nonempty (ℚ_[p]ˣ ⧸ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range ≃*
      Multiplicative (ZMod 2 × ZMod 2)) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (ker_oddHom hp2).symm).trans <|
    (QuotientGroup.quotientKerEquivOfSurjective _ (oddHom_surjective hp2)).trans <|
      (unitsIntMulEquiv.prodCongr unitsIntMulEquiv).trans
        (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).symm⟩

/-- **Number of square classes of $\mathbb{Q}_p$ for odd $p$.** For an odd prime $p$, the group
$\mathbb{Q}_p^\times / \mathbb{Q}_p^{\times 2}$ has $4$ elements.

The cardinality is proved here.

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Problem Set 4](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>),
Problem 3(a) (odd-prime criterion and square-class group).

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Lecture 10](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/196f7a627ae6d75ab009bbef96e7c8c9_MIT18_782F13_lec10.pdf>),
§10.1, p. 1 (the isomorphism type). -/
theorem card_units_quotient_squares_of_ne_two (hp2 : p ≠ 2) :
    Nat.card (ℚ_[p]ˣ ⧸ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range) = 4 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_units_quotient_squares_of_ne_two hp2
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  rfl

/-! #### The prime $2$ -/

/-- The residue modulo $8$ of a unit of $\mathbb{Z}_2$. -/
private noncomputable def res8 : ℤ_[2]ˣ →* (ZMod 8)ˣ :=
  Units.map ((PadicInt.toZModPow 3 : ℤ_[2] →+* ZMod (2 ^ 3)) : ℤ_[2] →* ZMod 8)

/-- Reduction of units modulo $4$ from units modulo $8$. -/
private noncomputable def mod4 : (ZMod 8)ˣ →* (ZMod 4)ˣ :=
  Units.map (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)).toMonoidHom

/-- The homomorphism $2^r u \mapsto ((-1)^r, \chi_4(u), \chi_8(u))$. -/
private noncomputable def twoHom : ℚ_[2]ˣ →* ℤˣ × ℤˣ × ℤˣ :=
  valSign.prod
    ((ZMod.χ₄.toUnitHom.comp (mod4.comp (res8.comp unitPart))).prod
      (ZMod.χ₈.toUnitHom.comp (res8.comp unitPart)))

private theorem chars_eq_one_iff (w : (ZMod 8)ˣ) :
    (ZMod.χ₄.toUnitHom (mod4 w) = 1 ∧
      ZMod.χ₈.toUnitHom w = 1) ↔ w = 1 := by
  simp only [mod4, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, Units.coe_map,
    MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
  have key : ∀ a b : ZMod 8, a * b = 1 →
      ((ZMod.χ₄ (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) a) = 1 ∧ ZMod.χ₈ a = 1) ↔ a = 1) := by
    decide
  exact key _ _ w.mul_inv

private theorem ker_twoHom : twoHom.ker = (powMonoidHom 2 : ℚ_[2]ˣ →* ℚ_[2]ˣ).range := by
  ext x
  rw [MonoidHom.mem_ker, mem_range_powMonoidHom_two_iff, isSquare_iff_unitPart,
    PadicInt.isSquare_unit_iff_toZModPow_three_eq_one]
  simp only [twoHom, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.mk_eq_one,
    valSign_eq_one_iff, chars_eq_one_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Units.ext_iff]
  rfl

private theorem res8_ofNat (n : ℕ) [n.AtLeastTwo] (hu : IsUnit (OfNat.ofNat n : ℤ_[2])) :
    ((res8 hu.unit : (ZMod 8)ˣ) : ZMod 8) = OfNat.ofNat n := by
  change PadicInt.toZModPow 3 (OfNat.ofNat n : ℤ_[2]) = _
  rw [map_ofNat]

private theorem isUnit_five : IsUnit (5 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h ↦ ?_)
  have h' : ‖((5 : ℤ) : ℤ_[2])‖ < 1 := by exact_mod_cast h
  rw [PadicInt.norm_int_lt_one_iff_dvd] at h'
  omega

private theorem twoHom_surjective : Function.Surjective twoHom := by
  have h1 : twoHom (unitP (p := 2)) = (-1, 1, 1) := by
    simp only [twoHom, MonoidHom.prod_apply, MonoidHom.comp_apply, valSign_unitP,
      unitPart_unitP, map_one]
  have h2 : twoHom (ofUnit (-1)) = (1, -1, 1) := by
    simp only [twoHom, MonoidHom.prod_apply, MonoidHom.comp_apply, valSign_ofUnit,
      unitPart_ofUnit]
    have hm : ((res8 (-1) : (ZMod 8)ˣ) : ZMod 8) = -1 := by
      change PadicInt.toZModPow 3 (-1 : ℤ_[2]) = -1
      rw [map_neg, map_one]
    simp only [mod4, Units.ext_iff, Prod.mk.injEq, MulChar.coe_toUnitHom, Units.val_neg,
      Units.val_one, Units.coe_map, true_and, hm]
    decide
  have h3 : twoHom (ofUnit isUnit_five.unit) = (1, 1, -1) := by
    simp only [twoHom, MonoidHom.prod_apply, MonoidHom.comp_apply, valSign_ofUnit,
      unitPart_ofUnit]
    simp only [mod4, Units.ext_iff, Prod.mk.injEq, MulChar.coe_toUnitHom, Units.val_neg,
      Units.val_one, Units.coe_map, true_and]
    rw [res8_ofNat 5 isUnit_five]
    decide
  rintro ⟨a, b, c⟩
  rw [← MonoidHom.mem_range]
  have ha := forall_mem_of_neg_one_mem twoHom.range (fun a ↦ (a, 1, 1)) rfl ⟨_, h1⟩ a
  have hb := forall_mem_of_neg_one_mem twoHom.range (fun b ↦ (1, b, 1)) rfl ⟨_, h2⟩ b
  have hc := forall_mem_of_neg_one_mem twoHom.range (fun c ↦ (1, 1, c)) rfl ⟨_, h3⟩ c
  simpa using twoHom.range.mul_mem (twoHom.range.mul_mem ha hb) hc

/-- **Square classes of $\mathbb{Q}_2$.** The group $\mathbb{Q}_2^\times / \mathbb{Q}_2^{\times 2}$
is isomorphic to $(\mathbb{Z}/2\mathbb{Z})^3$.

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Problem Set 4](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>),
Problem 3(b) (dyadic criterion and square-class group).

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Lecture 10](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/196f7a627ae6d75ab009bbef96e7c8c9_MIT18_782F13_lec10.pdf>),
§10.1, p. 1 (the isomorphism type). -/
theorem nonempty_mulEquiv_units_quotient_squares_two :
    Nonempty (ℚ_[2]ˣ ⧸ (powMonoidHom 2 : ℚ_[2]ˣ →* ℚ_[2]ˣ).range ≃*
      Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq ker_twoHom.symm).trans <|
    (QuotientGroup.quotientKerEquivOfSurjective _ twoHom_surjective).trans <|
      (unitsIntMulEquiv.prodCongr <|
        (unitsIntMulEquiv.prodCongr unitsIntMulEquiv).trans
          (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).symm).trans
        (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2 × ZMod 2)).symm⟩

/-- **Number of square classes of $\mathbb{Q}_2$.** The group
$\mathbb{Q}_2^\times / \mathbb{Q}_2^{\times 2}$ has $8$ elements.

The cardinality is proved here.

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Problem Set 4](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/51b7d14748c312a16c0b9473f497744c_MIT18_782F13_pset4.pdf>),
Problem 3(b) (dyadic criterion and square-class group).

Source: A. V. Sutherland, 18.782 Introduction to Arithmetic Geometry (MIT, Fall 2013),
[Lecture 10](<https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/196f7a627ae6d75ab009bbef96e7c8c9_MIT18_782F13_lec10.pdf>),
§10.1, p. 1 (the isomorphism type). -/
theorem card_units_quotient_squares_two :
    Nat.card (ℚ_[2]ˣ ⧸ (powMonoidHom 2 : ℚ_[2]ˣ →* ℚ_[2]ˣ).range) = 8 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_units_quotient_squares_two
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  rfl

end Padic
