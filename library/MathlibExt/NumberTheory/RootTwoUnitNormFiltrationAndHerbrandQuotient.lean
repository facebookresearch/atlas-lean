/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.Bilinear
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Norms on the principal units of the ramified dyadic quadratic field
-/

namespace RamifiedQuadratic
open Polynomial
private abbrev R :=
  ℤ_[2]

private abbrev A :=
  QuadraticAlgebra R 2 0

private noncomputable abbrev π : A :=
  QuadraticAlgebra.omega

private noncomputable abbrev red : R →+* ZMod 8 :=
  PadicInt.toZModPow 3

private abbrev deep (n : ℕ) (x : R) :=
  ∃ a : R, x = 1 + 2 ^ n * a

private abbrev image (m : ℕ) (x : R) :=
  ∃ t : A, (1 + π ^ m * t).norm = x

private lemma char (r : R) : IsUnit r ↔ PadicInt.toZMod r ≠ 0 := by
  change _ ↔ r ∉ RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm

private lemma twoDvd (r : R) : (2 : R) ∣ r ↔ PadicInt.toZMod r = 0 := by
  change ((2 : ℕ) : ℤ_[2]) ∣ r ↔ r ∈ RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma eightDvd (r : R) : (8 : R) ∣ r ↔ red r = 0 := by
  change _ ↔ r ∈ RingHom.ker (PadicInt.toZModPow 3)
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; norm_num

private lemma evenImage (k : ℕ) (x : R) :
    image (2 * k) x ↔ ∃ a b : R, (1 + 2 ^ k * a) ^ 2 - 2 * (2 ^ k * b) ^ 2 = x := by
  have pi2 : π ^ 2 = algebraMap R A 2 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have eval (a b : R) :
    (1 + π ^ (2 * k) * (⟨a, b⟩ : A)).norm = (1 + 2 ^ k * a) ^ 2 - 2 * (2 ^ k * b) ^ 2 := by
    rw [pow_mul, pi2, ← map_pow]; rw [QuadraticAlgebra.norm_def]
    change
      (1 + (2 ^ k * a + 2 * 0 * b)) * (1 + (2 ^ k * a + 2 * 0 * b)) +
            0 * (1 + _) * (0 + _) -
          2 * (0 + (2 ^ k * b + 0 * a + 0 * 0 * b)) *
            (0 + (2 ^ k * b + 0 * a + 0 * 0 * b)) =
        _
    ring
  exact
    ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨a, b, (eval ..).symm.trans h⟩, fun ⟨a, b, h⟩ =>
      ⟨⟨a, b⟩, (eval ..).trans h⟩⟩

private lemma oddImage (k : ℕ) (x : R) :
    image (2 * k + 1) x ↔
      ∃ a b : R, (1 + 2 ^ (k + 1) * b) ^ 2 - 2 * (2 ^ k * a) ^ 2 = x := by
  have pi2 : π ^ 2 = algebraMap R A 2 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have eval (a b : R) :
    (1 + π ^ (2 * k + 1) * (⟨a, b⟩ : A)).norm =
      (1 + 2 ^ (k + 1) * b) ^ 2 - 2 * (2 ^ k * a) ^ 2 := by
    rw [pow_succ, pow_mul, pi2, ← map_pow]
    rw [mul_comm (algebraMap R A _) π, QuadraticAlgebra.omega_mul_algebraMap_mul_mk]
    rw [QuadraticAlgebra.norm_def]
    change
      (1 + 2 * 2 ^ k * b) * (1 + 2 * 2 ^ k * b) + 0 * (1 + _) * (0 + _) -
          2 * (0 + (2 ^ k * a + 2 ^ k * 0 * b)) * (0 + (2 ^ k * a + 2 ^ k * 0 * b)) =
        _
    rw [pow_succ]; ring
  exact
    ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨a, b, (eval ..).symm.trans h⟩, fun ⟨a, b, h⟩ =>
      ⟨⟨a, b⟩, (eval ..).trans h⟩⟩

private lemma squareDeep (j : ℕ) (c : R) :
    ∃ a : R, (1 + 2 ^ (j + 2) * a) ^ 2 = 1 + 2 ^ (j + 3) * c := by
  let s : R := 2 ^ (j + 1); let f : R[X] := X + C s * X ^ 2 - C c
  have mod0 : PadicInt.toZMod s = 0 := by
    simp [s, map_ofNat, show (2 : ZMod 2) = 0 by decide]
  have ev (t : R) : aeval t f = t + s * t ^ 2 - c := by simp [f]
  have der : PadicInt.toZMod (aeval c f.derivative) = 1 := by
    simp [f, derivative_add, derivative_sub, derivative_mul, mod0]
  have val : PadicInt.toZMod (aeval c f) = 0 := by
    rw [ev, map_sub, map_add, map_mul, mod0, zero_mul, add_zero, sub_self]
  have ed := PadicInt.isUnit_iff.mp ((char _).mpr (der ▸ one_ne_zero))
  have es := PadicInt.not_isUnit_iff.mp (fun u => (char _).mp u val)
  obtain ⟨a, ea, _⟩ :=
    hensels_lemma (show ‖aeval c f‖ < ‖aeval c f.derivative‖ ^ 2 by rwa [ed, one_pow])
  rw [ev] at ea; refine ⟨a, ?_⟩; dsimp [s] at ea; simp only [pow_succ] at ea ⊢
  linear_combination (2 ^ j * 8 : R) * ea

private lemma highEven (k : ℕ) (x : R) : image (2 * (k + 2)) x ↔ deep (k + 3) x := by
  rw [evenImage]; constructor
  · rintro ⟨a, b, rfl⟩; refine ⟨a + 2 ^ (k + 1) * (a ^ 2 - 2 * b ^ 2), ?_⟩
    simp only [pow_succ]; ring
  · rintro ⟨c, rfl⟩; obtain ⟨a, e⟩ := squareDeep k c; exact ⟨a, 0, by simpa using e⟩

private lemma highOdd (k : ℕ) (x : R) : image (2 * k + 3) x ↔ deep (k + 3) x := by
  rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, oddImage]; constructor
  · rintro ⟨a, b, rfl⟩; refine ⟨b + 2 ^ (k + 1) * b ^ 2 - 2 ^ k * a ^ 2, ?_⟩
    simp only [pow_succ]; ring
  · rintro ⟨c, rfl⟩; obtain ⟨a, e⟩ := squareDeep k c; exact ⟨0, a, by simpa using e⟩

private lemma smallSquare {x : R} (r : red x = 1) : ∃ a : R, (1 + 2 * a) ^ 2 = x := by
  obtain ⟨s, hs⟩ := PadicInt.isSquare_of_toZModPow_three_eq_one r
  have e : s ^ 2 = x := by rw [sq, ← hs]
  have unit : IsUnit s := by
    by_contra bad
    have even : PadicInt.toZMod s = 0 := by
      simpa only [not_ne_iff] using (char s).not.mp bad
    obtain ⟨b, h⟩ := (twoDvd _).mpr even; have mod := congrArg red e
    rw [h, map_pow, map_mul, map_ofNat, r] at mod
    exact (by decide : ∀ b : ZMod 8, (2 * b) ^ 2 ≠ 1) _ mod
  have z : PadicInt.toZMod (s - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ ((char _).mp unit)
  obtain ⟨b, h⟩ := (twoDvd _).mpr z
  exact ⟨b, by rw [← e, show 1 + 2 * b = s by linear_combination -h]⟩

private lemma low (x : R) :
    (image 1 x ↔ red x = 1 ∨ red x = 7) ∧ (image 2 x ↔ red x = 1) := by
  constructor
  · rw [show 1 = 2 * 0 + 1 by
    decide, oddImage]
    norm_num only [pow_zero, pow_one, one_mul]; constructor
    · rintro ⟨a, b, rfl⟩
      simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
      exact
        (by decide :
            ∀ a b : ZMod 8,
              (1 + 2 * b) ^ 2 - 2 * a ^ 2 = 1 ∨ (1 + 2 * b) ^ 2 - 2 * a ^ 2 = 7)
          _ _
    · rintro (r | r)
      · obtain ⟨b, h⟩ := smallSquare r; exact ⟨0, b, by simpa using h⟩
      · obtain ⟨b, h⟩ := smallSquare (x := -x) (by rw [map_neg, r]; decide)
        exact ⟨1 + 2 * b, b, by linear_combination -h⟩
  · change image (2 * 1) x ↔ red x = 1; rw [evenImage]; norm_num only [pow_one]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
      exact (by decide : ∀ a b : ZMod 8, (1 + 2 * a) ^ 2 - 2 * (2 * b) ^ 2 = 1) _ _
    · intro r; obtain ⟨a, h⟩ := smallSquare r; exact ⟨a, 0, by simpa using h⟩

private def delta {G : Type*} [CommGroup G] (s : G ≃* G) : G →* G :=
  { toFun := fun x => s x / x, map_one' := by simp,
    map_mul' := by intro x y; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] }

private lemma tate {G : Type*} [CommGroup G] (s : G ≃* G) (v : G →* Multiplicative ℤ)
    (π : G) (valπ : v π = Multiplicative.ofAdd 1) (pres : ∀ g, v (s g) = v g)
    (inv : ∀ g, s (s g) = g) (fix : ∀ g, s g = g → Even (v g).toAdd)
    (square : s (π ^ 2) = π ^ 2) (hilbert : ∀ x, s x * x = 1 → ∃ y, delta s y = x) :
    let H : Subgroup G :=
      { carrier := {g | s g * g = 1 ∧ v g = 1}, one_mem' := by simp,
        mul_mem' := by
          rintro a b ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
          exact
            ⟨by
              rw [map_mul, show s a * s b * (a * b) = (s a * a) * (s b * b) by ac_rfl, h₁,
                h₃, one_mul],
              by rw [map_mul, h₂, h₄, one_mul]⟩,
        inv_mem' := by
          rintro a ⟨h₁, h₂⟩
          exact ⟨by rw [map_inv, ← mul_inv, h₁, inv_one], by rw [map_inv, h₂, inv_one]⟩ }
    let B : Subgroup H := ((v.ker.map (delta s)).comap H.subtype)
    Nat.card (H ⧸ B) = 2 ∧ ∀ x : G, s x * x = 1 → ∃ y, delta s y = x := by
  classical
  intro H B; let d := delta s
  have mem (g : G) : d g ∈ H := by
    change s (s g / g) * (s g / g) = 1 ∧ v (s g / g) = 1
    rw [_root_.map_div, inv, _root_.map_div, pres]; simp
  let c : H ⧸ B := QuotientGroup.mk' B ⟨d π, mem π⟩
  have ck : c ^ 2 = 1 := by
    rw [show c ^ 2 = QuotientGroup.mk' B (⟨d π, mem π⟩ ^ 2) from (map_pow ..).symm,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change (d π) ^ 2 ∈ v.ker.map d
    exact
      ⟨1, by simp, by
        rw [← map_pow]; change s 1 / 1 = s (π ^ 2) / π ^ 2
        rw [square, map_one, div_self', div_self']⟩
  have cn : c ≠ 1 := by
    intro h; have hb : ⟨d π, mem π⟩ ∈ B := (QuotientGroup.eq_one_iff ..).mp h
    obtain ⟨u, hu, eq⟩ := hb; change v u = 1 at hu; change d u = d π at eq
    have fixed : s (π / u) = π / u := by
      have de : d (π / u) = 1 := by rw [_root_.map_div, eq, div_self']
      exact div_eq_one.mp de
    have even := fix (π / u) fixed; rw [_root_.map_div, hu, div_one, valπ] at even
    exact (by decide : ¬Even (1 : ℤ)) even
  have all (x : H ⧸ B) : ∃ k : ℤ, c ^ k = x := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective B x
    obtain ⟨y, hy⟩ := hilbert z.val z.property.1; let k : ℤ := (v y).toAdd
    let u := y / π ^ k
    have vu : v u = 1 := by
      change v (y / π ^ k) = 1; rw [_root_.map_div, map_zpow, valπ]
      apply Multiplicative.toAdd.injective; change k - k * (1 : ℤ) = 0; ring
    refine ⟨k, ?_⟩
    rw [show c ^ k = QuotientGroup.mk' B (⟨d π, mem π⟩ ^ k) from (map_zpow ..).symm]
    apply (QuotientGroup.eq_iff_div_mem).mpr; change (d π) ^ k / z.val ∈ v.ker.map d
    exact
      ⟨u⁻¹, by change v u⁻¹ = 1; rw [map_inv, vu, inv_one], by
        change d (y / π ^ k)⁻¹ = _
        rw [map_inv, _root_.map_div, map_zpow, hy, inv_div]⟩
  have ord : orderOf c = 2 := orderOf_eq_prime ck cn
  have top : Subgroup.zpowers c = ⊤ := top_unique fun x _ => all x
  have e := Nat.card_zpowers c; rw [top, Subgroup.card_top, ord] at e; exact ⟨e, hilbert⟩

private def residueChar : (ZMod 8)ˣ →* Multiplicative (ZMod 2) :=
  { toFun := fun x => Multiplicative.ofAdd (if x.val = 1 ∨ x.val = 7 then 0 else 1),
    map_one' := by decide, map_mul' := by decide +kernel }

private lemma cokernel :
    ∃ f : Rˣ →* Multiplicative (ZMod 2),
      Function.Surjective f ∧
        (∀ u, f u = 1 ↔ image 1 u.val) ∧ Nat.card (Rˣ ⧸ f.ker) = 2 := by
  let f := residueChar.comp (Units.map red.toMonoidHom)
  have sur : Function.Surjective f := by
    intro z
    have cases : z = 1 ∨ z = Multiplicative.ofAdd 1 :=
      (by decide : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1) _
    rcases cases with rfl | rfl
    · exact ⟨1, map_one _⟩
    · have un : IsUnit (3 : R) := (char _).mpr (by rw [map_ofNat]; decide)
      refine ⟨un.unit, ?_⟩
      change
        Multiplicative.ofAdd
            (if red un.unit.val = 1 ∨ red un.unit.val = 7 then 0 else 1) =
          _
      rw [un.unit_spec, map_ofNat]; decide
  refine
    ⟨f, sur, ?_,
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f sur).toEquiv).trans
        (Nat.card_zmod 2)⟩
  intro u; rw [(low _).1]
  change Multiplicative.ofAdd (if red u.val = 1 ∨ red u.val = 7 then 0 else 1) = 1 ↔ _
  split_ifs <;> simp_all

private lemma fieldCoker :
    ∃ f : ℚ_[2]ˣ →* ℤˣ,
      Function.Surjective f ∧
        (∀ x, f x = 1 ↔ ∃ a b : ℚ_[2], (x : ℚ_[2]) = a ^ 2 - 2 * b ^ 2) ∧
          Nat.card (ℚ_[2]ˣ ⧸ f.ker) = 2 := by
  let two : ℚ_[2]ˣ := Units.mk0 2 (by norm_num)
  let sig (x : ℚ_[2]ˣ) : ℤ := padicHilbertSymbol 2 x two
  have both (x) : sig x = 1 ∨ sig x = -1 := hilbertSymbol.eq_one_or_neg_one ..
  let f : ℚ_[2]ˣ →* ℤˣ :=
    {
      toFun := fun x =>
        ⟨sig x, sig x, by rcases both x with a | a <;> rw [a] <;> norm_num, by
          rcases both x with a | a <;> rw [a] <;> norm_num⟩,
      map_one' := by
        apply Units.ext; change sig 1 = 1; rcases both 1 with t | t
        · exact t
        · have e := padicHilbertSymbol.mul_left (1 : ℚ_[2]ˣ) 1 two
          change sig (1 * 1) = sig 1 * sig 1 at e; rw [one_mul, t] at e; norm_num at e,
      map_mul' := fun a b => Units.ext (padicHilbertSymbol.mul_left ..) }
  have un : IsUnit (3 : R) := (char _).mpr (by rw [map_ofNat]; decide); let u := un.unit
  let t := Units.map (algebraMap R ℚ_[2]).toMonoidHom u
  have rr : red u.val = 3 := by rw [un.unit_spec, map_ofNat]
  have h3 : sig t = -1 := by
    change padicHilbertSymbol 2 t two = -1
    rw [padicHilbertSymbol.eq_formula_two _ _ 0 1 u 1 (by simp [t]) (by simp [two]), rr]
    norm_num; decide +kernel
  have sur : Function.Surjective f := by
    intro v
    rcases Int.units_eq_one_or v with rfl | rfl
    · exact ⟨1, f.map_one⟩
    · exact ⟨t, Units.ext h3⟩
  refine
    ⟨f, sur, ?_,
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f sur).toEquiv).trans
        (by rw [Nat.card_eq_fintype_card]; decide)⟩
  intro x; rw [Units.ext_iff]; change hilbertSymbol ℚ_[2] x two = 1 ↔ _
  rw [hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  rfl

/-- **The norm filtration and Herbrand quotient for the dyadic square root of two.**
Write the integers as pairs in the basis one and the square root of two, with norm
$x^2-2y^2$. With the radical as uniformizer, the norms of first principal units
are exactly the units congruent to $1$ or $-1$ modulo eight. At the second level
the image is the units congruent to one modulo eight. At every level $m\ge3$ it
is $1+2^{\lfloor(m+3)/2\rfloor}\mathbb Z_2$. These are equalities of images:
Hensel lifting gives the reverse inclusions, without a logarithm comparison.

The integral unit norm quotient and the full multiplicative norm quotient each
have order two. For the cohomological interpretation take the normalized valuation
in the ramified quadratic field, preserved by conjugation and even on fixed
elements. Its uniformizer has valuation one, fixed square, and is sent to its
negative. Use multiplicative Hilbert 90 for the full field. Norm-one units modulo
coboundaries of units then form a group of order two, generated by the coboundary
of the uniformizer. The full norm-one group modulo coboundaries is trivial. With
the Herbrand quotient defined as the norm cokernel order divided by the latter
order, the quotient is one on units and two on the full multiplicative group.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_cohom-cyclic.html#exer-Qp-sqrt-p),
§3.4, Exercise 2 and Definition 3.4.4 (Herbrand quotient). The principal-unit
images are a refinement at the prime two. -/
public theorem root_two_unit_norm_filtration_and_herbrand_quotient :
    let R := ℤ_[2]
    let A := QuadraticAlgebra R 2 0
    let π : A := QuadraticAlgebra.omega
    let N (m : ℕ) (x : R) := ∃ t : A, (1 + π ^ m * t).norm = x
    (∀ x : R,
        (N 1 x ↔ PadicInt.toZModPow 3 x = 1 ∨ PadicInt.toZModPow 3 x = 7) ∧
          (N 2 x ↔ PadicInt.toZModPow 3 x = 1) ∧
            (∀ m : ℕ, 3 ≤ m → (N m x ↔ ∃ a : R, x = 1 + 2 ^ ((m + 3) / 2) * a))) ∧
      (∃ f : Rˣ →* Multiplicative (ZMod 2),
          Function.Surjective f ∧
            (∀ u, f u = 1 ↔ N 1 u.val) ∧ Nat.card (Rˣ ⧸ f.ker) = 2) ∧
        (∃ f : ℚ_[2]ˣ →* ℤˣ,
            Function.Surjective f ∧
              (∀ x, f x = 1 ↔ ∃ a b : ℚ_[2], (x : ℚ_[2]) = a ^ 2 - 2 * b ^ 2) ∧
                Nat.card (ℚ_[2]ˣ ⧸ f.ker) = 2) ∧
          ∀ (G : Type) [CommGroup G] (s : G ≃* G) (v : G →* Multiplicative ℤ) (p : G),
            v p = Multiplicative.ofAdd 1 →
              (∀ g, v (s g) = v g) →
                (∀ g, s (s g) = g) →
                  (∀ g, s g = g → Even (v g).toAdd) →
                    s (p ^ 2) = p ^ 2 →
                      (∀ x, s x * x = 1 → ∃ y, s y / y = x) →
                        ∃ H : Subgroup G,
                          (∀ x, x ∈ H ↔ s x * x = 1 ∧ v x = 1) ∧
                            ∃ B : Subgroup H,
                              (∀ x : H, x ∈ B ↔ ∃ y, v y = 1 ∧ s y / y = x.val) ∧
                                Nat.card (H ⧸ B) = 2 := by
  intro R A π N; refine ⟨?_, cokernel, fieldCoker, ?_⟩
  · intro x; refine ⟨(low x).1, (low x).2, ?_⟩; intro m hm; let k := (m - 3) / 2
    rcases (show m = 2 * k + 3 ∨ m = 2 * (k + 2) by dsimp [k]; omega) with h | h
    · rw [h, show (2 * k + 3 + 3) / 2 = k + 3 by omega]; exact highOdd k x
    · rw [h, show (2 * (k + 2) + 3) / 2 = k + 3 by omega]; exact highEven k x
  · intro G _ s v p vp pv i f sq h; have t := tate s v p vp pv i f sq h
    exact ⟨_, fun _ => Iff.rfl, _, fun _ => Iff.rfl, t.1⟩


end RamifiedQuadratic
