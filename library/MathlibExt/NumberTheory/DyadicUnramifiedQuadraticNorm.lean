/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Norms on every principal unit layer of the unramified dyadic quadratic field

## References

* J. S. Milne, *Class Field Theory*, III, Proposition 1.2 and Lemma 1.3.
-/
namespace PadicInt
open Polynomial QuadraticAlgebra
local instance dyadicNormTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev O :=
  ℤ_[2]

private abbrev K :=
  ℚ_[2]

private abbrev QA (R : Type*) [CommRing R] :=
  QuadraticAlgebra R (-1) (-1)

private lemma quadNR {p : ℕ} [Fact p.Prime] (bad : ∀ r : ZMod p, r ^ 2 + r + 1 ≠ 0) :
    ∀ r : ℚ_[p], r ^ 2 ≠ (-1) + (-1) * r := by
  intro r hr; let f : (ℤ_[p])[X] := X ^ 2 + X + 1
  have mon : f.Monic := by dsimp only [f]; monicity; decide
  have int : IsIntegral ℤ_[p] r := ⟨f, mon, by simp [f]; linear_combination hr⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  have ea : a ^ 2 + a + 1 = 0 := by
    apply PadicInt.coe_inj.mp
    push_cast; change (a : ℚ_[p]) = r at ha; rw [ha]; linear_combination hr
  exact bad (toZMod a) (by simpa using congrArg (toZMod (p := p)) ea)

private lemma residueNoRoot : ∀ r : ZMod 2, r ^ 2 + r + 1 ≠ 0 := by decide +kernel

private lemma dyadicField : IsField (QA K) := by
  have dyadicQuadraticRoot : Fact (∀ r : K, r ^ 2 ≠ (-1) + (-1) * r) :=
    ⟨quadNR residueNoRoot⟩
  exact Field.toIsField _

private lemma integralPair (z : QA K) :
    IsIntegral O z ↔ ∃ a b : O, z.re = (a : K) ∧ z.im = (b : K) := by
  let unit3 : IsUnit (3 : O) :=
    PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 3))
  let c := unit3.unit⁻¹.val
  have c3 : (3 : K) * (c : K) = 1 := by
    have e : (3 : O) * c = 1 := by
      change unit3.unit.val * unit3.unit⁻¹.val = 1
      exact Units.val_inv _
    have g := congrArg (algebraMap O K) e
    simpa only [map_mul, map_ofNat, map_one, PadicInt.algebraMap_apply] using g
  have hneg : (-1 : K) ∈ Set.range (algebraMap O K) := ⟨-1, by simp⟩
  have iw : IsIntegral O (omega : QA K) := isIntegral_omega hneg hneg
  constructor
  · intro h; obtain ⟨t, ht⟩ := trace_mem_range_of_isIntegral h
    obtain ⟨v, hv⟩ := trace_mem_range_of_isIntegral (iw.mul h)
    rcases z with ⟨x, y⟩; change (t : K) = _ at ht; change (v : K) = _ at hv
    rw [omega_mul_mk] at hv
    change (t : K) = 2 * x + (-1) * y at ht
    change (v : K) = 2 * ((-1) * y) + (-1) * (x + (-1) * y) at hv
    refine ⟨c * (t - v), -c * (t + 2 * v), ?_, ?_⟩ <;> push_cast
    · rw [ht, hv]; linear_combination -x * c3
    · rw [ht, hv]
      change y = -(c : K) * ((2 * x + -1 * y) + 2 * (2 * (-1 * y) + -1 * (x + -1 * y)))
      linear_combination -y * c3
  · rintro ⟨a, b, ha, hb⟩; apply QuadraticAlgebra.isIntegral_iff.mpr; constructor
    · refine ⟨a + a - b, ?_⟩; change ((a + a - b : O) : K) = 2 * z.re + (-1) * z.im
      rw [ha, hb]; push_cast; ring
    · refine ⟨a * a - a * b + b * b, ?_⟩; rw [QuadraticAlgebra.norm_def, ha, hb]
      change ((a * a - a * b + b * b : O) : K) = _; push_cast; ring

private lemma normForm {R : Type*} [CommRing R] (a b : R) :
    Algebra.norm R (⟨a, b⟩ : QA R) = a ^ 2 - a * b + b ^ 2 := by
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]; dsimp; ring

private lemma scaled {R : Type*} [CommRing R] (d a b : R) :
    Algebra.norm R (⟨1 + d * a, d * b⟩ : QA R) =
      1 + d * (2 * a - b + d * (a ^ 2 - a * b + b ^ 2)) :=
  by rw [normForm]; ring

private lemma nilFactor (m n : ℕ) (a : ZMod (2 ^ n)) :
    IsUnit (1 + (2 : ZMod (2 ^ n)) ^ (m + 1) * a) := by
  apply IsNilpotent.isUnit_one_add
  use n; rw [mul_pow, ← pow_mul, show (m + 1) * n = n + m * n by
  ring, pow_add]
  have z : (2 : ZMod (2 ^ n)) ^ n = 0 := by exact_mod_cast (ZMod.natCast_self (2 ^ n))
  rw [z, zero_mul, zero_mul]

private lemma fibers (m n : ℕ) (u : ZMod (2 ^ n)) :
    Nat.card
        { p : ZMod (2 ^ n) × ZMod (2 ^ n) //
          2 * p.1 - p.2 + (2 : ZMod (2 ^ n)) ^ (m + 1) * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) =
            u } =
      2 ^ n := by
  classical
  let R := ZMod (2 ^ n); let d := (2 : R) ^ (m + 1)
  let F (a b : R) := 2 * a - b + d * (a ^ 2 - a * b + b ^ 2)
  have bij (a : R) : Function.Bijective (F a) := by
    apply Finite.injective_iff_bijective.mp; intro b c e
    have unit := nilFactor m n (a - b - c)
    apply sub_eq_zero.mp; apply unit.mul_left_inj.mp; rw [zero_mul]
    change (b - c) * (1 + d * (a - b - c)) = 0; dsimp only [F] at e; linear_combination -e
  let iso (a : R) := Equiv.ofBijective (F a) (bij a)
  let eqv : { p : R × R // F p.1 p.2 = u } ≃ R :=
    { toFun := fun p => p.val.1,
      invFun := fun a => ⟨(a, (iso a).symm u), (iso a).apply_symm_apply u⟩
      left_inv := fun p =>
        Subtype.ext (Prod.ext rfl ((iso p.val.1).symm_apply_eq.mpr p.property.symm)),
      right_inv := fun _ => rfl }
  exact (Nat.card_congr eqv).trans (by simp [R])

private lemma sectionLift (m : ℕ) (u : O) (hu : (2 : O) ^ (m + 1) ∣ u - 1) :
    ∃! s : O, (2 : O) ^ (m + 1) ∣ s ∧ 1 - s + s ^ 2 = u := by
  let f : O[X] := X ^ 2 - X + C (1 - u)
  have div : (2 : O) ∣ 1 - u := by
    rw [← neg_sub u 1, dvd_neg]
    exact dvd_trans (dvd_pow_self _ (by omega)) hu
  have small : ‖1 - u‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr div
  have h : ‖aeval (0 : O) f‖ < ‖aeval (0 : O) f.derivative‖ ^ 2 := by
    simpa [f, derivative_sub, derivative_add] using small
  obtain ⟨x, hx, near, _, only⟩ := hensels_lemma h
  have fx : 1 - x + x ^ 2 = u := by simp [f] at hx; linear_combination hx
  have nx : ‖x‖ < 1 := by simpa [f, derivative_add, derivative_sub] using near
  have un : IsUnit (x - 1) := by
    rw [← neg_sub 1 x, IsUnit.neg_iff]
    exact
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits x
        (fun v => nx.ne (PadicInt.isUnit_iff.mp v))
  have dx : (2 : O) ^ (m + 1) ∣ x := by
    have e : u - 1 = x * (x - 1) := by linear_combination -fx
    rw [e] at hu; exact un.dvd_mul_right.mp hu
  refine ⟨x, ⟨dx, fx⟩, ?_⟩; rintro y ⟨dy, fy⟩; apply only y
  · simp [f]; linear_combination fy
  · have ny :=
      (PadicInt.norm_lt_one_iff_dvd y).mpr (dvd_trans (dvd_pow_self _ (by omega)) dy)
    simpa [f, derivative_add, derivative_sub] using ny

private noncomputable def reduce : QA O →+* QA (ZMod 2)
    where
  toFun z := ⟨toZMod z.re, toZMod z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private lemma resSur : Function.Surjective reduce := by
  rintro ⟨a, b⟩
  exact ⟨⟨a.val, b.val⟩, by ext <;> simp [reduce]⟩

private lemma resKer : RingHom.ker reduce = Ideal.span {(2 : QA O)} := by
  ext z; rcases z with ⟨a, b⟩; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; constructor
  · intro h; have ea := congrArg QuadraticAlgebra.re h
    have eb := congrArg QuadraticAlgebra.im h
    change toZMod a = 0 at ea; change toZMod b = 0 at eb
    have df (x : O) (h : toZMod x = 0) : (2 : O) ∣ x := by
      have hh : x ∈ RingHom.ker (toZMod (p := 2)) := h; rw [ker_toZMod] at hh
      exact
        (norm_lt_one_iff_dvd _).mp
          ((lt_of_le_of_ne (norm_le_one x)
            (fun e => (IsLocalRing.mem_maximalIdeal _).mp hh (isUnit_iff.mpr e))))
    obtain ⟨r, hr⟩ := df a ea; obtain ⟨s, hs⟩ := df b eb
    exact ⟨⟨r, s⟩, by ext <;> simp [hr, hs]⟩
  · rintro ⟨w, hw⟩
    rw [hw, map_mul, map_ofNat, show (2 : QA (ZMod 2)) = 0 from by decide +kernel,
      zero_mul]

private lemma finiteField : IsField (QA (ZMod 2)) := by
  have quarticResidue : Fact (∀ r : ZMod 2, r ^ 2 ≠ (-1) + (-1) * r) := ⟨by decide⟩
  exact Field.toIsField _

/-- **The norm on each principal unit layer of the unramified dyadic quadratic field.**
In the basis 1,ω with ω²+ω+1=0, every principal unit of level m+1 is the norm of a unique
unit on the line 1+sω with 2ᵐ⁺¹ dividing s. On the first graded quotient the norm reads off
the coefficient of ω; with n further binary digits each target fiber has 2ⁿ elements.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, III, Proposition 1.2 and Lemma 1.3, pp. 98–99; I, Example 3.13(a), p. 44. Milne proves unramified unit norm surjectivity by the graded trace, and Example 3.13(a) shows that adjoining a primitive cube root of 1 to $\mathbb Q_2$ gives an unramified quadratic extension whose residue field has four elements. The section and finite fiber counts are derived here.
-/
public theorem dyadic_unramified_quadratic_norm_on_each_unit_layer :
    let O := ℤ_[2]
    let K := ℚ_[2]
    let L := QuadraticAlgebra K (-1) (-1)
    let S := QuadraticAlgebra O (-1) (-1)
    IsField L ∧
      (∀ z : L, IsIntegral O z ↔ ∃ a b : O, z.re = (a : K) ∧ z.im = (b : K)) ∧
        IsField (QuadraticAlgebra (ZMod 2) (-1) (-1)) ∧
          Nonempty ((S ⧸ Ideal.span {(2 : S)}) ≃+* QuadraticAlgebra (ZMod 2) (-1) (-1)) ∧
            ∀ m : ℕ,
              let d : O := 2 ^ (m + 1)
              (∀ z : S, (∃ a b : O, z = ⟨1 + d * a, d * b⟩) → IsUnit z) ∧
                (Set.range
                      (fun p : O × O => Algebra.norm O (⟨1 + d * p.1, d * p.2⟩ : S)) =
                    {u : O | d ∣ u - 1}) ∧
                  (∀ u : O,
                      d ∣ u - 1 → ∃! s : O, d ∣ s ∧ Algebra.norm O (⟨1, s⟩ : S) = u) ∧
                    (∀ a b : O,
                        Algebra.norm O (⟨1 + d * a, d * b⟩ : S) =
                            1 + d * (2 * a - b + d * (a ^ 2 - a * b + b ^ 2)) ∧
                          toZMod (2 * a - b + d * (a ^ 2 - a * b + b ^ 2)) = toZMod b) ∧
                      (∀ n (a b : O),
                          (2 : O) ^ (m + 1 + n) ∣ d * a - d * b ↔ (2 : O) ^ n ∣ a - b) ∧
                        ∀ n (u : ZMod (2 ^ n)),
                          Nat.card
                              { p : ZMod (2 ^ n) × ZMod (2 ^ n) //
                                2 * p.1 - p.2 +
                                    (2 : ZMod (2 ^ n)) ^ (m + 1) *
                                      (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) =
                                  u } =
                            2 ^ n := by
  refine ⟨dyadicField, integralPair, finiteField, ⟨?_⟩, ?_⟩
  · rw [← resKer]; exact RingHom.quotientKerEquivOfSurjective resSur
  · intro m d
    have rr (a b : O) : toZMod (2 * a - b + d * (a ^ 2 - a * b + b ^ 2)) = toZMod b := by
      have zz : toZMod d = 0 := by
        dsimp [d]
        rw [map_pow, map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_pow (by omega)]
      simp only [map_add, map_sub, map_mul, map_ofNat, zz, show (2 : ZMod 2) = 0 from rfl,
        zero_mul, zero_sub, add_zero]
      exact (by decide : ∀ r : ZMod 2, -r = r) _
    have sec (u : O) (hu : d ∣ u - 1) :
      ∃! s : O, d ∣ s ∧ Algebra.norm O (⟨1, s⟩ : QA O) = u := by
      simpa only [normForm, one_pow, one_mul] using sectionLift m u hu
    refine ⟨?_, ?_, sec, fun a b => ⟨scaled .., rr a b⟩, ?_, fibers m⟩
    · rintro _ ⟨a, b, rfl⟩; apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      rw [← Algebra.norm_quadraticAlgebra_apply, scaled]
      let t := 2 * a - b + d * (a ^ 2 - a * b + b ^ 2)
      have ne : ¬IsUnit (-(d * t)) := by
        intro h
        have hh : IsUnit (2 : O) :=
          isUnit_of_dvd_unit (dvd_trans (dvd_pow_self _ (by omega)) (dvd_mul_right d t))
            (by simpa only [neg_neg] using h.neg)
        exact (PadicInt.irreducible_p (p := 2)).not_isUnit hh
      simpa [t] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(d * t)) ne
    · ext u; constructor
      · rintro ⟨⟨a, b⟩, rfl⟩; change d ∣ Algebra.norm O (⟨1 + d * a, d * b⟩ : QA O) - 1
        rw [scaled]; simp
      · intro hu; obtain ⟨s, ⟨hs, eq⟩, _⟩ := sec u hu; obtain ⟨b, rfl⟩ := hs
        exact ⟨(0, b), by simpa using eq⟩
    · intro n a b; rw [pow_add, ← mul_sub]
      exact mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (2 : O) ≠ 0))


end PadicInt
