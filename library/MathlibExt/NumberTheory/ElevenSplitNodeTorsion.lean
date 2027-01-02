/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic

/-!
# The split node at eleven and rational five-torsion

## References

* J. S. Milne, *Elliptic Curves*, second edition, II, Exercise 3.2.
-/
namespace WeierstrassCurve
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
private abbrev integralE : WeierstrassCurve ℤ :=
  ⟨0, -1, 1, -10, -20⟩

private noncomputable abbrev eR (R : Type*) [CommRing R] :=
  integralE.map (Int.castRingHom R)

private lemma disc : integralE.Δ = -(11 : ℤ) ^ 5 := by decide +kernel

private lemma inv4 : integralE.c₄ = 496 := by decide +kernel

private lemma valDisc (p : ℕ) [Fact p.Prime] :
    ((eR ℚ_[p]).Δ).valuation = if p = 11 then 5 else 0 := by
  have he : (eR ℚ_[p]).Δ = (((integralE.Δ : ℤ) : ℚ) : ℚ_[p]) := by
    rw [map_Δ, Rat.cast_intCast]; rfl
  rw [he, disc, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  rw [Padic.valuation_ratCast, padicValRat.neg, padicValRat.pow]; split
  · subst p
    rw [show (11 : ℚ) = ((11 : ℕ) : ℚ) by norm_num, padicValRat.self (by decide)]
    norm_num
  · rename_i ne
    have notdv : ¬(p : ℤ) ∣ (11 : ℤ) := fun h =>
      ne
        ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 11)).mp
          (by exact_mod_cast h))
    rw [show (11 : ℚ) = ((11 : ℤ) : ℚ) by norm_num, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd notdv]
    norm_num

private lemma minVal (p : ℕ) [Fact p.Prime] (v : VariableChange ℚ_[p])
    (M : WeierstrassCurve ℤ_[p]) (h : v • eR ℚ_[p] = M.map (algebraMap ℤ_[p] ℚ_[p])) :
    (if p = 11 then 5 else 0 : ℤ) ≤ ((M.Δ : ℚ_[p])).valuation := by
  have e := congrArg Δ h
  rw [variableChange_Δ, WeierstrassCurve.map_Δ M, Units.val_inv_eq_inv_val] at e
  change (v.u.val)⁻¹ ^ 12 * (eR ℚ_[p]).Δ = (M.Δ : ℚ_[p]) at e
  have dn : (eR ℚ_[p]).Δ ≠ 0 := by rw [map_Δ, disc]; norm_num
  have eq := congrArg Padic.valuation e
  rw [Padic.valuation_mul (pow_ne_zero _ (inv_ne_zero v.u.ne_zero)) dn,
    Padic.valuation_pow, Padic.valuation_inv, valDisc] at eq
  have pos : 0 ≤ ((M.Δ : ℚ_[p])).valuation :=
    (Padic.norm_le_one_iff_val_nonneg _).mp M.Δ.prop
  by_cases hp : p = 11 <;> simp only [hp, ite_true, ite_false] at eq ⊢ <;> omega

private abbrev form {R : Type*} [CommRing R] (x y : R) :=
  y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20)

private lemma eqForm {R : Type*} [CommRing R] (x y : R) :
    (eR R).toAffine.Equation x y ↔ form x y = 0 := by
  rw [Affine.equation_iff, sub_eq_zero]
  dsimp [eR, integralE, form, WeierstrassCurve.map]; push_cast
  constructor <;> intro h <;> linear_combination h

private lemma redGood (p : ℕ) [Fact p.Prime] : (eR (ZMod p)).IsElliptic ↔ p ≠ 11 := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, map_Δ, disc, map_neg, map_pow]
  have e : ((Int.castRingHom (ZMod p)) 11) = ((11 : ℕ) : ZMod p) := by
    simp only [map_ofNat, Nat.cast_ofNat]
  rw [e, neg_ne_zero, pow_ne_zero_iff (by decide : 5 ≠ 0), ne_eq,
    ZMod.natCast_eq_zero_iff,
    Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 11)]

private lemma node (x y : ZMod 11) :
    ((eR (ZMod 11)).toAffine.Equation x y ∧ ¬(eR (ZMod 11)).toAffine.Nonsingular x y) ↔
      x = 5 ∧ y = 5 :=
  by rw [Affine.nonsingular_iff', eqForm]; revert x y; decide +kernel

private lemma tangent (u v : ZMod 11) :
    form (5 + u) (5 + v) = (v - 5 * u) * (v + 5 * u) - u ^ 3 := by
  revert u v
  decide +kernel

private noncomputable abbrev EQ :=
  integralE⁄ℚ

private lemma ns (x y : ℚ) (h : form x y = 0) : EQ.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (W := EQ)
        (by change (eR ℚ).Δ ≠ 0; rw [map_Δ, disc]; norm_num)).mp
    ((eqForm x y).mpr h)

private noncomputable def p5 : EQ.Point :=
  .some 5 5 (ns 5 5 (by norm_num [form]))

private noncomputable def q5 : EQ.Point :=
  .some 16 (-61) (ns 16 (-61) (by norm_num [form]))

private lemma sums : p5 + p5 = q5 ∧ q5 + q5 = -p5 := by
  constructor <;> unfold p5 q5 <;>
        rw [add_self_of_Y_ne
            (by norm_num [Affine.negY, eR, integralE, WeierstrassCurve.map])] <;>
      simp only [neg_some, some.injEq, Affine.addX, Affine.addY, Affine.negAddY,
        Affine.slope, Affine.negY] <;>
    norm_num [EQ, eR, integralE, WeierstrassCurve.map]

private lemma orderP : addOrderOf p5 = 5 := by
  have pf : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply addOrderOf_eq_prime _ (some_ne_zero _); have hs := sums
  calc
    (5 : ℕ) • p5 = (p5 + p5) + (p5 + p5) + p5 := by abel
    _ = 0 := by rw [hs.1, hs.2, neg_add_cancel]

private lemma count2 :
    Fintype.card { xy : ZMod 2 × ZMod 2 // form xy.1 xy.2 = 0 } + 1 = 5 := by
  decide +kernel

private lemma count3 :
    Fintype.card { xy : ZMod 3 × ZMod 3 // form xy.1 xy.2 = 0 } + 1 = 5 := by
  decide +kernel

private lemma small (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3) :
    Nat.card (eR (ZMod p)).toAffine.Point = 5 := by
  have el := (redGood p).mpr (by omega)
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one]
  have ee :
    { xy : ZMod p × ZMod p // (eR (ZMod p)).toAffine.Equation xy.1 xy.2 } ≃
      { xy : ZMod p × ZMod p // form xy.1 xy.2 = 0 } :=
    Equiv.subtypeEquivRight (fun t => eqForm t.1 t.2)
  rw [Nat.card_congr ee, Nat.card_eq_fintype_card]; rcases hp with rfl | rfl
  · exact count2
  · exact count3

private lemma dvSmall {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) (P : EQ.Point)
    (cp : p.Coprime (addOrderOf P)) : addOrderOf P ∣ 5 := by
  let n := addOrderOf P
  have d : ¬(p : ℤ) ∣ integralE.Δ := by rw [disc]; rcases hp with rfl | rfl <;> decide
  let R := reduceRationalTorsion integralE p d (m := n) cp
  have I := reduceRationalTorsion_injective integralE p d cp
  let inc := (Submodule.torsionBy ℤ (integralE⁄ℚ).Point (n : ℤ)).subtype.toAddMonoidHom
  let out :=
    (Submodule.torsionBy ℤ (integralE⁄(ZMod p)).Point (n : ℤ)).subtype.toAddMonoidHom
  let i : Submodule.torsionBy ℤ (integralE⁄ℚ).Point (n : ℤ) :=
    ⟨P, by change (n : ℤ) • P = 0; rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero _⟩
  have ord := addOrderOf_injective inc Subtype.val_injective i
  have ord2 := addOrderOf_injective (out.comp R) (Subtype.val_injective.comp I) i
  have dv := addOrderOf_dvd_natCard ((out.comp R) i); change addOrderOf P = _ at ord
  rw [ord, ← ord2]; convert dv using 1; exact (small _ hp).symm

private lemma orderDvd (P : EQ.Point) (h : IsOfFinAddOrder P) : addOrderOf P ∣ 5 := by
  have pos := addOrderOf_pos_iff.mpr h; by_cases he : 2 ∣ addOrderOf P
  · obtain ⟨k, hk⟩ := he; have kn : k ≠ 0 := by omega
    have kd : k ∣ addOrderOf P := hk ▸ dvd_mul_left _ _
    have ko := addOrderOf_nsmul_of_dvd kn kd
    rw [hk, Nat.mul_div_cancel _ (by omega : 0 < k)] at ko
    have bad := dvSmall (p := 3) (Or.inr rfl) (k • P) (by rw [ko]; decide)
    rw [ko] at bad; exact (by decide : ¬2 ∣ 5) bad |>.elim
  · exact dvSmall (p := 2) (Or.inl rfl) P (Nat.prime_two.coprime_iff_not_dvd.mpr he)

private lemma whole (P : EQ.Point) : IsOfFinAddOrder P ↔ P ∈ AddSubgroup.zmultiples p5 := by
  let T := Submodule.torsionBy ℤ EQ.Point (5 : ℤ); let H := T.toAddSubgroup
  have td (X : EQ.Point) : X ∈ H ↔ (5 : ℕ) • X = 0 := by change ((5 : ℤ) • X = 0) ↔ _; rfl
  have bound := Nat.card_le_card_of_injective
    (reduceRationalTorsion integralE 2 (by rw [disc]; decide) (by decide : Nat.Coprime 2 5))
    (reduceRationalTorsion_injective ..)
  let U := Submodule.torsionBy ℤ (integralE⁄(ZMod 2)).Point (5 : ℤ)
  have le := Nat.card_le_card_of_injective (U.subtype) Subtype.val_injective
  have ce : Nat.card (integralE⁄(ZMod 2)).Point = 5 := small 2 (Or.inl rfl); rw [ce] at le
  have fin : Finite H :=
    Finite.of_injective
      (reduceRationalTorsion integralE 2 (by rw [disc]; decide)
        (by decide : Nat.Coprime 2 5))
      (reduceRationalTorsion_injective ..)
  have hp := (td p5).mpr (by rw [← orderP]; apply addOrderOf_nsmul_eq_zero)
  have he : AddSubgroup.zmultiples p5 = H :=
    AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hp)
      (by rw [Nat.card_zmultiples, orderP]; exact bound.trans le)
  rw [he, td]
  exact
    ⟨fun h => addOrderOf_dvd_iff_nsmul_eq_zero.mp (orderDvd P h), fun h =>
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨5, by decide, h⟩⟩

private lemma four (P : EQ.Point) (h : IsOfFinAddOrder P) (nz : P ≠ 0) :
    P = p5 ∨ P = q5 ∨ P = -q5 ∨ P = -p5 := by
  classical
  have fp : IsOfFinAddOrder p5 := addOrderOf_pos_iff.mp (orderP ▸ (by decide : 0 < 5))
  have hm := (fp.mem_zmultiples_iff_mem_range_addOrderOf).mp ((whole P).mp h)
  obtain ⟨k, lt, e⟩ := Finset.mem_image.mp hm; rw [Finset.mem_range, orderP] at lt
  have h2 : (2 : ℕ) • p5 = q5 := (two_nsmul _).trans sums.1
  have h4 : (4 : ℕ) • p5 = -p5 := by rw [show 4 = 2 + 2 by decide, add_nsmul, h2, sums.2]
  have h5 : (5 : ℕ) • p5 = 0 := orderP ▸ addOrderOf_nsmul_eq_zero _
  have h3 : (3 : ℕ) • p5 = -q5 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← h2, ← add_nsmul]; exact h5
  interval_cases k <;> simp_all

private lemma badFour (P : EQ.Point) (h : IsOfFinAddOrder P) (nz : P ≠ 0) :
    ∃ (x y : ℤ) (ns : EQ.Nonsingular (x : ℚ) (y : ℚ)),
      P = .some _ _ ns ∧ (x : ZMod 11) = 5 ∧ (y : ZMod 11) = 5 := by
  rcases four P h nz with rfl | rfl | rfl | rfl
  · exact ⟨5, 5, _, rfl, by decide, by decide⟩
  · exact ⟨16, -61, _, rfl, by decide, by decide⟩
  · refine ⟨16, 60, ns 16 60 (by norm_num [form]), ?_, by decide, by decide⟩; unfold q5
    rw [neg_some, some.injEq]; norm_num [Affine.negY, eR, integralE, WeierstrassCurve.map]
  · have negP : -p5 = Affine.Point.some 5 (-6) (ns 5 (-6) (by norm_num [form])) := by
      unfold p5; rw [neg_some, some.injEq]
      norm_num [EQ, Affine.negY, integralE, WeierstrassCurve.map]
    exact ⟨5, -6, _, negP, by decide, by decide⟩

/-- **The split node at eleven and its rational torsion lifts.**
The integral equation $y^2+y=x^3-x^2-10x-20$ has minimal discriminant $-11^5$ and good
reduction exactly away from eleven. At eleven its only singular point is $(5,5)$, with
tangent slopes $5$ and $-5$. The rational torsion is cyclic of order five, generated by
$(5,5)$. All four nonidentity torsion points have integral coordinates and reduce to this
one singular point.

Source: posed as an exercise in J. S. Milne, [*Elliptic
Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second edition, II, Exercise 3.2, p.
61. The node, the rational torsion and its specialization are derived here.
-/
public theorem eleven_split_node_and_specialization_of_five_torsion :
    let I : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩
    let E := I⁄ℚ
    let B := I⁄(ZMod 11)
    I.Δ = -(11 : ℤ) ^ 5 ∧
      I.c₄ = 496 ∧
        (∀ (p : ℕ) [Fact p.Prime], (I⁄(ZMod p)).IsElliptic ↔ p ≠ 11) ∧
          (∀ (p : ℕ) [Fact p.Prime],
              (I⁄ℚ_[p]).Δ.valuation = (if p = 11 then 5 else 0) ∧
                ∀ (v : VariableChange ℚ_[p]) (M : WeierstrassCurve ℤ_[p]),
                  v • (I⁄ℚ_[p]) = M.map (algebraMap ℤ_[p] ℚ_[p]) →
                    (if p = 11 then 5 else 0 : ℤ) ≤ ((M.Δ : ℚ_[p])).valuation) ∧
            (∀ x y : ZMod 11,
                B.toAffine.Equation x y ∧ ¬B.toAffine.Nonsingular x y ↔ x = 5 ∧ y = 5) ∧
              (∀ u v : ZMod 11,
                  (5 + v) ^ 2 + (5 + v) -
                      ((5 + u) ^ 3 - (5 + u) ^ 2 - 10 * (5 + u) - 20) =
                    (v - 5 * u) * (v + 5 * u) - u ^ 3) ∧
                Nat.card (I⁄(ZMod 2)).Point = 5 ∧
                  Nat.card (I⁄(ZMod 3)).Point = 5 ∧
                    ∃ (ns : E.toAffine.Nonsingular 5 5) (nt :
                      E.toAffine.Nonsingular 16 (-61)),
                      let P := Affine.Point.some 5 5 ns
                      let Q := Affine.Point.some 16 (-61) nt
                      addOrderOf P = 5 ∧
                        P + P = Q ∧
                          (∀ X : E.Point,
                              IsOfFinAddOrder X ↔ X ∈ AddSubgroup.zmultiples P) ∧
                            (∀ X : E.Point,
                                IsOfFinAddOrder X →
                                  X ≠ 0 → X = P ∨ X = Q ∨ X = -Q ∨ X = -P) ∧
                              ∀ X : E.Point,
                                IsOfFinAddOrder X →
                                  X ≠ 0 →
                                    ∃ (x y : ℤ) (hx :
                                      E.toAffine.Nonsingular (x : ℚ) (y : ℚ)),
                                      X = .some _ _ hx ∧
                                        (x : ZMod 11) = 5 ∧ (y : ZMod 11) = 5 := by
  intro I E B
  exact
    ⟨disc, inv4, fun p _ => redGood p, fun p _ => ⟨valDisc p, minVal p⟩, node, tangent,
      small 2 (Or.inl rfl), small 3 (Or.inr rfl), _, _, orderP, sums.1, whole, four,
      badFour⟩


end WeierstrassCurve
