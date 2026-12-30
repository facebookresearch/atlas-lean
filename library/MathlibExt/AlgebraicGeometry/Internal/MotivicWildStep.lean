/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildParameter
public import MathlibExt.AlgebraicGeometry.Internal.MotivicOrigin
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The characteristic-five calculation on the split field

After mapping the coefficient field by Frobenius the twists sit in a rational field. Here
we recover the transformed rational parameter, derive its equation and compare the weights.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic

variable {k L : Type} [Field k] [Field L] {a : k}

/-- The function on the common cubic which occurs on the second chart. -/
def w (a : k) : CubicField a := ellipticWeight a / algebraMap k (CubicField a) a

/-- For `a ≠ 0` and elliptic `model a` over algebraically closed `k`, the normalised weight `w a`
is not a fifth power. -/
theorem w_not_fifth [IsAlgClosed k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (z : CubicField a) : z ^ 5 ≠ w a := by
  intro h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 5)
  let i := algebraMap k (CubicField a)
  apply weight_not_fifth hΔ (z * i b)
  rw [mul_pow, ← map_pow, hb, h, w]
  exact div_mul_cancel₀ _ ((_root_.map_ne_zero i).mpr ha)

/-- For `a ≠ 0` with elliptic `model a` and nonzero `c₄,c₆` over algebraically closed `k`, no
`k`-automorphism sends `w a` to its square modulo fifth powers. -/
theorem w_obstruction [IsAlgClosed k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) (e : CubicField a ≃ₐ[k] CubicField a)
    (z : CubicField a) : e (w a) ≠ w a ^ 2 * z ^ 5 := by
  intro h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 5)
  let i := algebraMap k (CubicField a)
  have hne : i a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  apply weight_obstruction hΔ h₄ h₆ e (z / i b)
  change e (ellipticWeight a / i a) = (ellipticWeight a / i a) ^ 2 * z ^ 5 at h
  rw [map_div₀, show e (i a) = i a from e.commutes a, div_eq_iff hne] at h
  rw [h, div_pow z, ← map_pow, hb]
  field_simp

namespace Wild

private instance primeFiveStep : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem two_ne [CharP L 5] : (2 : L) ≠ 0 := by
  have h := (CharP.cast_eq_zero_iff L 5 2).not.mpr (by decide)
  simpa using h

/-- Over a field of characteristic five, `S` commutes with the fifth-power map. -/
theorem S_frob [CharP L 5] (x : L) : S x ^ 5 = S (x ^ 5) := by
  unfold S
  rw [add_pow_char, ← pow_mul, ← pow_mul, Nat.mul_comm 4 5]

/-- In characteristic five, given `β⁵ = S(T)² U⁵` with `U`, `S T` and `2*T - S T` nonzero, recover
a fifth root `g` of `T` satisfying `β = U * S g ^ 2` and `S g ≠ 0`. -/
theorem recover [CharP L 5] {T β U : L} (ht : 2 * T - S T ≠ 0)
    (hs : S T ≠ 0) (hu : U ≠ 0) (he : β ^ 5 = S T ^ 2 * U ^ 5) :
    ∃ g : L, g ^ 5 = T ∧ β = U * S g ^ 2 ∧ S g ≠ 0 := by
  let v := β / U
  let R := v ^ 3 / S T
  have hv : v ^ 5 = S T ^ 2 := by
    rw [show v = _ from rfl, div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]
  have hr₂ : R ^ 2 = v := by
    rw [show R = _ from rfl, div_pow, div_eq_iff (pow_ne_zero _ hs), ← pow_mul, ← hv]
    ring
  have hr : R ^ 5 = S T := by
    rw [show R = _ from rfl, div_pow, ← pow_mul, Nat.mul_comm 3 5, pow_mul, hv,
      div_eq_iff (pow_ne_zero _ hs)]
    ring
  let P := R ^ 2 - 4 * T
  let Q := 2 * T - S T
  have hp : P ^ 5 = Q ^ 2 := by
    change frobenius L 5 (R ^ 2 - 4 * T) = Q ^ 2
    rw [map_sub, map_pow, map_mul, map_ofNat, show frobenius L 5 R = S T from hr]
    change S T ^ 2 - 4 * T ^ 5 = (2 * T - S T) ^ 2
    unfold S
    ring
  have hq : Q ≠ 0 := ht
  have hfrac : (Q / P ^ 2) ^ 5 = Q := by
    rw [div_pow, ← pow_mul, Nat.mul_comm 2 5, pow_mul, hp,
      div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hq))]
    ring
  let g := (R + Q / P ^ 2) / 2
  have hg : g ^ 5 = T := by
    change frobenius L 5 ((R + Q / P ^ 2) / 2) = T
    rw [map_div₀, map_add, map_ofNat, show frobenius L 5 R = S T from hr,
      show frobenius L 5 (Q / P ^ 2) = Q from hfrac, div_eq_iff two_ne]
    dsimp only [Q]
    ring
  have hh : S g = R := by
    apply frobenius_inj L 5
    change S g ^ 5 = R ^ 5
    rw [S_frob, hg, hr]
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hh, hr₂]
    exact (mul_div_cancel₀ _ hu).symm
  · intro h
    exact hs (by rw [← hr, ← hh, h, zero_pow (by decide : 5 ≠ 0)])

section Derivative

variable [Algebra k L] [CharP L 5]

/-- In characteristic five, `D (S z) = A z * D z`. -/
theorem derivative_S (D : Derivation k L L) (z : L) : D (S z) = A z * D z := by
  have h₅ : (5 : L) = 0 := by simpa using CharP.cast_eq_zero L 5
  have h₄ : (4 : L) = -1 := by linear_combination h₅
  rw [S, A, map_add, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  rw [h₄]
  ring

/-- Differentiating a solution in which `U` is constant. -/
theorem parameter_equation (D : Derivation k L L) {g U β l : L} (hu : U ≠ 0)
    (hg : S g ≠ 0) (hU : D U = 0) (hβ : D β = l * β) (he : β = U * S g ^ 2) :
    2 * A g * D g = l * S g := by
  have h := congrArg D he
  rw [hβ, he, D.leibniz, hU, smul_zero, add_zero, D.leibniz_pow, derivative_S,
    nsmul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  apply mul_left_cancel₀ (mul_ne_zero hu hg)
  linear_combination -h

/-- In characteristic five, if `β = U * S g ^ 2`, `w = V * S z`, `D U = D V = 0`, `V` and `S z` are
nonzero and `S g = r ^ 5 * S z`, then `D (β / w ^ 2) = 0`. -/
private theorem ratio_in_kernel (D : Derivation k L L) {β w U V z g r : L}
    (hU : D U = 0) (hV : D V = 0) (hz : S z ≠ 0) (hv : V ≠ 0)
    (hβ : β = U * S g ^ 2) (hw : w = V * S z) (hr : S g = r ^ 5 * S z) :
    D (β / w ^ 2) = 0 := by
  have he : β / w ^ 2 = U * (r ^ 5) ^ 2 / V ^ 2 := by
    rw [hβ, hw, hr]
    field_simp
  have hr' : D (r ^ 5) = 0 := by
    rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero L 5, zero_mul]
  rw [he, D.leibniz_div, D.leibniz, D.leibniz_pow, hr', D.leibniz_pow, hU, hV]
  simp

end Derivative

/-- A derivation on the elliptic coefficient field which takes the weight to itself. -/
theorem normal_derivative [IsAlgClosed k] [CharP k 5] (ha : a ≠ 0)
    (hΔ : (model a).IsElliptic) {D : Derivation k (CubicField a) (CubicField a)}
    (hd : Tangent (model a) D) (hx : D (Xf (model a)) ≠ 0) :
    ∃ d : Derivation k (CubicField a) (CubicField a), d (w a) = w a ∧
      ∀ y, d y = 0 → ∃ r, r ^ 5 = y := by
  have hw : w a ≠ 0 := fun h => w_not_fifth ha hΔ 0 (by simp [h])
  have hn : D (w a) ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := tangent_kernel_pos _ hd hx 5 h
    exact w_not_fifth ha hΔ r hr
  let d := (w a / D (w a)) • D
  have he (y : CubicField a) : d y = w a / D (w a) * D y := rfl
  refine ⟨d, by rw [he, div_mul_cancel₀ _ hn], ?_⟩
  intro y hy
  rw [he] at hy
  exact tangent_kernel_pos _ hd hx 5 ((mul_eq_zero.mp hy).resolve_left (div_ne_zero hw hn))

/-- The last contradiction on the coefficient field. No root need be extracted in the
ambient rational field. -/
private theorem impossible_ratio [IsAlgClosed k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0)
    (σ : CubicField a ≃ₐ[k] CubicField a) (d : Derivation k (CubicField a) (CubicField a))
    (hk : ∀ y, d y = 0 → ∃ r, r ^ 5 = y) : d (σ (w a) / w a ^ 2) ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := hk _ h
  have hw : w a ≠ 0 := fun h => w_not_fifth ha hΔ 0 (by simp [h])
  apply w_obstruction ha hΔ h₄ h₆ σ r
  rw [hr, mul_div_cancel₀ _ (pow_ne_zero _ hw)]

open Polynomial

section Extension

open TrivSqZeroExt

variable {B : Type} [Field B] [Algebra k B] [Algebra k L]

private def coeff_lift (i : B →ₐ[k] L) (d : Derivation k B B) : B →ₐ[k] TrivSqZeroExt L L where
  toFun b := (i b, i (d b))
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one i
    · change i (d 1) = 0
      rw [d.map_one_eq_zero, map_zero]
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero i
    · change i (d 0) = 0
      rw [map_zero, map_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add i x y
    · change i (d (x + y)) = i (d x) + i (d y)
      rw [map_add, map_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul i x y
    · let X : TrivSqZeroExt L L := (i x, i (d x))
      let Y : TrivSqZeroExt L L := (i y, i (d y))
      change i (d (x * y)) = (X * Y).snd
      rw [snd_mul, IsCentralScalar.op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
      change i (d (x * y)) = i x * i (d y) + i y * i (d x)
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  commutes' a := by
    apply TrivSqZeroExt.ext
    · exact i.commutes a
    · change i (d (algebraMap k B a)) = 0
      rw [d.map_algebraMap, map_zero]

/-- Extend a derivation to a purely transcendental field with one new coordinate. -/
theorem extend_rational (i : B →ₐ[k] L) (d : Derivation k B B) (X₀ Y₀ : L)
    (j : B[X] →+* L) (hj : Function.Injective j) (hc : ∀ b, j (C b) = i b) (hx : j X = X₀)
    (hf : ∀ y : L, ∃ p q : B[X], y = j p / j q) :
    ∃ D : Derivation k L L, (∀ b, D (i b) = i (d b)) ∧ D X₀ = Y₀ := by
  let alg : Algebra B[X] L := j.toAlgebra
  have : IsScalarTower k B[X] L := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap k L a = j (C (algebraMap k B a))
    rw [hc, i.commutes])
  have : FaithfulSMul B[X] L := (faithfulSMul_iff_algebraMap_injective B[X] L).mpr hj
  have : IsFractionRing B[X] L := by apply IsFractionRing.of_field; exact hf
  let c := coeff_lift i d
  let z : TrivSqZeroExt L L := (X₀, Y₀)
  let f : B[X] →ₐ[k] TrivSqZeroExt L L := {
    toRingHom := Polynomial.eval₂RingHom c.toRingHom z
    commutes' := fun a => by
      change eval₂ c.toRingHom z (C (algebraMap k B a)) = _
      rw [eval₂_C]
      exact c.commutes a }
  have hfc (b : B) : f (C b) = c b := eval₂_C _ _
  have hfx : f X = z := eval₂_X _ _
  have hfst (p : B[X]) : (f p).fst = algebraMap B[X] L p := by
    change (f p).fst = j p
    induction p using Polynomial.induction_on' with
    | add x y hx hy => rw [map_add, fst_add, hx, hy, map_add]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, fst_mul, fst_pow, hfc, hfx,
        map_mul, map_pow, hc, hx]
      rfl
  obtain ⟨D, hD⟩ := Elliptic.derive_of_dual f hfst
  refine ⟨D, fun b => ?_, ?_⟩
  · have h := hD (C b)
    change D (j (C b)) = _ at h
    rw [hc, hfc] at h
    exact h
  · have h := hD X
    change D (j X) = _ at h
    rw [hx, hfx] at h
    exact h

end Extension

/-- Over algebraically closed `k` of characteristic five, let `a ≠ 0` with elliptic `model a` and
nonzero `c₄,c₆`. Suppose the coefficient derivation has only fifth powers in its kernel, the
injective reciprocal charts agree on coefficients and `D` extends that derivation, with
`A(z) D z = S(z)` for `z = j X`. For a nonconstant reduced `g` with `S g` and `S z` nonzero, the
weight identities for a `k`-automorphism are impossible with nonzero factors `U,V` killed by `D`. -/
theorem no_rational_change [IsAlgClosed k] [CharP k 5] [Algebra k L] [CharP L 5]
    (ha : a ≠ 0) (hΔ : (model a).IsElliptic) (h₄ : (model a).c₄ ≠ 0)
    (h₆ : (model a).c₆ ≠ 0) (σ : CubicField a ≃ₐ[k] CubicField a)
    (d : Derivation k (CubicField a) (CubicField a)) (hk : ∀ y, d y = 0 → ∃ r, r ^ 5 = y)
    (D : Derivation k L L) {j j' : (CubicField a)[X] →+* L}
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (hc : ∀ b, j' (C b) = j (C b)) (hx : j' X = (j X)⁻¹)
    (hc' : ∀ b, D (j (C b)) = j (C (d b))) (hz : A (j X) * D (j X) = S (j X))
    (hz' : S (j X) ≠ 0) {p q : (CubicField a)[X]} (hpq : IsCoprime p q) (hq : q ≠ 0)
    {g U V : L} (hg : g = j p / j q) (hne : S g ≠ 0) (hnc : ∀ b, g ≠ j (C b))
    (hU : D U = 0) (hV : D V = 0) (hu : U ≠ 0) (hv : V ≠ 0)
    (hβ : j (C (σ (w a))) = U * S g ^ 2) (hw : j (C (w a)) = V * S (j X)) : False := by
  let B := CubicField a
  let i : B →+* L := j.comp C
  let β : B := σ (w a)
  have hn : d β ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := hk β h
    apply w_not_fifth ha hΔ (σ.symm r)
    rw [← map_pow, hr]
    exact σ.symm_apply_apply (w a)
  have hβ₀ : β ≠ 0 := fun h => hn (by rw [h, map_zero])
  let l := d β / β
  have hl : l ≠ 0 := div_ne_zero hn hβ₀
  have he : D (i β) = i l * i β := by
    rw [← map_mul, show l * β = d β from div_mul_cancel₀ _ hβ₀]
    exact hc' β
  have heq : 2 * A g * D g = j (C l) * S g := parameter_equation D hu hne hU he hβ
  have h₃ : (3 : k) ≠ 0 := by
    have h := (CharP.cast_eq_zero_iff k 5 3).not.mpr (by decide)
    simpa using h
  let f := algebraMap k B
  have h₂' : (2 : B) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using f.injective.ne (two_ne (L := k))
  have h₃' : (3 : B) ≠ 0 := by simpa only [map_ofNat, map_zero] using f.injective.ne h₃
  have hsplit : Split B := (split_of_closed h₃).map f
  obtain ⟨r, hr⟩ := solution_class hj hj' hc hx (fun b => ⟨d b, hc' b⟩) hz hsplit h₂' h₃'
    hpq hq hl hg hne hnc heq
  have hh : D (i β / i (w a) ^ 2) = 0 := ratio_in_kernel D hU hV hz' hv hβ hw hr
  have hder (b : B) : D (i b) = i (d b) := hc' b
  rw [← map_pow, ← map_div₀, hder] at hh
  exact impossible_ratio ha hΔ h₄ h₆ σ d hk (i.injective (hh.trans (map_zero i).symm))

end Wild

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
