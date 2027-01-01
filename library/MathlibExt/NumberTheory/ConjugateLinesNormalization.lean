/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Normalization of a pair of conjugate lines

## References

* J. S. Milne, *Elliptic Curves*, second edition, I, Example 1.1.
-/
open Polynomial
open scoped TensorProduct
namespace QuadraticAlgebra
private abbrev K :=
  QuadraticAlgebra ℚ 2 0

local instance twoLinesNonsquare : Fact (¬IsSquare (2 : ℚ)) :=
  ⟨by
    intro h; have v : IsSquare ((2 : ℤ) : ℚ) := h
    obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp v
    have hmod := congrArg (Int.castRingHom (ZMod 4)) hz
    have chk : ∀ x : ZMod 4, x * x ≠ 2 := by decide +kernel
    exact chk _ (by simpa only [map_ofNat, map_mul] using hmod.symm)⟩

private abbrev w : K :=
  QuadraticAlgebra.omega

private abbrev B :=
  K[X]

private noncomputable abbrev g : ℚ[X][X] :=
  X ^ 2 - C ((2 : ℚ[X]) * X ^ 2)

private abbrev A :=
  AdjoinRoot g

private noncomputable abbrev base : ℚ[X] →+* B :=
  Polynomial.mapRingHom (algebraMap ℚ K)

private noncomputable abbrev kQ (q : ℚ) :=
  algebraMap ℚ K q

private lemma sqW : w ^ 2 = kQ 2 := by rw [pow_two, omega_mul_omega_eq_mk]; rfl

private noncomputable abbrev H : A →+* B :=
  AdjoinRoot.lift base (C w * X) (by simp [g, base, mul_pow, ← map_pow, sqW, map_ofNat])

private noncomputable abbrev Xbar : A :=
  AdjoinRoot.root g

private noncomputable abbrev Ybar : A :=
  AdjoinRoot.of g X

private lemma hRoot : H Xbar = C w * X :=
  AdjoinRoot.lift_root _

private lemma hBase (a : ℚ[X]) : H (AdjoinRoot.of g a) = base a :=
  AdjoinRoot.lift_of _

private lemma hY : H Ybar = X :=
  (hBase X).trans (Polynomial.map_X _)

private lemma reps (z : A) :
    ∃ a b : ℚ[X], z = AdjoinRoot.of g a + AdjoinRoot.of g b * Xbar := by
  have sq : Xbar ^ 2 = AdjoinRoot.of g (2 * X ^ 2) := by
    have e : AdjoinRoot.mk g g = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk g (X ^ 2 - C ((2 : ℚ[X]) * X ^ 2)) = 0 at e
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at e; exact e
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C q => exact ⟨q, 0, by simp [AdjoinRoot.mk_C]⟩
    | add p q hp hq =>
      obtain ⟨a, b, h⟩ := hp; obtain ⟨c, d, k⟩ := hq
      exact ⟨a + c, b + d, by rw [map_add, h, k, map_add, map_add]; ring⟩
    | monomial n a h =>
      obtain ⟨b, c, hbc⟩ := h; refine ⟨c * (2 * X ^ 2), b, ?_⟩
      rw [pow_succ, ← mul_assoc, map_mul, hbc, AdjoinRoot.mk_X, map_mul, ← sq]
      change _ * Xbar = _; ring

private lemma parts (p : B) : ∃ a b : ℚ[X], p = base a + base b * C w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp; obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add, map_add]; ring⟩
  | monomial n z =>
    refine ⟨monomial n z.re, monomial n z.im, ?_⟩
    change monomial n z = (monomial n z.re).map _ + (monomial n z.im).map _ * C w
    rw [map_monomial, map_monomial, monomial_mul_C, ← map_add]; congr 1
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, w]

private lemma coeffParts (a b : ℚ[X]) (n : ℕ) :
    (base a + base b * C w).coeff n = ⟨a.coeff n, b.coeff n⟩ := by
  rw [coeff_add, coeff_mul_C]; change (a.map _).coeff n + (b.map _).coeff n * w = _
  rw [coeff_map, coeff_map]
  ext <;> simp [w, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private lemma imageReps (a b : ℚ[X]) :
    H (AdjoinRoot.of g a + AdjoinRoot.of g b * Xbar) = base a + base (b * X) * C w := by
  rw [map_add, map_mul, hBase, hBase, hRoot, map_mul,
    show base X = X from Polynomial.map_X _]
  ring

private lemma injectH : Function.Injective H := by
  apply (RingHom.injective_iff_ker_eq_bot H).mpr
  apply (RingHom.ker_eq_bot_iff_eq_zero H).mpr; intro z hz; obtain ⟨a, b, rfl⟩ := reps z
  rw [imageReps] at hz
  have h (i : ℕ) :=
    (coeffParts a (b * X) i).symm.trans (congrArg (fun p : B => p.coeff i) hz)
  have za : a = 0 := by ext i; exact congrArg QuadraticAlgebra.re (h i)
  have zb : b * X = 0 := by ext i; exact congrArg QuadraticAlgebra.im (h i)
  rw [za, (mul_eq_zero.mp zb).resolve_right X_ne_zero]; simp

private lemma rangeH (p : B) : p ∈ Set.range H ↔ (p.coeff 0).im = 0 := by
  constructor
  · rintro ⟨z, rfl⟩; obtain ⟨a, b, rfl⟩ := reps z; rw [imageReps, coeffParts]
    exact coeff_mul_X_zero _
  · obtain ⟨a, b, rfl⟩ := parts p; rw [coeffParts]; intro h
    obtain ⟨d, hd⟩ := X_dvd_iff.mpr h
    exact
      ⟨AdjoinRoot.of g a + AdjoinRoot.of g d * Xbar, by rw [imageReps, hd, mul_comm d X]⟩

private lemma conductorTest (b : B) : (∀ t : B, b * t ∈ Set.range H) ↔ X ∣ b := by
  rw [X_dvd_iff]; constructor
  · intro h; have hi := (rangeH _).mp (h 1); rw [mul_one] at hi
    have hr := (rangeH _).mp (h (C w)); rw [coeff_mul_C, QuadraticAlgebra.im_mul] at hr
    apply QuadraticAlgebra.ext
    · simpa [w] using hr
    · exact hi
  · intro hb t; apply (rangeH _).mpr; rw [Polynomial.mul_coeff_zero, hb, zero_mul]; rfl

private noncomputable abbrev origin : Ideal A :=
  Ideal.span { Xbar, Ybar }

private lemma conductorA (a : A) : a ∈ origin ↔ X ∣ H a := by
  let I : Ideal B := Ideal.span { X }
  have le : origin ≤ I.comap H := by
    apply Ideal.span_le.mpr; rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr (hRoot ▸ dvd_mul_left X (C w))
    · exact Ideal.mem_span_singleton.mpr (hY ▸ dvd_rfl)
  constructor
  · intro h; exact Ideal.mem_span_singleton.mp (le h)
  · obtain ⟨p, q, rfl⟩ := reps a; rw [imageReps, X_dvd_iff, coeffParts]; intro e
    have zp : p.coeff 0 = 0 := congrArg QuadraticAlgebra.re e
    obtain ⟨v, hv⟩ := X_dvd_iff.mpr zp; rw [hv, map_mul]
    exact
      Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [Ybar])))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

noncomputable local instance conjugateNormalizationAlg : Algebra A B :=
  H.toAlgebra

private noncomputable abbrev incl : B →+* RatFunc K :=
  algebraMap B (RatFunc K)

noncomputable local instance conjugateFractionAlg : Algebra A (RatFunc K) :=
  (incl.comp H).toAlgebra

noncomputable local instance conjugateFractionSourceSmul : SMul A (RatFunc K) :=
  conjugateFractionAlg.toSMul

noncomputable local instance conjugateFractionPolySmul : SMul B (RatFunc K) :=
  (inferInstance : Algebra B (RatFunc K)).toSMul

local instance conjugateFractionTower : IsScalarTower A B (RatFunc K) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := RatFunc K) fun _ => rfl

private lemma intPoly (b : B) : IsIntegral A b := by
  obtain ⟨a, c, rfl⟩ := parts b
  have hb (q : ℚ[X]) : IsIntegral A (base q) := by
    rw [← hBase]
    exact isIntegral_algebraMap
  have wI : IsIntegral A (C w : B) := by
    refine ⟨X ^ 2 - C (2 : A), monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← map_pow, sqW]; simp [kQ, map_ofNat]
  exact (hb a).add ((hb c).mul wI)

private lemma fractions : IsFractionRing A (RatFunc K) := by
  have faithful : FaithfulSMul A (RatFunc K) :=
    (faithfulSMul_iff_algebraMap_injective A (RatFunc K)).mpr
      (show Function.Injective (incl.comp H) from
        (RatFunc.algebraMap_injective K).comp injectH)
  apply IsFractionRing.of_field; intro t
  obtain ⟨a, b, nb, ht⟩ := IsFractionRing.div_surjective B t
  have clear (q : B) : X * q ∈ Set.range H :=
    (rangeH _).mpr (by rw [coeff_X_mul_zero]; rfl)
  obtain ⟨s, hs⟩ := clear a; obtain ⟨d, hd⟩ := clear b; refine ⟨s, d, ?_⟩
  change t = incl (H s) / incl (H d); rw [hs, hd, map_mul, map_mul, ← ht]
  exact
    (mul_div_mul_left _ _
        ((map_ne_zero_iff incl (RatFunc.algebraMap_injective K)).mpr X_ne_zero)).symm

private lemma integralExactly (z : RatFunc K) : IsIntegral A z ↔ z ∈ Set.range incl := by
  constructor
  · intro h; exact IsIntegrallyClosed.isIntegral_iff.mp (h.tower_top : IsIntegral B z)
  · rintro ⟨b, rfl⟩; exact (intPoly b).algebraMap

private lemma residueFiber : Ideal.map H origin = Ideal.span {(X : B)} := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr; intro a h
    exact Ideal.mem_span_singleton.mpr ((conductorA a).mp h)
  · apply Ideal.span_le.mpr; intro t ht; obtain rfl := Set.mem_singleton_iff.mp ht
    rw [← hY]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))

private noncomputable abbrev σ : K ≃ₐ[ℚ] K :=
  QuadraticAlgebra.starAlgEquiv

private lemma minusW : σ w = -w := by
  change star w = -w
  ext <;> simp [w, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

private noncomputable def splitFiber : (K ⊗[ℚ] K) ≃ₐ[K] K × K := by
  let d : K →ₐ[K] K × K := (AlgHom.id K K).prod (AlgHom.id K K)
  let c : K →ₐ[ℚ] K × K := (AlgHom.id ℚ K).prod σ.toAlgHom
  let f : (K ⊗[ℚ] K) →ₐ[K] K × K :=
    Algebra.TensorProduct.lift d c (fun _ _ => Commute.all ..)
  have value (z v : K) : f (z ⊗ₜ[ℚ] v) = (z * v, z * σ v) := by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have non : w ≠ 0 := fun e => one_ne_zero (congrArg QuadraticAlgebra.im e)
  have two : (2 : K) ≠ 0 := by exact_mod_cast (by decide : (2 : ℚ) ≠ 0)
  have sur : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨((x + y) / 2) ⊗ₜ[ℚ] (1 : K) + ((x - y) / (2 * w)) ⊗ₜ[ℚ] w, ?_⟩
    rw [map_add, value, value, minusW, map_one]
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  have dim : Module.finrank K (K ⊗[ℚ] K) = Module.finrank K (K × K) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self,
      QuadraticAlgebra.finrank_eq_two]
  exact
    AlgEquiv.ofBijective f
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f :=
              f.toLinearMap)).mpr
          sur,
        sur⟩

private lemma splitValue (z v : K) : splitFiber (z ⊗ₜ[ℚ] v) = (z * v, z * σ v) :=
  rfl

/-- **The normalization of two conjugate lines.**
On the rational plane curve $x^2=2y^2$, put $y=T$ and $x=\sqrt{2}\,T$. The coordinate ring
then consists of the polynomials over the quadratic field with rational constant term. Its
fraction field is the rational function field over that quadratic field, and its integral
closure is the full polynomial ring. The conductor consists of the multiples of $T$; on the
original curve it is the ideal generated by both coordinates. Above the rational origin lies
one reduced closed point of degree two. After extension to the quadratic field it splits in
two, and conjugation exchanges the two branches.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, I, Example 1.1, p. 6. The factorization over the quadratic field is given there;
the normalization, conductor and fiber are derived here.
-/
public theorem conjugate_lines_normalization_and_nonsplit_origin :
    let K := QuadraticAlgebra ℚ 2 0
    letI _twoLinesNoSquare : Fact (¬IsSquare (2 : ℚ)) :=
      ⟨by
        intro h
        obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare ((2 : ℤ) : ℚ) from h)
        have hm := congrArg (Int.castRingHom (ZMod 4)) hz
        exact
          (by decide +kernel : ∀ x : ZMod 4, x * x ≠ 2) _
            (by simpa only [map_ofNat, map_mul] using hm.symm)⟩
    let w : K := QuadraticAlgebra.omega
    let G : ℚ[X][X] := X ^ 2 - C ((2 : ℚ[X]) * X ^ 2)
    let A := AdjoinRoot G
    let O : Ideal A := Ideal.span {AdjoinRoot.root G, AdjoinRoot.of G X}
    ∃ h : A →+* K[X],
      Function.Injective h ∧
        h (AdjoinRoot.root G) = C w * X ∧
          h (AdjoinRoot.of G X) = X ∧
            (∀ b : K[X], b ∈ Set.range h ↔ ∃ q : ℚ, b.coeff 0 = algebraMap ℚ K q) ∧
              (letI _twoLinesPolyAlg := h.toAlgebra;
                letI _twoLinesFracAlg := ((algebraMap K[X] (RatFunc K)).comp h).toAlgebra;
                IsFractionRing A (RatFunc K) ∧
                  ∀ z : RatFunc K,
                    IsIntegral A z ↔ z ∈ Set.range (algebraMap K[X] (RatFunc K))) ∧
                (∀ b : K[X], (∀ t : K[X], b * t ∈ Set.range h) ↔ X ∣ b) ∧
                  (∀ a : A, a ∈ O ↔ X ∣ h a) ∧
                    (Ideal.map h O = Ideal.span { X }) ∧
                      Nonempty ((K[X] ⧸ Ideal.map h O) ≃ₐ[K] K) ∧
                        Module.finrank ℚ K = 2 ∧
                          ∃ e : (K ⊗[ℚ] K) ≃ₐ[K] K × K,
                            ∀ t z : K,
                              e (t ⊗ₜ[ℚ] z) =
                                  (t * z, t * QuadraticAlgebra.starAlgEquiv z) ∧
                                e (t ⊗ₜ[ℚ] QuadraticAlgebra.starAlgEquiv z) =
                                  ((e (t ⊗ₜ[ℚ] z)).2, (e (t ⊗ₜ[ℚ] z)).1) := by
  intro K' w' G A' O
  refine
    ⟨H, injectH, hRoot, hY, ?_, ⟨fractions, integralExactly⟩, conductorTest, conductorA,
      residueFiber, ?_, QuadraticAlgebra.finrank_eq_two .., splitFiber, ?_⟩
  · intro b; rw [rangeH]; constructor
    · intro eq; exact ⟨(b.coeff 0).re, QuadraticAlgebra.ext rfl eq⟩
    · rintro ⟨q, eq⟩; rw [eq]; rfl
  · have eq : Ideal.map H origin = Ideal.span {(X - C (0 : K))} := by
      rw [residueFiber, C_0, sub_zero]
    exact
      ⟨(Ideal.quotientEquivAlgOfEq K eq).trans (Polynomial.quotientSpanXSubCAlgEquiv 0)⟩
  · intro t z; refine ⟨splitValue t z, ?_⟩; rw [splitValue, splitValue]
    change (_, t * star (star z)) = (_, _); rw [star_star]


end QuadraticAlgebra
