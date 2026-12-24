/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.IrreducibleRing
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Reciprocal intersections of two Laurent curves
-/
namespace MahlerReciprocalIntersections
open Polynomial
variable {R : Type*} [CommRing R]
private def p (x y : R) : R :=
  (1 + x + y) * (1 + x) * (1 + y) + x * y

private def ps (x y : R) : R :=
  (x * y + x + y) * (x + 1) * (y + 1) + x * y

private def q (x y : R) : R :=
  y ^ 2 + (x ^ 2 + 2 * x - 1) * y + x ^ 3

private def qs (x y : R) : R :=
  x ^ 3 - (x ^ 3 - 2 * x ^ 2 - x) * y + y ^ 2

private def r (x : R) : R :=
  x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 3 * x + 1

private def m (y : R) : R :=
  y ^ 4 - 4 * y ^ 3 + 8 * y ^ 2 - 4 * y + 1

private def a (x : R) : R :=
  (x - 1) * (x ^ 2 + 1)

private def h (y : R) : R :=
  (y + 1) ^ 2 * m y

private def w (y : R) : R :=
  -7 * y ^ 5 + 9 * y ^ 4 + 2 * y ^ 3 - 61 * y ^ 2 - 57 * y + 17

private lemma recip (x y : Rˣ) :
    ps (x : R) (y : R) = (x : R) ^ 2 * (y : R) ^ 2 * p (↑x⁻¹ : R) (↑y⁻¹ : R) ∧
      qs (x : R) (y : R) = (x : R) ^ 3 * (y : R) ^ 2 * q (↑x⁻¹ : R) (↑y⁻¹ : R) := by
  let xi : R := ↑x⁻¹; let yi : R := ↑y⁻¹; have xx : (x : R) * xi = 1 := x.mul_inv
  have yy : (y : R) * yi = 1 := y.mul_inv
  unfold p ps q qs; constructor
  · linear_combination
      (-x * xi * (y : R) ^ 2 * yi - x * xi * (y : R) ^ 2 - x * (y : R) ^ 2 * yi ^ 2 -
                  4 * x * (y : R) ^ 2 * yi -
                2 * x * (y : R) ^ 2 -
              (y : R) ^ 2 * yi -
            (y : R) ^ 2) *
          xx +
        (-(x : R) ^ 2 * y * yi - 2 * (x : R) ^ 2 * y - (x : R) ^ 2 - x * y * yi -
                4 * x * y -
              x -
            y) *
          yy
  · linear_combination
      (-(x : R) ^ 2 * xi ^ 2 * (y : R) ^ 2 - (x : R) ^ 2 * xi * (y : R) ^ 2 * yi -
                  2 * (x : R) ^ 2 * (y : R) ^ 2 * yi -
                x * xi * (y : R) ^ 2 -
              x * (y : R) ^ 2 * yi -
            (y : R) ^ 2) *
          xx +
        (-(x : R) ^ 3 * y * yi + (x : R) ^ 3 * y - (x : R) ^ 3 - 2 * (x : R) ^ 2 * y -
            x * y) *
          yy

private lemma pdiff (x y : R) : ps x y - p x y = (1 + x) * (1 + y) * (x * y - 1) := by
  unfold ps p; ring

private lemma qdiff (x y : R) : q x y - qs x y = y * a x := by unfold q qs a; ring

private lemma pcrit (x y : R) (ux : IsUnit x) (uy : IsUnit y) :
    p x y = 0 ∧ ps x y = 0 ↔ x * y = 1 ∧ r x = 0 := by
  have eq :
    x ^ 2 * p x y - r x =
      (x * y - 1) * (x ^ 3 + x ^ 2 * y + 4 * x ^ 2 + x * y + 3 * x + 1) :=
    by unfold p r; ring
  constructor
  · rintro ⟨hp, hs⟩
    have e : (1 + x + y) * ((1 + x) * (1 + y)) = -(x * y) := by
      unfold p at hp
      linear_combination hp
    have u : IsUnit ((1 + x) * (1 + y)) :=
      isUnit_of_mul_isUnit_right (e ▸ (ux.mul uy).neg)
    have g : x * y = 1 := by
      apply sub_eq_zero.mp; apply u.mul_left_cancel
      rw [← pdiff, hp, hs]; ring
    exact ⟨g, by rw [g, hp] at eq; linear_combination -eq⟩
  · rintro ⟨g, hr⟩; rw [g, hr] at eq
    have hp : p x y = 0 := by apply (ux.pow 2).mul_left_cancel; linear_combination eq
    exact ⟨hp, by have e := pdiff x y; rw [hp, g] at e; linear_combination e⟩

private lemma qcrit (x y : R) (uy : IsUnit y) (un : IsUnit (27 : R)) :
    q x y = 0 ∧ qs x y = 0 ↔ h y = 0 ∧ 27 * x = w y := by
  have eh :
    h y =
      (-x ^ 2 * y ^ 3 + 7 * x ^ 2 * y ^ 2 - x ^ 2 * y - 2 * x * y ^ 3 - 3 * x * y ^ 2 +
                    x +
                  y ^ 4 -
                y ^ 3 +
              4 * y ^ 2 -
            3 * y) *
          q x y +
        (x ^ 2 * y ^ 3 - 7 * x ^ 2 * y ^ 2 + x ^ 2 * y + x * y ^ 4 - 4 * x * y ^ 3 -
                          3 * x * y ^ 2 +
                        x * y -
                      x +
                    4 * y ^ 4 -
                  15 * y ^ 3 +
                2 * y ^ 2 +
              2 * y -
            1) *
          a x :=
    by unfold h m q a; ring
  have ew :
    27 * x - w y =
      (-7 * x ^ 2 * y ^ 2 + 44 * x ^ 2 * y + 27 * x ^ 2 - 14 * x * y ^ 2 - 31 * x * y -
                  17 * x +
                7 * y ^ 3 -
              2 * y ^ 2 +
            24 * y) *
          q x y +
        (7 * x ^ 2 * y ^ 2 - 44 * x ^ 2 * y - 27 * x ^ 2 + 7 * x * y ^ 3 -
                        23 * x * y ^ 2 -
                      40 * x * y -
                    10 * x +
                  28 * y ^ 3 -
                85 * y ^ 2 -
              57 * y +
            17) *
          a x :=
    by unfold w q a; ring
  have ea :
    27 ^ 3 * a x =
      h y *
          (-343 * y ^ 9 + 637 * y ^ 8 + 210 * y ^ 7 - 6467 * y ^ 6 - 2816 * y ^ 5 +
                    10963 * y ^ 4 -
                  18923 * y ^ 3 -
                71214 * y ^ 2 -
              59006 * y -
            10180) +
        (27 * x - w y) *
          (729 * x ^ 2 - 189 * x * y ^ 5 + 243 * x * y ^ 4 + 54 * x * y ^ 3 -
                                      1647 * x * y ^ 2 -
                                    1539 * x * y -
                                  270 * x +
                                49 * y ^ 10 -
                              126 * y ^ 9 +
                            53 * y ^ 8 +
                          890 * y ^ 7 -
                        296 * y ^ 6 -
                      1319 * y ^ 5 +
                    3556 * y ^ 4 +
                  6968 * y ^ 3 +
                2822 * y ^ 2 -
              399 * y +
            559) :=
    by unfold w h m a; ring
  have eq :
    27 ^ 3 * q x y =
      h y *
          (-343 * y ^ 9 + 637 * y ^ 8 + 210 * y ^ 7 - 6467 * y ^ 6 - 1493 * y ^ 5 +
                    11530 * y ^ 4 -
                  21083 * y ^ 3 -
                61224 * y ^ 2 -
              26687 * y +
            4913) +
        (27 * x - w y) *
          (729 * x ^ 2 - 189 * x * y ^ 5 + 243 * x * y ^ 4 + 54 * x * y ^ 3 -
                                      1647 * x * y ^ 2 -
                                    810 * x * y +
                                  459 * x +
                                49 * y ^ 10 -
                              126 * y ^ 9 +
                            53 * y ^ 8 +
                          890 * y ^ 7 -
                        485 * y ^ 6 -
                      1265 * y ^ 5 +
                    3853 * y ^ 4 +
                  5375 * y ^ 3 -
                364 * y ^ 2 -
              21 * y +
            289) :=
    by unfold w h m q; ring
  constructor
  · rintro ⟨hq, hs⟩
    have ax : a x = 0 := by apply uy.mul_left_cancel; rw [← qdiff, hq, hs]; ring
    exact ⟨by rw [eh, hq, ax]; ring, by rw [hq, ax] at ew; linear_combination ew⟩
  · rintro ⟨hh, hw⟩
    have ax : a x = 0 := by apply (un.pow 3).mul_left_cancel; rw [ea, hh, hw]; ring
    have hq : q x y = 0 := by apply (un.pow 3).mul_left_cancel; rw [eq, hh, hw]; ring
    exact ⟨hq, by have e := qdiff x y; rw [hq, ax] at e; linear_combination -e⟩

private lemma bezout (x : R) :
    39 =
      (64 * x ^ 2 + 156 * x + 147) * r x +
        (-16 * x ^ 3 - 51 * x ^ 2 - 79 * x - 36) * (4 * x ^ 3 + 9 * x ^ 2 + 10 * x + 3) :=
  by unfold r; ring

private lemma sep {F : Type*} [Field F] (x : F) (hx : r x = 0)
    (hd : 4 * x ^ 3 + 9 * x ^ 2 + 10 * x + 3 = 0) : (3 : F) = 0 ∨ (13 : F) = 0 := by
  have e := bezout x; rw [hx, hd] at e
  have f : (3 : F) ^ 1 * (13 : F) ^ 1 = 0 := by linear_combination e
  simpa only [pow_one, mul_eq_zero] using f

private noncomputable def rpoly (R : Type*) [CommRing R] : R[X] :=
  r X

private lemma rmonic (T : Type*) [CommRing T] [Nontrivial T] : (rpoly T).Monic := by
  unfold rpoly r; monicity!

private lemma rIrred : Irreducible (rpoly ℚ) := by
  have mapR {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) :
    (rpoly S).map f = rpoly T := by simp [rpoly, r]
  let _ : (nilradical ℤ).IsPrime := by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot
  rw [← mapR (algebraMap ℤ ℚ), ← (rmonic ℤ).irreducible_iff_irreducible_map_fraction_map]
  apply
    Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
      (Int.castRingHom (ZMod 2)) _ (rmonic ℤ)
  rw [mapR]; let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e : rpoly (ZMod 2) = cyclotomic 5 (ZMod 2) := by
    have a : (3 : (ZMod 2)[X]) = 1 := by
      simpa only [map_ofNat, map_one] using
        congrArg (Polynomial.C (R := ZMod 2)) (by decide : (3 : ZMod 2) = 1)
    have b : (5 : (ZMod 2)[X]) = 1 := by
      simpa only [map_ofNat, map_one] using
        congrArg (Polynomial.C (R := ZMod 2)) (by decide : (5 : ZMod 2) = 1)
    rw [cyclotomic_prime]
    simp only [rpoly, r, Finset.sum_range_succ, Finset.sum_range_zero, a, b]; ring
  rw [e]
  apply
    ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := 5) (by decide) dvd_rfl
  rw [natDegree_cyclotomic]; change 4 = orderOf _; symm
  apply (orderOf_eq_iff (by decide)).2; constructor
  · apply Units.ext; decide +kernel
  · intro m hm h; interval_cases m <;> decide +kernel

private noncomputable def liftQ (f g u : ℚ[X]) (h : g ∣ f.comp u) :
    AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId ..) (AdjoinRoot.mk g u)
    (by
      change aeval (AdjoinRoot.mk g u) f = 0
      rw [← AdjoinRoot.aeval_eq, ← aeval_comp, AdjoinRoot.aeval_eq,
        AdjoinRoot.mk_eq_zero]
      exact h)

private lemma mapQ (f g u v : ℚ[X]) (h : g ∣ f.comp u) :
    liftQ f g u h (AdjoinRoot.mk f v) = AdjoinRoot.mk g (v.comp u) := by
  unfold liftQ
  rw [AdjoinRoot.liftAlgHom_mk]; change aeval (AdjoinRoot.mk g u) v = _
  rw [← AdjoinRoot.aeval_eq, ← aeval_comp, AdjoinRoot.aeval_eq]

private noncomputable def isoQ (f g u v : ℚ[X]) (a : g ∣ f.comp u) (b : f ∣ g.comp v)
    (c : g ∣ v.comp u - X) (d : f ∣ u.comp v - X) : AdjoinRoot f ≃+* AdjoinRoot g :=
  (AlgEquiv.ofAlgHom (liftQ f g u a) (liftQ g f v b)
      (AdjoinRoot.algHom_ext
        (by
          change liftQ f g u a (liftQ g f v b (AdjoinRoot.mk g X)) = AdjoinRoot.mk g X
          rw [mapQ, X_comp, mapQ, AdjoinRoot.mk_eq_mk]; exact c))
      (AdjoinRoot.algHom_ext
        (by
          change liftQ g f v b (liftQ f g u a (AdjoinRoot.mk f X)) = AdjoinRoot.mk f X
          rw [mapQ, X_comp, mapQ, AdjoinRoot.mk_eq_mk]; exact d))).toRingEquiv

private noncomputable def crt (f g : ℚ[X]) (h : IsCoprime f g) :
    AdjoinRoot (f * g) ≃+* (AdjoinRoot f × AdjoinRoot g) :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton f g).symm).trans
    (Ideal.quotientMulEquivQuotientProd _ _
      ((Ideal.isCoprime_span_singleton_iff f g).2 h))

private noncomputable def nilIso :
    AdjoinRoot ((((1) * X ^ 2) + ((2) * X ^ 1) + 1) : ℚ[X]) ≃+*
      AdjoinRoot ((((1) * X ^ 2)) : ℚ[X]) := by
  apply isoQ _ _ (((1) * X ^ 1) + -1) (((1) * X ^ 1) + 1)
  · refine ⟨(1), ?_⟩; apply Polynomial.funext; intro x; simp; ring
  · refine ⟨(1), ?_⟩; apply Polynomial.funext; intro x; simp; ring
  · refine ⟨(0), ?_⟩; apply Polynomial.funext; intro x; simp
  · refine ⟨(0), ?_⟩; apply Polynomial.funext; intro x; simp

private noncomputable def cyclIso :
    AdjoinRoot
        ((((1) * X ^ 4) + ((-4) * X ^ 3) + ((8) * X ^ 2) + ((-4) * X ^ 1) + 1) : ℚ[X]) ≃+*
      AdjoinRoot ((((1) * X ^ 4) + 1) : ℚ[X]) := by
  apply
    isoQ _ _ (((1) * X ^ 3) + ((-1) * X ^ 2) + 1)
      (((C (-1 / 3 : ℚ)) * X ^ 3) + ((C (5 / 3 : ℚ)) * X ^ 2) +
          ((C (-10 / 3 : ℚ)) * X ^ 1) +
        C (5 / 3 : ℚ))
  · refine
      ⟨(((1) * X ^ 8) + ((-4) * X ^ 7) + ((6) * X ^ 6) + ((-4) * X ^ 5) + ((4) * X ^ 3) +
            ((-4) * X ^ 2) +
          2),
        ?_⟩
    apply Polynomial.funext; intro x; simp; ring
  · refine
      ⟨(((C (1 / 81 : ℚ)) * X ^ 8) + ((C (-16 / 81 : ℚ)) * X ^ 7) +
                      ((C (118 / 81 : ℚ)) * X ^ 6) +
                    ((C (-172 / 27 : ℚ)) * X ^ 5) +
                  ((C (484 / 27 : ℚ)) * X ^ 4) +
                ((C (-892 / 27 : ℚ)) * X ^ 3) +
              ((C (3148 / 81 : ℚ)) * X ^ 2) +
            ((C (-2176 / 81 : ℚ)) * X ^ 1) +
          C (706 / 81 : ℚ)),
        ?_⟩
    apply Polynomial.funext; intro x; simp; ring
  · refine
      ⟨(((C (-1 / 3 : ℚ)) * X ^ 5) + ((1) * X ^ 4) + ((-1) * X ^ 3) + ((1) * X ^ 2) +
            ((-1) * X ^ 1) +
          C (-1 / 3 : ℚ)),
        ?_⟩
    apply Polynomial.funext; intro x; simp; ring
  · refine
      ⟨(((C (-1 / 27 : ℚ)) * X ^ 5) + ((C (11 / 27 : ℚ)) * X ^ 4) +
                ((C (-53 / 27 : ℚ)) * X ^ 3) +
              ((C (133 / 27 : ℚ)) * X ^ 2) +
            ((C (-169 / 27 : ℚ)) * X ^ 1) +
          C (77 / 27 : ℚ)),
        ?_⟩
    apply Polynomial.funext; intro x; simp; ring

private lemma rationalSplit :
    Nonempty
      (AdjoinRoot (h (X : ℚ[X])) ≃+*
        (AdjoinRoot (X ^ 2 : ℚ[X]) × AdjoinRoot (X ^ 4 + 1 : ℚ[X]))) := by
  have cp : IsCoprime ((X + 1) ^ 2 : ℚ[X]) (m (X : ℚ[X])) :=
    ⟨(((C (-1 / 9 : ℚ)) * X ^ 3) + ((C (1 / 2 : ℚ)) * X ^ 2) +
          ((C (-10 / 9 : ℚ)) * X ^ 1) +
        C (5 / 6 : ℚ)),
      (((C (1 / 9 : ℚ)) * X ^ 1) + C (1 / 6 : ℚ)), by
      apply Polynomial.funext; intro x
      simp [m]; ring⟩
  have left : ((X + 1) ^ 2 : ℚ[X]) = (((1) * X ^ 2) + ((2) * X ^ 1) + 1) := by ring
  have right :
    m (X : ℚ[X]) =
      (((1) * X ^ 4) + ((-4) * X ^ 3) + ((8) * X ^ 2) + ((-4) * X ^ 1) + 1) :=
    by unfold m; ring
  have z : (X ^ 2 : ℚ[X]) = (((1) * X ^ 2)) := by ring
  have n : (X ^ 4 + 1 : ℚ[X]) = (((1) * X ^ 4) + 1) := by ring
  let e₁ : AdjoinRoot (((X : ℚ[X]) + 1) ^ 2) ≃+* AdjoinRoot ((X : ℚ[X]) ^ 2) :=
    (congrArg₂ (fun f g : ℚ[X] => AdjoinRoot f ≃+* AdjoinRoot g) left z).mpr nilIso
  let e₂ : AdjoinRoot (m (X : ℚ[X])) ≃+* AdjoinRoot ((X : ℚ[X]) ^ 4 + 1) :=
    (congrArg₂ (fun f g : ℚ[X] => AdjoinRoot f ≃+* AdjoinRoot g) right n).mpr cyclIso
  exact ⟨(crt _ _ cp).trans (RingEquiv.prodCongr e₁ e₂)⟩

private def invr (x : R) : R :=
  -(x ^ 3 + 3 * x ^ 2 + 5 * x + 3)

private lemma pGraph (x y : R) :
    IsUnit x ∧ IsUnit y ∧ p x y = 0 ∧ ps x y = 0 ↔ r x = 0 ∧ y = invr x := by
  have id : r x = 1 - x * invr x := by unfold r invr; ring
  constructor
  · rintro ⟨ux, uy, h⟩; obtain ⟨xy, hr⟩ := (pcrit x y ux uy).1 h
    exact ⟨hr, ux.mul_left_cancel (by linear_combination xy + hr - id)⟩
  · rintro ⟨hr, rfl⟩; have e : x * invr x = 1 := by linear_combination id - hr
    have ⟨ux, uy⟩ := IsUnit.mul_iff.mp (e ▸ isUnit_one)
    exact ⟨ux, uy, (pcrit x _ ux uy).2 ⟨e, hr⟩⟩

private lemma qGraph (x y : R) (un : IsUnit (27 : R)) :
    IsUnit x ∧ IsUnit y ∧ q x y = 0 ∧ qs x y = 0 ↔ h y = 0 ∧ 27 * x = w y := by
  constructor
  · rintro ⟨_, uy, h⟩; exact (qcrit _ _ uy un).1 h
  · intro e
    have yi : y * (-(y ^ 5 - 2 * y ^ 4 + y ^ 3 + 8 * y ^ 2 + y - 2)) = 1 := by
      have hh := e.1; unfold h m at hh; linear_combination -hh
    have uy := isUnit_of_mul_isUnit_left (yi ▸ isUnit_one)
    have eq := (qcrit x y uy un).2 e
    have ax : a x = 0 := by apply uy.mul_left_cancel; rw [← qdiff, eq.1, eq.2]; ring
    have xi : x * (x ^ 2 - x + 1) = 1 := by unfold a at ax; linear_combination ax
    exact ⟨isUnit_of_mul_isUnit_left (xi ▸ isUnit_one), uy, eq⟩

private lemma three {F : Type*} [Field F] [CharP F 3] (x : F) :
    r x = (x ^ 2 + 1) ^ 2 ∧ (x ^ 2 + 1 = 0 → 2 * x ≠ 0) := by
  have h : (3 : F) = 0 := CharP.cast_eq_zero F 3; constructor
  · unfold r; linear_combination (x ^ 3 + x ^ 2 + x) * h
  · intro e he
    have n : (2 : F) ≠ 0 := fun hh =>
      (by decide : ¬3 ∣ 2) ((CharP.cast_eq_zero_iff F 3 2).1 hh)
    rcases mul_eq_zero.mp he with g | g
    · exact n g
    · rw [g] at e; norm_num at e

private lemma tridec {F : Type*} [Field F] [CharP F 13] (x : F) :
    r x = (x - 1) ^ 2 * (x ^ 2 + 5 * x + 1) ∧
      ((x ^ 2 + 5 * x + 1 = 0) → x ≠ 1 ∧ 2 * x + 5 ≠ 0) := by
  have h : (13 : F) = 0 := CharP.cast_eq_zero F 13; constructor
  · unfold r; linear_combination x ^ 2 * h
  · intro e; constructor
    · rintro rfl; have z : (7 : F) = 0 := by linear_combination e
      exact (by decide : ¬13 ∣ 7) ((CharP.cast_eq_zero_iff F 13 7).1 z)
    · intro hd; have z : (21 : F) = 0 := by linear_combination (2 * x + 5) * hd - 4 * e
      exact (by decide : ¬13 ∣ 21) ((CharP.cast_eq_zero_iff F 13 21).1 z)

private lemma two {S : Type*} [CommRing S] [CharP S 2] (x y : S) :
    IsUnit x ∧ IsUnit y ∧ q x y = 0 ∧ qs x y = 0 ↔ (y + 1) ^ 6 = 0 ∧ x = w y := by
  have ht : (2 : S) = 0 := CharP.cast_eq_zero S 2
  have u : (27 : S) = 1 := by linear_combination 13 * ht
  have id : h y = (y + 1) ^ 6 := by
    unfold h m
    linear_combination (-4 * y ^ 5 - 7 * y ^ 4 - 6 * y ^ 3 - 7 * y ^ 2 - 4 * y) * ht
  rw [qGraph _ _ (u ▸ isUnit_one), id, u, one_mul]

private lemma pUnit (x y : ℂ) (hx : ‖x‖ = 1) (ux : IsUnit x) (uy : IsUnit y) :
    ¬(p x y = 0 ∧ ps x y = 0) := by
  intro e; obtain ⟨xy, hr⟩ := (pcrit x y ux uy).1 e
  have ey : y = (starRingEnd ℂ) x := by
    rw [← Complex.inv_eq_conj hx]
    apply mul_left_cancel₀ ux.ne_zero; rw [xy, mul_inv_cancel₀ ux.ne_zero]
  have id : x ^ 2 * ((x + y) ^ 2 + 3 * (x + y) + 3) = 0 := by
    unfold r at hr
    linear_combination hr + (2 * x ^ 2 + x * y + 3 * x + 1) * xy
  have b : ((x + y) ^ 2 + 3 * (x + y) + 3) = 0 :=
    (mul_eq_zero.mp id).resolve_left (pow_ne_zero _ ux.ne_zero)
  rw [ey,
    show x + (starRingEnd ℂ) x = ((2 * x.re : ℝ) : ℂ) by
      simpa [two_mul] using Complex.add_conj x] at b
  have z : (2 * x.re) ^ 2 + 3 * (2 * x.re) + 3 = 0 := by exact_mod_cast b
  nlinarith [sq_nonneg (4 * x.re + 3)]

private lemma qUnit (x y : ℂ) (y0 : y ≠ 0) (eq : q x y = 0 ∧ qs x y = 0) :
    (x = 1 ∧ y = -1) ∨ (x ^ 2 = -1 ∧ (‖y‖ = Real.sqrt 2 + 1 ∨ ‖y‖ = Real.sqrt 2 - 1)) := by
  have a0 := qdiff x y; rw [eq.1, eq.2, sub_self, eq_comm] at a0
  have v := (mul_eq_zero.mp a0).resolve_left y0; rcases mul_eq_zero.mp v with e | e
  · have x1 := sub_eq_zero.mp e; subst x; left; refine ⟨rfl, ?_⟩
    have h : (y + 1) ^ 2 = 0 := by have z := eq.1; unfold q at z; linear_combination z
    have hh : y + 1 = 0 := by simpa using h
    linear_combination hh
  · right; have xx : x ^ 2 = -1 := by linear_combination e
    refine ⟨xx, ?_⟩; let t : ℝ := Real.sqrt 2
    have t2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have tp : 0 < t := Real.sqrt_pos.2 (by norm_num)
    have tg : 1 < t := by nlinarith
    have tc : (t : ℂ) ^ 2 = 2 := by exact_mod_cast t2
    have prod :
      (y - (1 - x) * (1 + (t : ℂ) / 2)) * (y - (1 - x) * (1 - (t : ℂ) / 2)) = 0 := by
      have h := eq.1; unfold q at h
      linear_combination h + (-(t : ℂ) ^ 2 / 4 - x - y + 1) * e + (x / 2) * tc
    have xn : ‖1 - x‖ = t := by
      have g : (x - Complex.I) * (x + Complex.I) = 0 := by
        linear_combination xx - Complex.I_sq
      rcases mul_eq_zero.mp g with h | h
      · rw [sub_eq_zero.mp h, Complex.norm_eq_sqrt_sq_add_sq]; norm_num [t]
      · have u : x = -Complex.I := by linear_combination h
        rw [u, Complex.norm_eq_sqrt_sq_add_sq]; norm_num [t]
    rcases mul_eq_zero.mp prod with h | h
    · left; rw [sub_eq_zero.mp h, norm_mul, xn]
      have eq : 1 + (t : ℂ) / 2 = ((1 + t / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      change t * (1 + t / 2) = t + 1; nlinarith
    · right; rw [sub_eq_zero.mp h, norm_mul, xn]
      have eq : 1 - (t : ℂ) / 2 = ((1 - t / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      change t * (1 - t / 2) = t - 1; nlinarith

private lemma phi8 : cyclotomic 8 ℚ = (X ^ 4 + 1 : ℚ[X]) := by
  change cyclotomic (2 ^ (2 + 1)) ℚ = _
  rw [cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 2)]
  simp [Finset.sum_range_succ, add_comm]

private lemma unitQ (x y : ℂ) :
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ q x y = 0 ∧ qs x y = 0 ↔ x = 1 ∧ y = -1 := by
  constructor
  · rintro ⟨_, hy, h⟩
    have y0 : y ≠ 0 := fun e => by rw [e, norm_zero] at hy; norm_num at hy
    rcases qUnit x y y0 h with e | ⟨_, e | e⟩
    · exact e
    · rw [hy] at e; exfalso; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [hy] at e; exfalso; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rintro ⟨rfl, rfl⟩; norm_num [q, qs]

/-- **Reciprocal intersection algebras of two Mahler polynomials.** Take
$$P=(1+x+y)(1+x)(1+y)+xy,\qquad Q=y^2+(x^2+2x-1)y+x^3.$$
For each $F$ form $F^*=x^{\deg_x F}y^{\deg_y F}F(1/x,1/y)$ and work in the Laurent torus.
Over $\mathbf Q$ the algebra cut out by $P=P^*=0$ is the quartic field $\mathbf
Q[X]/(X^4+3X^3+5X^2+3X+1)$, with $y=x^{-1}$. It has no points on $|x|=|y|=1$. The algebra
for $Q=Q^*=0$ is $\mathbf Q[\varepsilon]/(\varepsilon^2)\times\mathbf Q(\zeta_8)$, so the
only point on that unit torus is $(1,-1)$, of intersection multiplicity two. At the four
other geometric points, $x^2=-1$ and $|y|=\sqrt2+1$ or $\sqrt2-1$.

For $P$ the only primes giving a nonreduced reciprocal intersection in the algebraic torus
are three and thirteen: there are two double points in characteristic three, and one double
and two simple points in characteristic thirteen. For $Q$ in characteristic two all six
geometric multiplicities coalesce at $(1,1)$. This concerns the reciprocal intersections,
not equality of the two Mahler measures.

Source: Fernando Rodriguez Villegas, [Course and Project Description: Periods and special values
of L-functions](https://swc-math.github.io/aws/2002/02FRVCD.pdf#page=1), Arizona Winter School
2002, Problem 2, p. 1. The two Laurent polynomials come directly from the proposed measure
identity. The reciprocal intersection algebras, degenerations and unit-circle loci are derived
here.
-/
public theorem reciprocal_intersection_algebras_of_two_mahler_polynomials (R : Type*)
    [CommRing R] :
    let P (x y : R) : R := (1 + x + y) * (1 + x) * (1 + y) + x * y
    let Q (x y : R) : R := y ^ 2 + (x ^ 2 + 2 * x - 1) * y + x ^ 3
    let pstar (x y : R) : R := (x * y + x + y) * (x + 1) * (y + 1) + x * y
    let qstar (x y : R) : R := x ^ 3 - (x ^ 3 - 2 * x ^ 2 - x) * y + y ^ 2
    let r (x : R) : R := x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 3 * x + 1
    let w (y : R) : R := -7 * y ^ 5 + 9 * y ^ 4 + 2 * y ^ 3 - 61 * y ^ 2 - 57 * y + 17
    (∀ x y : Rˣ,
        pstar (x : R) (y : R) = (x : R) ^ 2 * (y : R) ^ 2 * P (↑x⁻¹ : R) (↑y⁻¹ : R) ∧
          qstar (x : R) (y : R) = (x : R) ^ 3 * (y : R) ^ 2 * Q (↑x⁻¹ : R) (↑y⁻¹ : R)) ∧
      (∀ x y : R,
          (IsUnit x ∧ IsUnit y ∧ P x y = 0 ∧ pstar x y = 0) ↔
            r x = 0 ∧ y = -(x ^ 3 + 3 * x ^ 2 + 5 * x + 3)) ∧
        (IsUnit (27 : R) →
            ∀ x y : R,
              (IsUnit x ∧ IsUnit y ∧ Q x y = 0 ∧ qstar x y = 0) ↔
                (y + 1) ^ 2 * (y ^ 4 - 4 * y ^ 3 + 8 * y ^ 2 - 4 * y + 1) = 0 ∧
                  27 * x = w y) ∧
          Irreducible ((X : ℚ[X]) ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) ∧
            Nonempty
                (AdjoinRoot
                    (((X : ℚ[X]) + 1) ^ 2 *
                      (X ^ 4 - 4 * X ^ 3 + 8 * X ^ 2 - 4 * X + 1)) ≃+*
                  (AdjoinRoot (X ^ 2 : ℚ[X]) × AdjoinRoot (cyclotomic 8 ℚ))) ∧
              (∀ (F : Type) [Field F] (x : F),
                  x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 3 * x + 1 = 0 →
                    4 * x ^ 3 + 9 * x ^ 2 + 10 * x + 3 = 0 → (3 : F) = 0 ∨ (13 : F) = 0) ∧
                (∀ (F : Type) [Field F] [CharP F 3] (x : F),
                    x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 3 * x + 1 = (x ^ 2 + 1) ^ 2 ∧
                      (x ^ 2 + 1 = 0 → 2 * x ≠ 0)) ∧
                  (∀ (F : Type) [Field F] [CharP F 13] (x : F),
                      x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 3 * x + 1 =
                          (x - 1) ^ 2 * (x ^ 2 + 5 * x + 1) ∧
                        (x ^ 2 + 5 * x + 1 = 0 → x ≠ 1 ∧ 2 * x + 5 ≠ 0)) ∧
                    (∀ [CharP R 2] (x y : R),
                        (IsUnit x ∧ IsUnit y ∧ Q x y = 0 ∧ qstar x y = 0) ↔
                          (y + 1) ^ 6 = 0 ∧ x = w y) ∧
                      let p (x y : ℂ) : ℂ := (1 + x + y) * (1 + x) * (1 + y) + x * y
                      let ps (x y : ℂ) : ℂ := (x * y + x + y) * (x + 1) * (y + 1) + x * y
                      let q (x y : ℂ) : ℂ := y ^ 2 + (x ^ 2 + 2 * x - 1) * y + x ^ 3
                      let qs (x y : ℂ) : ℂ := x ^ 3 - (x ^ 3 - 2 * x ^ 2 - x) * y + y ^ 2
                      (∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ¬(p x y = 0 ∧ ps x y = 0)) ∧
                        (∀ x y : ℂ,
                            (‖x‖ = 1 ∧ ‖y‖ = 1 ∧ q x y = 0 ∧ qs x y = 0) ↔
                              x = 1 ∧ y = -1) ∧
                          ∀ x y : ℂ,
                            y ≠ 0 →
                              q x y = 0 ∧ qs x y = 0 →
                                (x = 1 ∧ y = -1) ∨
                                  (x ^ 2 = -1 ∧
                                    (‖y‖ = Real.sqrt 2 + 1 ∨ ‖y‖ = Real.sqrt 2 - 1)) := by
  intro P Q ps qs r w
  refine
    ⟨recip, pGraph, fun un x y => qGraph x y un, rIrred, ?_, fun _ _ => sep, fun _ _ _ =>
      three, fun _ _ _ => tridec, @two R _, ?_⟩
  · rw [phi8]; exact rationalSplit
  · intro p ps q qs; refine ⟨?_, unitQ, qUnit⟩; intro x y hx hy
    apply pUnit x y hx <;> apply isUnit_iff_ne_zero.mpr <;> rintro rfl <;> simp_all


end MahlerReciprocalIntersections
