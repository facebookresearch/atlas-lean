/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic

/-! # The completed factor at 503 in Dedekind's cubic -/

namespace MetaMathlibExt
open Polynomial Ideal AdjoinRoot NumberField
public instance dedekindCubicPrime503 : Fact (Nat.Prime 503) :=
  ⟨by norm_num⟩

private abbrev Zp :=
  ℤ_[503]

private abbrev f {R : Type*} [CommRing R] (x : R) :=
  x ^ 3 - x ^ 2 - 2 * x - 8

private abbrev der {R : Type*} [CommRing R] (x : R) :=
  3 * x ^ 2 - 2 * x - 2

private noncomputable abbrev q {R : Type*} [CommRing R] (r : R) :=
  (X : R[X]) ^ 2 + C (r - 1) * X + C (r ^ 2 - r - 2)

private noncomputable abbrev g (R : Type*) [CommRing R] :=
  (X : R[X]) ^ 2 + 503

private lemma discId {R : Type*} [CommRing R] {r : R} (F : f r = 0) :
    der r ^ 2 * (-3 * r ^ 2 + 2 * r + 9) = -2012 := by
  dsimp [der, f] at *;
  linear_combination (-27 * r ^ 3 + 27 * r ^ 2 + 54 * r - 256) * F

private lemma redzero (x : Zp) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton];
  exact (PadicInt.norm_lt_one_iff_dvd x).symm

private lemma liftRoot : ∃ r : Zp, f r = 0 ∧ PadicInt.toZMod r = 299 ∧ IsUnit (der r) := by
  have hz : ‖f (299 : Zp)‖ < 1 :=
    (redzero _).mp (by simp only [f, map_sub, map_pow, map_ofNat, map_mul]; decide +kernel)
  have norm : ‖der (299 : Zp)‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp
        (fun h ↦
          (by decide : der (299 : ZMod 503) ≠ 0)
            (by
              simpa only [der, map_sub, map_pow, map_ofNat, map_mul] using
                (redzero _).mpr h)))
  let F : ℤ[X] := f X
  have E (x : Zp) : aeval x F = f x := by simp [F, f, map_ofNat]
  have D (x : Zp) : aeval x F.derivative = der x := by
    simp [F, f, der, Polynomial.derivative_sub, Polynomial.derivative_pow, map_ofNat]
  obtain ⟨r, H, L, U, _⟩ :=
    hensels_lemma (F := F) (a := (299 : Zp)) (by rw [E, D, norm, one_pow]; exact hz)
  rw [E] at H; rw [D, norm] at L; rw [D, D, norm] at U; have W := (redzero _).mpr L;
  rw [map_sub, map_ofNat, sub_eq_zero] at W; exact ⟨r, H, W, PadicInt.isUnit_iff.mpr U⟩

private lemma shiftDisc {R : Type*} [CommRing R] {r t : R} (F : f r = 0) (T : 2 * t = 1) :
    der r ^ 2 * (((1 - r) * t) ^ 2 - (r ^ 2 - r - 2)) = -503 := by
  have H := discId F
  calc
    _ = t ^ 2 * (der r ^ 2 * (-3 * r ^ 2 + 2 * r + 9)) := by
      linear_combination
        -(der r) ^ 2 * (r ^ 2 - r - 2) *
          (by linear_combination -(2 * t + 1) * T : 1 - 4 * t ^ 2 = 0)
    _ = _ := by rw [H]; linear_combination -503 * (2 * t + 1) * T

private lemma affineQuad {R : Type*} [CommRing R] (r t h : R) (F : f r = 0) (T : 2 * t = 1)
    (U : der r * h = 1) :
    ∃ e : AdjoinRoot (q r) ≃ₐ[R] AdjoinRoot (g R),
      e (root (q r)) = algebraMap R _ ((1 - r) * t) + algebraMap R _ h * root (g R) := by
  let Q := AdjoinRoot (q r); let G := AdjoinRoot (g R); let a := algebraMap R Q;
  let b := algebraMap R G; let s := (1 - r) * t; let z := root (g R); let x := root (q r)
  have S : 2 * s = 1 - r := by dsimp [s]; linear_combination (1 - r) * T
  have W : der r ^ 2 * (s ^ 2 - (r ^ 2 - r - 2)) = -503 := shiftDisc F T
  have Z : z ^ 2 + 503 = 0 := by have E := AdjoinRoot.eval₂_root (g R); simpa [g, z] using E
  have X' : x ^ 2 + a (r - 1) * x + a (r ^ 2 - r - 2) = 0 := by
    have E := AdjoinRoot.eval₂_root (q r); dsimp only [a, Q, x];
    rw [AdjoinRoot.algebraMap_eq];
    simpa only [q, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using E
  have D' : h ^ 2 * (-503) = s ^ 2 - (r ^ 2 - r - 2) := by
    rw [← W];
    linear_combination (s ^ 2 - (r ^ 2 - r - 2)) * (der r * h + 1) * U
  have coeff (i : R →+* G) : 2 * i s = 1 - i r := by
    simpa only [map_mul, map_ofNat, map_sub, map_one] using congrArg i S
  let l :=
    AdjoinRoot.liftAlgHom (q r) (Algebra.ofId R G) (b s + b h * z)
      (by
        change eval₂ b (b s + b h * z) (q r) = 0;
        simp only [q, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C];
        rw [map_sub b r 1, map_one]; have K := congrArg b D';
        simp only [map_mul, map_pow, map_neg, map_ofNat, map_sub] at K;
        rw [map_sub b (r ^ 2 - r) 2, map_sub b (r ^ 2) r, map_pow, map_ofNat];
        linear_combination (b h) ^ 2 * Z + K + (b s + b h * z) * coeff b)
  let j :=
    AdjoinRoot.liftAlgHom (g R) (Algebra.ofId R Q) (a (der r) * (x - a s))
      (by
        change eval₂ a _ (g R) = 0;
        simp only [g, eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat]; have K := congrArg a W;
        have E := congrArg a S;
        simp only [map_pow, map_mul, map_sub, map_neg, map_ofNat, map_one] at K E;
        simp only [map_sub, map_pow, map_one, map_ofNat] at X';
        simp only [der, map_sub, map_mul, map_pow, map_ofNat];
        linear_combination
          (3 * (a r) ^ 2 - 2 * a r - 2) ^ 2 * X' + K -
            (3 * (a r) ^ 2 - 2 * a r - 2) ^ 2 * x * E)
  have L : l x = b s + b h * z := AdjoinRoot.liftAlgHom_root ..
  have J : j z = a (der r) * (x - a s) := AdjoinRoot.liftAlgHom_root ..
  refine ⟨AlgEquiv.ofAlgHom l j ?_ ?_, L⟩
  · apply AdjoinRoot.algHom_ext; change l (j z) = z;
    rw [J, map_mul l, map_sub l, L, l.commutes, l.commutes]; have H := congrArg b U;
    rw [map_mul, map_one] at H; linear_combination z * H
  · apply AdjoinRoot.algHom_ext; change j (l x) = x;
    rw [L, map_add j, map_mul j, J, j.commutes, j.commutes]; have H := congrArg a U;
    rw [map_mul, map_one] at H; linear_combination (x - a s) * H

private lemma cubicSplit {R : Type*} [CommRing R] (r t h : R) (F : f r = 0) (T : 2 * t = 1)
    (U : der r * h = 1) :
    ∃ e : AdjoinRoot (f (X : R[X])) ≃+* R × AdjoinRoot (g R),
      e (root _) = (r, algebraMap R _ ((1 - r) * t) + algebraMap R _ h * root (g R)) ∧
        ∀ c : R, e (AdjoinRoot.of _ c) = (c, algebraMap R _ c) := by
  let l := X - C r; let Q := q r; let I := Ideal.span ({ l } : Set R[X]);
  let J := Ideal.span ({ Q } : Set R[X])
  have c : IsCoprime I J :=
    (Ideal.isCoprime_span_singleton_iff l Q).mpr
      ⟨-C h * (X + C (2 * r - 1)), C h, by
        dsimp [l, Q, q];
        simp only [map_sub, map_mul, map_pow, map_ofNat, map_one];
        have G := congrArg (C (R := R)) U;
        simp only [der, map_mul, map_sub, map_pow, map_ofNat, map_one] at G;
        linear_combination G⟩
  have E : f (X : R[X]) = l * Q := by
    dsimp [l, Q, q, f];
    simp only [map_sub, map_pow, map_ofNat, map_one];
    have G := congrArg (C (R := R)) F;
    simp only [f, map_sub, map_pow, map_ofNat, map_mul, map_zero] at G; linear_combination G
  have H : Ideal.span ({f (X : R[X])} : Set R[X]) = I * J := by
    rw [E];
    exact (Ideal.span_singleton_mul_span_singleton ..).symm
  obtain ⟨v, V⟩ := affineQuad r t h F T U
  let e :=
    ((Ideal.quotEquivOfEq H).trans (Ideal.quotientMulEquivQuotientProd I J c)).trans
      (RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv r).toRingEquiv v.toRingEquiv)
  have eval (p : R[X]) : e (AdjoinRoot.mk _ p) = (p.eval r, v (AdjoinRoot.mk Q p)) := by
    apply Prod.ext <;> rfl
  exact
    ⟨e, (eval X).trans (by rw [Polynomial.eval_X, AdjoinRoot.mk_X, V]), fun c ↦
      (eval (C c)).trans
        (by rw [eval_C, AdjoinRoot.mk_C]; exact congrArg (Prod.mk c) (v.commutes c))⟩

private lemma quotPresentation {K : Type*} [Field K] [NumberField K] (γ : 𝓞 K)
    (M : minpoly ℤ γ = f X) (B : (Algebra.adjoin ℤ { γ }).toSubmodule.toAddSubgroup.index = 2)
    (k : ℕ) :
    ∃ e : (𝓞 K ⧸ span {((503 : 𝓞 K) ^ k)}) ≃+* AdjoinRoot (f (X : (ZMod (503 ^ k))[X])),
      e ((Ideal.Quotient.mk _) γ) = root _ := by
  let N := 503 ^ k
  let I : Ideal ℤ := span {(N : ℤ)}
  let J := (conductor ℤ γ).comap (algebraMap ℤ (𝓞 K))
  have two : (2 : ℤ) ∈ J := by
    change (algebraMap ℤ (𝓞 K)) 2 ∈ conductor ℤ γ
    apply mem_conductor_iff.mpr; intro b;
    have C := (Algebra.adjoin ℤ { γ }).toSubmodule.toAddSubgroup.nsmul_index_mem b;
    rw [B] at C; simpa [two_smul, two_mul, map_ofNat] using C
  have co : J ⊔ I = ⊤ := by
    have h : IsCoprime (2 : ℤ) 503 := ⟨-251, 1, by decide⟩
    apply top_unique;
    rw [←
      (Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_span_singleton_iff 2 ((503 : ℤ) ^ k)).mpr h.pow_right))];
    apply sup_le_sup (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr two));
    exact le_of_eq (by simp [I, N])
  let v := KummerDedekind.quotMapEquivQuotQuotMap co γ.isIntegral
  let c := Int.quotientSpanNatEquivZMod N
  have hI : span {((503 : 𝓞 K) ^ k)} = I.map (algebraMap ℤ (𝓞 K)) := by
    simp [I, N, Ideal.map_span]
  have hJ :
    span {f (X : (ZMod N)[X])} =
      Ideal.map (Polynomial.mapEquiv c).toRingHom
        (span {(minpoly ℤ γ).map (Ideal.Quotient.mk I)}) :=
    by simp [M, f, Ideal.map_span]
  let e :=
    ((Ideal.quotEquivOfEq hI).trans v).trans
      (Ideal.quotientEquiv _ _ (Polynomial.mapEquiv c) hJ)
  refine ⟨e, ?_⟩
  have H := KummerDedekind.quotMapEquivQuotQuotMap_symm_apply co γ.isIntegral (Q := X)
  have V : v ((Ideal.Quotient.mk _) γ) = Ideal.Quotient.mk _ X := by
    apply v.symm.injective;
    simpa [v] using H.symm
  change
    (Ideal.quotientEquiv _ _ (Polynomial.mapEquiv c) hJ) (v ((Ideal.quotEquivOfEq hI) _)) = _
  rw [Ideal.quotEquivOfEq_mk, V]; erw [Ideal.quotientEquiv_mk];
  rw [Polynomial.mapEquiv_apply, Polynomial.map_X]; rfl

/-- **The two factors at 503 in Dedekind's cubic.**

For the cubic polynomial $X^3-X^2-2X-8$, the simple root $299$ lifts to a root $r$ over the
503-adic integers. The other factor gives the ramified quadratic algebra obtained by adjoining a
square root of $-503$. The two-factor presentation sends the cubic generator to explicit elements
in both factors. Reducing those same elements gives the decomposition of the full integer ring
modulo every power of 503; the integral power order is taken to have its known index two.

Source: Keith Conrad, [Factoring after Dedekind](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekindf.pdf#page=5),
Example 7, pages 5–6. The completed factor and the compatible presentations are derived here. -/
public theorem dedekind_cubic_ramified_completion {K : Type*} [Field K] [NumberField K]
    (γ : 𝓞 K) (M : minpoly ℤ γ = (X : ℤ[X]) ^ 3 - X ^ 2 - 2 * X - 8)
    (B : (Algebra.adjoin ℤ { γ }).toSubmodule.toAddSubgroup.index = 2) :
    ∃ r t h : ℤ_[503],
      r ^ 3 - r ^ 2 - 2 * r - 8 = 0 ∧
        PadicInt.toZMod r = 299 ∧
          2 * t = 1 ∧
            (3 * r ^ 2 - 2 * r - 2) * h = 1 ∧
              (∃ e :
                  AdjoinRoot ((X : ℤ_[503][X]) ^ 3 - X ^ 2 - 2 * X - 8) ≃+*
                    ℤ_[503] × AdjoinRoot ((X : ℤ_[503][X]) ^ 2 + 503),
                  e (root _) =
                    (r, algebraMap _ _ ((1 - r) * t) + algebraMap _ _ h * root _)) ∧
                ∀ k : ℕ,
                  let ρ := PadicInt.toZModPow (p := 503) k
                  ∃ e :
                    (𝓞 K ⧸ span {((503 : 𝓞 K) ^ k)}) ≃+*
                      ZMod (503 ^ k) × AdjoinRoot ((X : (ZMod (503 ^ k))[X]) ^ 2 + 503),
                    e ((Ideal.Quotient.mk _) γ) =
                      (ρ r,
                        algebraMap _ _ (ρ ((1 - r) * t)) + algebraMap _ _ (ρ h) * root _) := by
  obtain ⟨r, F, V, U⟩ := liftRoot; obtain ⟨h, H⟩ := isUnit_iff_exists_inv.mp U
  have two : IsUnit (2 : Zp) :=
    PadicInt.isUnit_iff.mpr
      (le_antisymm (PadicInt.norm_le_one _)
        (not_lt.mp fun A ↦
          (by decide : (2 : ZMod 503) ≠ 0)
            (by simpa only [map_ofNat] using (redzero _).mpr A)))
  obtain ⟨t, T⟩ := isUnit_iff_exists_inv.mp two; obtain ⟨e, G, _⟩ := cubicSplit r t h F T H
  refine ⟨r, t, h, F, V, T, H, ⟨e, G⟩, ?_⟩; intro k; let ρ := PadicInt.toZModPow (p := 503) k
  obtain ⟨v, W⟩ := quotPresentation γ M B k
  obtain ⟨z, Z, _⟩ :=
    cubicSplit (ρ r) (ρ t) (ρ h)
      (by simpa only [f, map_sub, map_mul, map_pow, map_ofNat, map_zero] using congrArg ρ F)
      (by simpa only [map_mul, map_ofNat, map_one] using congrArg ρ T)
      (by simpa only [der, map_mul, map_sub, map_ofNat, map_pow, map_one] using congrArg ρ H)
  exact ⟨v.trans z, by rw [RingEquiv.trans_apply, W, Z, map_mul ρ, map_sub ρ, map_one ρ]⟩

private lemma idealProd {R : Type*} [CommRing R] {x : R} (hx : f x = 0) :
    span ({(503 : R)} : Set R) =
      span ({503, x - 299} : Set R) * span ({503, x - 354} : Set R) ^ 2 := by
  let p := (503 : R); let a := x - 299; let b := x - 354; let I := span ({ p, a } : Set R);
  let J := span ({ p, b } : Set R)
  have pi' : p ∈ I := subset_span (by simp); have pj : p ∈ J := subset_span (by simp)
  have ai : a ∈ I := subset_span (by simp); have bj : b ∈ J := subset_span (by simp)
  have C : IsCoprime I J :=
    Ideal.isCoprime_iff_sup_eq.mpr
      ((Ideal.eq_top_iff_one _).mpr
        (by
          apply Submodule.mem_sup.mpr;
          refine
            ⟨-64 * a + 7 * p, I.add_mem (I.mul_mem_left _ ai) (I.mul_mem_left _ pi'), 64 * b,
              J.mul_mem_left _ bj, ?_⟩;
          dsimp [a, b, p]; ring))
  have pj2 : p ∈ J ^ 2 := by
    have u : 87944 * p ∈ J ^ 2 := by
      have e : 87944 * p = -(b + 1061) * b ^ 2 - 746 * (p * b) := by
        dsimp [b, p];
        dsimp [f] at hx; linear_combination hx
      rw [e, pow_two, pow_two];
      exact
        (J * J).sub_mem ((J * J).mul_mem_left _ (mul_mem_mul bj bj))
          ((J * J).mul_mem_left _ (mul_mem_mul pj bj))
    have e : p = 385 * (87944 * p) - 67313 * (p * p) := by dsimp [p]; ring
    rw [e];
    exact
      (J ^ 2).sub_mem ((J ^ 2).mul_mem_left _ u)
        ((J ^ 2).mul_mem_left _ (by rw [pow_two]; exact mul_mem_mul pj pj))
  change span { p } = I * J ^ 2; apply le_antisymm
  · rw [Ideal.mul_eq_inf_of_isCoprime C.pow_right];
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨pi', pj2⟩)
  · change span { p, a } * span { p, b } ^ 2 ≤ span { p };
    rw [pow_two, Ideal.span_insert p _, Ideal.span_insert p _];
    simp only [Ideal.mul_sup, Ideal.sup_mul, sup_le_iff,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_span_singleton];
    have D : p ∣ a * (b * b) :=
      ⟨-2 * x ^ 2 + 670 * x - 74492, by
        dsimp [a, b, p]; dsimp [f] at hx;
        linear_combination hx⟩
    repeat' apply And.intro
    all_goals
      first
      | exact D
      | exact dvd_mul_right ..
      | exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
      | exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

private lemma idealResidue {K : Type*} [Field K] [NumberField K] (γ : 𝓞 K)
    (M : minpoly ℤ γ = f X) (B : (Algebra.adjoin ℤ { γ }).toSubmodule.toAddSubgroup.index = 2)
    (j : ℕ) (H : f (j : ZMod 503) = 0) :
    Nonempty ((𝓞 K ⧸ span {(503 : 𝓞 K), γ - j}) ≃+* ZMod 503) := by
  have two : (2 : ℤ) ∈ (conductor ℤ γ).comap (algebraMap ℤ _) := by
    apply mem_conductor_iff.mpr; intro b;
    have C := (Algebra.adjoin ℤ { γ }).toSubmodule.toAddSubgroup.nsmul_index_mem b;
    rw [B] at C; simpa [two_smul, two_mul, map_ofNat] using C
  have h : IsCoprime (2 : ℤ) 503 := ⟨-251, 1, by decide⟩
  have hp : ¬503 ∣ γ.exponent :=
    NumberField.RingOfIntegers.not_dvd_exponent_iff.mpr
      (codisjoint_iff.mpr
        (by
          apply top_unique;
          rw [←
            Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff 2 503).mpr h)];
          exact sup_le_sup (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr two)) le_rfl))
  let Q : ℤ[X] := X - C (j : ℤ)
  have F : Q.map (Int.castRingHom (ZMod 503)) = X - C (j : ZMod 503) := by simp [Q]
  have mem : Q.map (Int.castRingHom (ZMod 503)) ∈ γ.monicFactorsMod 503 := by
    rw [F, NumberField.RingOfIntegers.mem_monicFactorsMod_iff];
    refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, ?_⟩; rw [dvd_iff_isRoot];
    simpa [M, f, IsRoot.def, map_ofNat, eval_ofNat] using H
  have E := (NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpanPair hp mem).symm
  have S : span {(503 : 𝓞 K), γ - j} = span {(503 : 𝓞 K), aeval γ Q} := by simp [Q]
  exact
    ⟨((Ideal.quotEquivOfEq S).trans E).trans
        ((Ideal.quotEquivOfEq (congrArg (fun x : (ZMod 503)[X] ↦ span { x }) F)).trans
          (Polynomial.quotientSpanXSubCAlgEquiv _).toRingEquiv)⟩

private lemma rootsFirst (x : ZMod 503) : f x = 0 ↔ x = 299 ∨ x = 354 := by
  have E : f x = (x - 299) * (x - 354) ^ 2 := by
    have h : (503 : ZMod 503) = 0 := by decide
    dsimp [f]; linear_combination (2 * x ^ 2 - 670 * x + 74492) * h
  rw [E, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, sub_eq_zero]

private lemma liftResidue (n : ℤ) (H : (503 : ℤ) ^ 2 ∣ f n) : (503 : ℤ) ∣ n - 299 := by
  have hp : (503 : ℤ) ∣ f n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) H
  have Z : f (n : ZMod 503) = 0 := by
    have E : ((f n : ℤ) : ZMod 503) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hp;
    push_cast [f] at E; exact E
  rcases (rootsFirst _).mp Z with A | A
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; push_cast; rw [A, sub_self]
  · have J : (503 : ℤ) ∣ n - 354 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp;
      push_cast; rw [A, sub_self]
    obtain ⟨v, V⟩ := J; obtain ⟨w, W⟩ := H
    have E : f n = 503 ^ 2 * (503 * v ^ 3 + 1061 * v ^ 2 + 746 * v) + 503 * 87944 := by
      rw [show n = 354 + 503 * v by omega]; dsimp [f]; ring
    rw [E] at W; omega

private lemma uniqueInt {n m : ℤ} {k : ℕ} (K : 2 ≤ k) (N : (503 : ℤ) ^ k ∣ f n)
    (M : (503 : ℤ) ^ k ∣ f m) : (503 : ℤ) ^ k ∣ n - m := by
  obtain ⟨u, U⟩ := liftResidue n ((pow_dvd_pow _ K).trans N)
  obtain ⟨v, V⟩ := liftResidue m ((pow_dvd_pow _ K).trans M)
  let b := n ^ 2 + n * m + m ^ 2 - n - m - 2
  have H : IsCoprime (503 : ℤ) b := by
    have E : b = 7 + 503 * (532 + 896 * (u + v) + 503 * (u ^ 2 + u * v + v ^ 2)) := by
      dsimp [b]; rw [show n = 299 + 503 * u by omega, show m = 299 + 503 * v by omega]; ring
    rw [E];
    exact ⟨-1 - 72 * (532 + 896 * (u + v) + 503 * (u ^ 2 + u * v + v ^ 2)), 72, by ring⟩
  apply H.pow_left.dvd_of_dvd_mul_right; convert! dvd_sub N M using 1; dsimp [b, f]; ring

/-- **The repeated root disappears at the second level.**

There are two scalar roots of $X^3-X^2-2X-8$ modulo 503. At every higher power only the branch
through 299 survives; at the second level its value is 170313.

Source: Keith Conrad, [Factoring after Dedekind](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekindf.pdf#page=5),
Example 7, pages 5–6. The lifting assertion is derived here. -/
public theorem dedekind_cubic_scalar_roots_at_503 :
    (∀ x : ZMod 503, x ^ 3 - x ^ 2 - 2 * x - 8 = 0 ↔ x = 299 ∨ x = 354) ∧
      (∀ k : ℕ, 2 ≤ k → ∃! x : ZMod (503 ^ k), x ^ 3 - x ^ 2 - 2 * x - 8 = 0) ∧
        (∀ x : ZMod (503 ^ 2), x ^ 3 - x ^ 2 - 2 * x - 8 = 0 ↔ x = 170313) := by
  have uni (k : ℕ) (K : 2 ≤ k) {x y : ZMod (503 ^ k)} (X : f x = 0) (Y : f y = 0) : x = y := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
    have L {a : ℤ} (A : f (a : ZMod (503 ^ k)) = 0) : (503 : ℤ) ^ k ∣ f a := by
      have C : ((f a : ℤ) : ZMod (503 ^ k)) = 0 := by
        push_cast [f]; exact A
      simpa only [Int.natCast_pow, Nat.cast_ofNat] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp C
    have J : ((503 ^ k : ℕ) : ℤ) ∣ n - m := by
      simpa only [Int.natCast_pow, Nat.cast_ofNat] using uniqueInt K (L X) (L Y)
    simpa only [Int.cast_sub, sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr J
  refine ⟨rootsFirst, ?_, ?_⟩
  · intro k K; obtain ⟨r, F, _, _⟩ := liftRoot
    have E : f (PadicInt.toZModPow k r) = 0 := by
      simpa only [f, map_pow, map_sub, map_mul, map_zero, map_ofNat] using
        congrArg (PadicInt.toZModPow k) F
    exact ⟨_, E, fun _ A ↦ uni k K A E⟩
  · intro x; have E : f (170313 : ZMod (503 ^ 2)) = 0 := by decide +kernel
    exact ⟨fun A ↦ uni 2 le_rfl A E, fun h ↦ h ▸ E⟩

/-- **The two prime ideals over 503.**

Let the ring of integers contain a root of $X^3-X^2-2X-8$ with this minimal polynomial and
power-order index two. The ideals generated by 503 and the root minus 299 or 354 both have
residue field of order 503. Their product, with the latter ideal squared, is the ideal of 503.

Source: Keith Conrad, [Factoring after Dedekind](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekindf.pdf#page=5),
Example 7, pages 5–6. The repeated factor has ramification index two and residue degree one. -/
public theorem dedekind_cubic_prime_ideals_at_503 {K : Type*} [Field K] [NumberField K]
    (γ : 𝓞 K) (M : minpoly ℤ γ = (X : ℤ[X]) ^ 3 - X ^ 2 - 2 * X - 8)
    (B : (Algebra.adjoin ℤ { γ }).toSubmodule.toAddSubgroup.index = 2) :
    let I := span ({(503 : 𝓞 K), γ - 299} : Set (𝓞 K));
    let J := span ({(503 : 𝓞 K), γ - 354} : Set (𝓞 K))
    I.IsMaximal ∧
      J.IsMaximal ∧
        Nonempty ((𝓞 K ⧸ I) ≃+* ZMod 503) ∧
          Nonempty ((𝓞 K ⧸ J) ≃+* ZMod 503) ∧ span {(503 : 𝓞 K)} = I * J ^ 2 := by
  obtain ⟨e⟩ := idealResidue γ M B 299 (by decide +kernel);
  obtain ⟨v⟩ := idealResidue γ M B 354 (by decide +kernel)
  have W := minpoly.aeval ℤ γ; rw [M] at W;
  simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X] at W
  exact
    ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
        (e.toMulEquiv.isField (Field.toIsField _)),
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
        (v.toMulEquiv.isField (Field.toIsField _)),
      ⟨e⟩, ⟨v⟩, idealProd W⟩

end MetaMathlibExt
