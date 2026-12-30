/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib

/-! # The square characters of a cubic field of discriminant −8763 -/
namespace MetaMathlibExt
namespace ThreeCubicCharacters
noncomputable section
open Polynomial QuadraticAlgebra
private abbrev f {R : Type*} [CommRing R] : Polynomial R :=
  X ^ 3 + X ^ 2 + 5 * X - 16

private abbrev F {R : Type*} [CommRing R] (x : R) :=
  x ^ 3 + x ^ 2 + 5 * x - 16

private abbrev eta {R : Type*} [CommRing R] (x : R) :=
  4 * x ^ 2 + x - 13

private instance primeEleven : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private lemma irr : Irreducible (f (R := ℚ)) := by
  have h : (f (R := ℤ)).Monic := by dsimp [f]; monicity!
  have J : Irreducible (f (R := ZMod 11)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have D : (f (R := ZMod 11)).natDegree = 3 := by dsimp [f]; compute_degree!
      simp [D]
    · intro z; change Polynomial.eval z f ≠ 0;
      simpa [f] using (by decide +kernel : ∀ z : ZMod 11, F z ≠ 0) z
  have R :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 11)) f h
      (by simpa [f] using J);
  simpa [f] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast h.isPrimitive).mp R

private abbrev K :=
  AdjoinRoot (f (R := ℚ))

private instance irrFact : Fact (Irreducible (f (R := ℚ))) :=
  ⟨irr⟩

private abbrev t : K :=
  AdjoinRoot.root f

private def p (i : Fin 8) : ℕ :=
  ![89, 41, 5, 53, 19, 7, 7, 7] i

private def residue (i : Fin 8) : ℕ :=
  ![18, 25, 3, 5, 6, 4, 6, 3] i

private instance pPrime (i : Fin 8) : Fact (p i).Prime :=
  ⟨(by decide +kernel : ∀ i : Fin 8, (p i).Prime) i⟩

private abbrev bit (i : Fin 8) (j : Fin 3) : ℕ :=
  (i.val / 2 ^ (2 - j.val)) % 2

private abbrev coll {A : Type*} [CommRing A] (z : A) (b : Fin 3 → Fin 2) : A :=
  (-1 : A) ^ (b 0).val * z ^ (b 1).val * (eta z) ^ (b 2).val

private lemma simple (i : Fin 8) :
    let r : ZMod (p i) := residue i;
    F r = 0 ∧ 3 * r ^ 2 + 2 * r + 5 ≠ 0 :=
  by fin_cases i <;> decide +kernel

private lemma localRoot (i : Fin 8) :
    ∃ z : ℤ_[p i], F z = 0 ∧ PadicInt.toZMod z = (residue i : ZMod (p i)) := by
  let a : ℤ_[p i] := residue i; let r := PadicInt.toZMod (p := p i);
  have A : r a = (residue i : ZMod (p i)) := by simp [a, r]
  have ev (x : ℤ_[p i]) : (aeval x) (f (R := ℤ)) = F x := by simp [f, map_ofNat]
  have ed : (aeval a) (f (R := ℤ)).derivative = 3 * a ^ 2 + 2 * a + 5 := by
    simp [f, derivative_pow, map_ofNat]
  have zero (x : ℤ_[p i]) : r x = 0 ↔ (p i : ℤ_[p i]) ∣ x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  have J : r (F a) = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, A];
    exact (simple i).1
  have U : IsUnit (3 * a ^ 2 + 2 * a + 5) := by
    by_contra H;
    have Z : 3 * a ^ 2 + 2 * a + 5 ∈ RingHom.ker r := by rw [PadicInt.ker_toZMod]; exact H
    change r _ = 0 at Z; simp only [map_add, map_mul, map_pow, map_ofNat, A] at Z;
    exact (simple i).2 Z
  have D := PadicInt.isUnit_iff.mp U;
  obtain ⟨z, E, Q, _, _⟩ :=
    hensels_lemma (F := f (R := ℤ)) (a := a)
      (by
        rw [ev, ed, D, one_pow];
        exact (PadicInt.norm_lt_one_iff_dvd _).mpr ((zero _).mp J));
  use z, (ev z).symm.trans E; rw [← A, ← sub_eq_zero, ← map_sub, zero];
  apply (PadicInt.norm_lt_one_iff_dvd _).mp; rw [ed, D] at Q; exact Q

private lemma cert (i : Fin 8) (j : Fin 3) :
    let r : ZMod (p i) := residue i;
    let a : Fin 3 → ZMod (p i) := ![-1, r, eta r];
    a j ^ ((p i - 1) / 2) = (-1 : ZMod (p i)) ^ (bit i j) :=
  by fin_cases i <;> fin_cases j <;> decide +kernel

private lemma obstruct (b : Fin 3 → Fin 2) (B : b ≠ 0) :
    ∃ i : Fin 8, ¬IsSquare (coll (residue i : ZMod (p i)) b) := by
  have J :
    ∀ b : Fin 3 → Fin 2,
      b ≠ 0 → ∃ i : Fin 8, ∀ a : ZMod (p i), coll (residue i : ZMod (p i)) b ≠ a * a :=
    by decide +kernel
  obtain ⟨i, h⟩ := J b B; exact ⟨i, fun ⟨a, A⟩ ↦ h a A⟩

private lemma emb (i : Fin 8) (z : ℤ_[p i]) (E : F z = 0) :
    ∃ e : K →ₐ[ℚ] ℚ_[p i], e t = (z : ℚ_[p i]) := by
  have Q : F (z : ℚ_[p i]) = 0 := by
    have Z := congrArg ((↑) : ℤ_[p i] → ℚ_[p i]) E;
    dsimp only [F] at Z ⊢; push_cast at Z; exact Z
  have J : eval₂ (Algebra.ofId ℚ ℚ_[p i]).toRingHom (z : ℚ_[p i]) f = 0 := by
    simpa only [f, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_ofNat,
      map_ofNat] using Q
  exact ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ _) _ J, AdjoinRoot.liftAlgHom_root ..⟩

private lemma independent {b : Fin 3 → Fin 2} (B : b ≠ 0) : ¬IsSquare (coll t b) := by
  obtain ⟨i, I⟩ := obstruct b B; obtain ⟨z, Z, R⟩ := localRoot i; obtain ⟨e, E⟩ := emb i z Z;
  rintro ⟨w, W⟩; have Q := congrArg e W; change e (coll t b) = e (w * w) at Q;
  simp only [coll, eta, map_neg, map_one, map_sub, map_add, map_mul, map_pow, map_ofNat,
    E] at Q
  have J : ((coll z b : ℤ_[p i]) : ℚ_[p i]) = e w * e w := by push_cast [coll, eta]; exact Q
  have A : ‖e w‖ ≤ 1 := by
    have h := congrArg Norm.norm J;
    rw [norm_mul, PadicInt.norm_coe] at h;
    nlinarith [PadicInt.norm_le_one (coll z b), norm_nonneg (e w)]
  let v : ℤ_[p i] := ⟨e w, A⟩; have S : coll z b = v * v := Subtype.ext J; apply I;
  use PadicInt.toZMod v; have T := congrArg PadicInt.toZMod S;
  simpa only [coll, eta, map_mul, map_pow, map_neg, map_one, map_add, map_sub, map_ofNat,
    R] using T

private abbrev Q (E : Type*) [CommRing E] (a : E) :=
  QuadraticAlgebra E a 0

private lemma nonsq {E : Type*} [Field E] [CharZero E] (a b : E) (B : ¬IsSquare b)
    (H : ¬IsSquare (a * b)) : ¬IsSquare (algebraMap E (Q E a) b) := by
  rintro ⟨x, X⟩; have I := congrArg QuadraticAlgebra.im X;
  have R := congrArg QuadraticAlgebra.re X; change b = x.re * x.re + a * x.im * x.im at R;
  change 0 = x.re * x.im + x.im * x.re + 0 * x.im * x.im at I;
  have J : x.re * x.im = 0 := by linear_combination -I / 2
  rcases mul_eq_zero.mp J with h | h
  · apply H; use a * x.im; rw [R, h]; ring
  · apply B; use x.re; simpa [h] using R

private lemma table :
    (¬IsSquare (-1 : K)) ∧
      (¬IsSquare t) ∧
        (¬IsSquare (-t)) ∧
          (¬IsSquare (eta t)) ∧
            (¬IsSquare (-eta t)) ∧ (¬IsSquare (t * eta t)) ∧ (¬IsSquare (-(t * eta t))) := by
  have h (a b c : Fin 2) (H : (![a, b, c] : Fin 3 → Fin 2) ≠ 0) :
    ¬IsSquare (coll t ![a, b, c]) := independent H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [coll] using h 1 0 0 (by decide)
  · simpa [coll] using h 0 1 0 (by decide)
  · simpa [coll] using h 1 1 0 (by decide)
  · simpa [coll] using h 0 0 1 (by decide)
  · simpa [coll] using h 1 0 1 (by decide)
  · simpa [coll] using h 0 1 1 (by decide)
  · simpa [coll] using h 1 1 1 (by decide)

private abbrev qrad (E : Type*) [Field E] [Algebra K E] (a : K) :=
  Q E (algebraMap K E a)

private abbrev E1 :=
  qrad K (-1)

private instance nz1 : Fact (¬IsSquare (algebraMap K K (-1 : K))) :=
  ⟨table.1⟩

private abbrev E2 :=
  qrad E1 t

private instance nz2 : Fact (¬IsSquare (algebraMap K E1 t)) :=
  ⟨nonsq _ _ table.2.1 (by simpa using table.2.2.1)⟩

private abbrev E3 :=
  qrad E2 (eta t)

private instance nz3 : Fact (¬IsSquare (algebraMap K E2 (eta t))) :=
  ⟨by
    have h := table.2.2.2; change ¬IsSquare (algebraMap E1 E2 (algebraMap K E1 (eta t)));
    apply nonsq
    · exact nonsq _ _ h.1 (by simpa using h.2.1)
    · rw [← map_mul]; exact nonsq _ _ h.2.2.1 (by simpa using h.2.2.2)⟩

private lemma rank8 : Module.finrank K E3 = 8 := by
  rw [← Module.finrank_mul_finrank K E2 E3, ← Module.finrank_mul_finrank K E1 E2,
    QuadraticAlgebra.finrank_eq_two, QuadraticAlgebra.finrank_eq_two,
    QuadraticAlgebra.finrank_eq_two]

private abbrev sg {R : Type*} [CommRing R] (s : ℤˣ) : R :=
  ((s : ℤ) : R)

private lemma selfsg {R : Type*} [CommRing R] (s : ℤˣ) : sg (R := R) s * sg s = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sg]

private def act {E : Type*} [Field E] [Algebra K E] (a : K) (σ : E ≃ₐ[K] E) (s : ℤˣ) :
    qrad E a ≃ₐ[K] qrad E a
    where
  toFun x := ⟨σ x.re, sg s * σ x.im⟩
  invFun x := ⟨σ.symm x.re, sg s * σ.symm x.im⟩
  left_inv x := by ext <;> dsimp <;> simp [sg, ← mul_assoc, selfsg]
  right_inv x := by ext <;> dsimp <;> simp [sg, ← mul_assoc, selfsg]
  map_mul' x
    y := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> apply QuadraticAlgebra.ext <;>
        simp [re_mul, im_mul, sg, σ.commutes, add_comm]
  map_add' x y := by ext <;> simp [mul_add]
  commutes'
    x := by
    apply QuadraticAlgebra.ext; · exact σ.commutes x
    change sg s * σ 0 = 0; simp

private def rep (s : Fin 3 → ℤˣ) :=
  act (E := E2) (eta t)
    (act (E := E1) t (act (E := K) (-1) (AlgEquiv.refl : K ≃ₐ[K] K) (s 0)) (s 1)) (s 2)

private def actHom : (Fin 3 → ℤˣ) →* (E3 ≃ₐ[K] E3)
    where
  toFun := rep
  map_one' := by
    apply AlgEquiv.ext; intro x;
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        apply QuadraticAlgebra.ext <;>
      simp [rep, act, sg]
  map_mul' s
    t := by
    apply AlgEquiv.ext; intro x;
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
          apply QuadraticAlgebra.ext <;>
        simp [rep, act, sg, mul_assoc] <;>
      ring

private def b0 : E3 :=
  algebraMap E2 E3 (algebraMap E1 E2 (omega : E1))

private def b1 : E3 :=
  algebraMap E2 E3 (omega : E2)

private def b2 : E3 :=
  omega

private def basisRoot : Fin 3 → E3 :=
  ![b0, b1, b2]

private lemma action (s : Fin 3 → ℤˣ) (i : Fin 3) :
    actHom s (basisRoot i) = sg (s i) * basisRoot i := by
  fin_cases i <;> apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        apply QuadraticAlgebra.ext <;>
      simp [rep, act, actHom, basisRoot, b0, b1, b2, sg, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul]

private lemma omega_sq {E : Type*} [Field E] (a : E) :
    (omega : Q E a) ^ 2 = algebraMap E _ a := by
  rw [pow_two, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

private lemma bspec (i : Fin 3) :
    (basisRoot i) ^ 2 = algebraMap K E3 ((![-1, t, eta t] : Fin 3 → K) i) := by
  fin_cases i <;> dsimp [basisRoot, b0, b1, b2] <;> simp only [← map_pow, omega_sq] <;> rfl

private lemma bne (i : Fin 3) : basisRoot i ≠ 0 := by
  fin_cases i <;>
    simp [basisRoot, b0, b1, b2,
      show (omega : E1) ≠ 0 by
          intro h; have H := congrArg QuadraticAlgebra.im h;
          exact one_ne_zero H,
      show (omega : E2) ≠ 0 by
          intro h; have H := congrArg QuadraticAlgebra.im h;
          exact one_ne_zero H,
      show (omega : E3) ≠ 0 by
          intro h; have H := congrArg QuadraticAlgebra.im h;
          exact one_ne_zero H]

private lemma bijact : Function.Bijective actHom := by
  have I : Function.Injective actHom := by
    intro a b E; funext i; apply Units.ext;
    apply Int.cast_injective (α := E3); apply mul_right_cancel₀ (b := basisRoot i) (bne i);
    rw [← action, ← action, E]
  have H : Fintype.card (Fin 3 → ℤˣ) = 8 := by simp [Fintype.card_units_int]
  let fd : FiniteDimensional K E3 := FiniteDimensional.of_finrank_pos (by rw [rank8]; decide)
  classical apply (Fintype.bijective_iff_injective_and_card _).mpr;
  refine ⟨I, le_antisymm (Fintype.card_le_of_injective _ I) ?_⟩; rw [H, ← rank8];
  exact AlgEquiv.card_le

open NumberField
private instance kfd : FiniteDimensional ℚ K :=
  (AdjoinRoot.powerBasis (show (f : ℚ[X]).Monic by dsimp [f]; monicity!).ne_zero).finite

private instance knf : NumberField K
    where
  to_charZero := inferInstance
  to_finiteDimensional := kfd

private instance efd : FiniteDimensional K E3 :=
  FiniteDimensional.of_finrank_pos (by rw [rank8]; decide)

private instance enf : NumberField E3
    where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.trans K E3

private instance gal : IsGalois K E3 :=
  IsGalois.of_card_aut_eq_finrank _ _
    (by
      rw [rank8, ← Nat.card_congr (Equiv.ofBijective _ bijact), Nat.card_eq_fintype_card];
      simp [Fintype.card_units_int])

private lemma tint : IsIntegral ℤ t := by
  refine ⟨f (R := ℤ), by dsimp [f]; monicity!, ?_⟩; change aeval t (f (R := ℤ)) = 0;
  have R : F t = 0 := by
    have J : aeval t (f (R := ℚ)) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self;
    simpa only [f, aeval_X, map_add, map_sub, map_pow, map_mul, map_ofNat, F] using J
  simpa only [f, map_sub, map_add, map_pow, map_mul, map_ofNat, aeval_X] using R

private def theta : 𝓞 K :=
  ⟨t, tint⟩

private def valO (i : Fin 8) (e : K →ₐ[ℚ] ℚ_[p i]) : 𝓞 K →+* ℤ_[p i]
    where
  toFun
    x :=
    ⟨e x.val, by
      have H : IsIntegral ℤ (e x.val) := IsIntegral.map e x.prop;
      obtain ⟨y, Y⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[p i])).mp H.tower_top;
      rw [← Y]; exact PadicInt.norm_le_one y⟩
  map_zero' := Subtype.ext (map_zero e)
  map_one' := Subtype.ext (map_one e)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

private def red (i : Fin 8) (e : K →ₐ[ℚ] ℚ_[p i]) : 𝓞 K →+* ZMod (p i) :=
  PadicInt.toZMod.comp (valO i e)

private lemma unram (i : Fin 8) (e : K →ₐ[ℚ] ℚ_[p i]) :
    (Ideal.span {(p i : ℤ)}).ramificationIdx' (RingHom.ker (red i e)) = 1 := by
  let P := RingHom.ker (red i e); let m := valO i e; let A := Ideal.span {(p i : ℤ_[p i])};
  have h : P.map m ≤ A := by
    apply Ideal.map_le_iff_le_comap.mpr; intro x H;
    change PadicInt.toZMod (m x) = 0 at H; change m x ∈ A; dsimp only [A];
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact H
  apply Ideal.ramificationIdx'_spec
  · rw [Ideal.map_span, Set.image_singleton, pow_one, Ideal.span_singleton_le_iff_mem];
    change red i e ((p i) : 𝓞 K) = 0; simp
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]; intro H;
    change (p i : 𝓞 K) ∈ P ^ 2 at H; have J := Ideal.mem_map_of_mem m H;
    rw [Ideal.map_pow, map_natCast] at J; have Q := (pow_le_pow_left' h 2) J;
    change (p i : ℤ_[p i]) ∈ (Ideal.span {(p i : ℤ_[p i])}) ^ 2 at Q;
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at Q; obtain ⟨y, Y⟩ := Q;
    have z : (p i : ℤ_[p i]) ≠ 0 := Nat.cast_ne_zero.mpr (pPrime i).out.ne_zero;
    have U : (p i : ℤ_[p i]) * y = 1 := by apply mul_left_cancel₀ z; linear_combination -Y
    have H := congrArg PadicInt.toZMod U; apply zero_ne_one (α := ZMod (p i));
    simpa only [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_one] using H

private def oi (j : Fin 3) : 𝓞 E3 :=
  ⟨basisRoot j, by
    apply IsIntegral.of_pow (by decide : 0 < 2); rw [bspec];
    apply IsIntegral.algebraMap (R := ℤ);
    fin_cases j <;> dsimp [eta] <;>
      first
      | exact tint
      | exact isIntegral_one.neg
      |
        exact
          (((isIntegral_natCast 4).mul (tint.pow _)).add tint).sub (isIntegral_natCast 13)⟩

private def signs (i : Fin 8) (j : Fin 3) : ℤˣ :=
  (-1 : ℤˣ) ^ (bit i j)

private lemma signsInj {R : Type*} [Field R] (a b : ℤˣ) (hn : (2 : R) ≠ 0)
    (h : sg (R := R) a = sg b) : a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
    first
    | rfl
    |
      (exfalso; apply hn;
        norm_num only [sg, Units.val_neg, Units.val_one, Int.cast_one, Int.cast_neg] at h;
        first
        | linear_combination h
        | linear_combination -h)

set_option maxHeartbeats 1400000 in
-- The three nested quadratic extensions occur together in the residue-field comparison.
private lemma frob (i : Fin 8) :
    ∃ (v : 𝓞 K →+* ZMod (p i)) (Q : Ideal (𝓞 E3)),
      v theta = residue i ∧
        (Ideal.span {(p i : ℤ)}).ramificationIdx' (RingHom.ker v) = 1 ∧
          Q.IsMaximal ∧
            Q.LiesOver (RingHom.ker v) ∧
              ∀ x : 𝓞 E3,
                Ideal.Quotient.mk Q ((actHom (signs i)) • x) = Ideal.Quotient.mk Q x ^ p i := by
  classical
  obtain ⟨z, Z, R⟩ := localRoot i; obtain ⟨e, E⟩ := emb i z Z; let v := red i e;
  have θ : v theta = residue i := by
    change PadicInt.toZMod (valO i e theta) = _;
    rw [show valO i e theta = z from Subtype.ext E]; exact R
  let P := RingHom.ker v;
  let mP : P.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective v (ZMod.ringHom_surjective _) (K := ⊥)
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E3) P;
  let mq := mQ; let lo := lies; let fp := Ideal.Quotient.field P;
  let fq := Ideal.Quotient.field Q
  let T := (𝓞 E3) ⧸ Q; let B := (𝓞 K) ⧸ P;
  let ev : B ≃+* ZMod (p i) :=
    RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective v);
  let fB := Fintype.ofEquiv (ZMod (p i)) ev.symm.toEquiv;
  have card : Fintype.card B = p i := (Fintype.card_congr ev.toEquiv).trans (ZMod.card _)
  have qnz : Q ≠ ⊥ := by
    intro h; have F := Ideal.map_le_of_le_comap (Q.over_def P).le;
    have V : (p i : 𝓞 K) ∈ P := by change v _ = 0; simp
    have U := F (Ideal.mem_map_of_mem _ V); rw [h] at U;
    exact (Nat.cast_ne_zero.mpr (pPrime i).out.ne_zero : (p i : 𝓞 E3) ≠ 0) U
  let fT := Fintype.ofFinite T; let G := E3 ≃ₐ[K] E3;
  let GG := IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 E3) K E3
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T;
  obtain ⟨a, h⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  have HH (x : 𝓞 E3) : Ideal.Quotient.mk Q (a.val • x) = Ideal.Quotient.mk Q x ^ p i := by
    have U := Ideal.Quotient.stabilizerHom_apply Q P G a x; rw [h] at U;
    exact
      U.symm.trans
        (by
          change (Ideal.Quotient.mk Q x) ^ Fintype.card B = (Ideal.Quotient.mk Q x) ^ p i;
          rw [card])
  let inj : ZMod (p i) →+* T := (algebraMap B T).comp ev.symm.toRingHom
  have co (x : 𝓞 K) : inj (v x) = Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 E3) x) := by
    have H : ev (Ideal.Quotient.mk P x) = v x :=
      RingHom.quotientKerEquivOfSurjective_apply_mk _ x;
    unfold inj;
    rw [← H, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ev.symm_apply_apply];
    rfl
  let u (j : Fin 3) := Ideal.Quotient.mk Q (oi j);
  have us (j : Fin 3) :
    (u j) ^ 2 =
      inj ((![-1, (residue i : ZMod (p i)), eta (residue i)] : Fin 3 → ZMod (p i)) j) := by
    let c : Fin 3 → 𝓞 K := ![-1, theta, eta theta];
    have H : (oi j) ^ 2 = algebraMap (𝓞 K) (𝓞 E3) (c j) := by
      apply Subtype.ext;
      change (basisRoot j) ^ 2 = _; rw [bspec]; fin_cases j <;> rfl
    have V := congrArg (Ideal.Quotient.mk Q) H; dsimp only [u]; rw [← map_pow, H, ← co];
    congr 1; fin_cases j <;> simp [c, eta, θ, map_ofNat]
  have S (j : Fin 3) : (u j) ^ p i = (sg (signs i j) : T) * u j := by
    have I : p i = 2 * ((p i - 1) / 2) + 1 := by fin_cases i <;> decide
    rw [show (u j) ^ p i = (u j) ^ (2 * ((p i - 1) / 2) + 1) by nth_rw 1 [I], pow_succ,
      pow_mul, us, ← map_pow, cert];
    simp [sg, signs]
  have nz (j : Fin 3) : u j ≠ 0 := by
    intro E; have J := us j; rw [E, zero_pow (by decide)] at J;
    have K := inj.injective (J.symm.trans (map_zero inj).symm);
    have C :
      ∀ i : Fin 8,
        ∀ j : Fin 3,
          (![-1, (residue i : ZMod (p i)), eta (residue i)] : Fin 3 → ZMod (p i)) j ≠ 0 :=
      by decide +kernel
    exact C i j K
  obtain ⟨s, Eσ⟩ := bijact.2 a.val;
  have Gs : s = signs i := by
    funext j; have H := HH (oi j); rw [← Eσ] at H;
    have V : (actHom s) • oi j = (s j : ℤ) • oi j := by
      apply Subtype.ext;
      exact
        (action s j).trans
          (by
            change (↑(↑(s j) : ℤ) : E3) * basisRoot j = ((s j : ℤ) • (oi j)).val;
            rw [zsmul_eq_mul]; push_cast; rfl)
    rw [V, map_zsmul] at H; change (s j : ℤ) • u j = (u j) ^ p i at H;
    rw [zsmul_eq_mul, S] at H
    apply signsInj (R := T) _ _ _ (mul_right_cancel₀ (nz j) H); intro h;
    have A : inj (2 : ZMod (p i)) = inj 0 := by simpa only [map_ofNat, map_zero] using h
    have n2 : ∀ k : Fin 8, (2 : ZMod (p k)) ≠ 0 := by decide +kernel
    exact n2 i (inj.injective A)
  use v, Q, θ, unram i e, mQ, lies; rw [← Gs, Eσ]; exact HH

private lemma genQ {A L : Type*} [Field A] [Field L] [Algebra K L] (a : A) (e : Q A a →+* L)
    (S : Subalgebra K L) (h : ∀ v : A, e (algebraMap A (Q A a) v) ∈ S) (P : e omega ∈ S)
    (x : Q A a) : e x ∈ S := by
  rw [← re_smul_add_im_smul x];
  simp only [Algebra.smul_def, mul_one, map_add, map_mul];
  exact S.add_mem (h _) (S.mul_mem (h _) P)

private lemma gen : Algebra.adjoin K (Set.range basisRoot) = ⊤ := by
  let S := Algebra.adjoin K (Set.range basisRoot);
  have h (j : Fin 3) : basisRoot j ∈ S := Algebra.subset_adjoin ⟨j, rfl⟩;
  apply Algebra.eq_top_iff.mpr; intro x; change (RingHom.id E3) x ∈ S
  apply genQ _ _ _ _ (h 2) x; intro v; change algebraMap E2 E3 v ∈ S;
  apply genQ _ _ _ _ (h 1) v; intro y;
  change ((algebraMap E2 E3).comp (algebraMap E1 E2)) y ∈ S; apply genQ _ _ _ _ (h 0) y;
  intro k; exact S.algebraMap_mem k

end
end ThreeCubicCharacters
open ThreeCubicCharacters Polynomial NumberField

/-- **Three square characters in a cubic field.**

Let $K=\mathbb Q(\alpha)$ with $\alpha^3+\alpha^2+5\alpha-16=0$, and put
$\eta=4\alpha^2+\alpha-13$. The square classes of $-1,\alpha,\eta$ are independent.
Their square roots generate a Galois extension of degree eight, and each of the three
signs can be changed independently. All eight sign patterns for $-1,\alpha,\eta$ occur as arithmetic
Frobenius at unramified degree-one primes of $K$ above rational primes at most 89. The primes with
$(p,\alpha\bmod p)$ equal to $(89,18),(41,25),(5,3),(53,5),(19,6),(7,4),(7,6),(7,3)$ give,
respectively, $(+,+,+),(+,+,-),(+,-,+),(+,-,-),(-,+,+),(-,+,-),(-,-,+),(-,-,-)$.

Source: P. Stevenhagen, [The arithmetic of number rings](https://library.slmath.org/books/Book44/files/08psh.pdf#page=38),
MSRI Publications 44 (2008), Example 12.2, pp. 246–248. The field and the unit are from
the example. The full degree-eight extension and the eight Frobenius witnesses are derived here. -/
public theorem three_square_characters_of_the_cubic_of_discriminant_minus8763 :
    let f : ℚ[X] := X ^ 3 + X ^ 2 + 5 * X - 16
    ∃ h : Irreducible f,
      letI _irrFact : Fact (Irreducible f) := ⟨h⟩;
      let K := AdjoinRoot f;
      let t := AdjoinRoot.root f;
      let η := 4 * t ^ 2 + t - 13;
      let rad : Fin 3 → K := ![-1, t, η]
      (∀ b : Fin 3 → Fin 2,
          b ≠ 0 → ¬IsSquare ((-1 : K) ^ (b 0).val * t ^ (b 1).val * η ^ (b 2).val)) ∧
        ∃ (E : Type) (_ : Field E) (_ : Algebra K E),
          Module.finrank K E = 8 ∧
            IsGalois K E ∧
              ∃ (root : Fin 3 → E) (g : (Fin 3 → ℤˣ) ≃* (E ≃ₐ[K] E)),
                (∀ j, root j ^ 2 = algebraMap K E (rad j)) ∧
                  Algebra.adjoin K (Set.range root) = ⊤ ∧
                    (∀ s j, g s (root j) = (s j : ℤ) * root j) ∧
                      ∃ u : 𝓞 K,
                        u.val = t ∧
                          ∀ i : Fin 8,
                            let p : ℕ := ![89, 41, 5, 53, 19, 7, 7, 7] i;
                            let r : ℕ := ![18, 25, 3, 5, 6, 4, 6, 3] i;
                            let s : Fin 3 → ℤˣ := fun j ↦
                              (-1) ^ ((i.val / 2 ^ (2 - j.val)) % 2)
                            ∃ (v : 𝓞 K →+* ZMod p) (P : Ideal (𝓞 E)),
                              v u = r ∧
                                (Ideal.span {(p : ℤ)}).ramificationIdx' (RingHom.ker v) = 1 ∧
                                  P.IsMaximal ∧
                                    P.LiesOver (RingHom.ker v) ∧
                                      ∀ x : 𝓞 E,
                                        Ideal.Quotient.mk P ((g s) • x) =
                                          Ideal.Quotient.mk P x ^ p := by
  refine
    ⟨irr, fun b h ↦ independent h, E3, (inferInstance : Field E3),
      (inferInstance : Algebra K E3), rank8, gal, basisRoot,
      MulEquiv.ofBijective actHom bijact, bspec, gen, action, theta, rfl, frob⟩

end MetaMathlibExt
