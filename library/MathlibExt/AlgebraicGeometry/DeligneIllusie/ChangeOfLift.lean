/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.DividedDifferential
public import MathlibExt.AlgebraicGeometry.DeligneIllusie.LiftedAffineBasis

/-!
# Change of Frobenius lift

For a restriction U ⊇ V, divide the difference between lifting on V and
lifting on U by p. On one-forms the result is semilinear for the p-th power
of the restriction. The values are ordinary functions on V. Their differentials
measure the failure of the divided differential to commute with restriction.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open KaehlerDifferential FrobeniusGeometry PrimeFieldDeRham CategoryTheory Opposite

variable {p : ℕ} [Fact p.Prime]

namespace Lift

variable {B A C E : Type} [CommRing B] [CommRing A] [CommRing C] [CommRing E]
    {q : B →+* A} {r : C →+* E} (L : Lift p q) (K : Lift p r)
    (u : B →+* C) (v : A →+* E) (hu : ∀ x, r (u x) = v (q x))

include hu in
theorem difference (x : B) : ∃ y : C, K.φ (u x) - u (L.φ x) = p * y := by
  obtain ⟨y, hy⟩ := (K.reduce _).mp
    (show r (K.φ (u x) - u (L.φ x)) = 0 by
      rw [map_sub, K.pow, hu, hu, L.pow, map_pow, sub_self])
  exact ⟨y, hy.symm⟩

include hu in
theorem change_exists [Algebra (ZMod p) A] :
    ∃ h : Ω[A⁄ZMod p] →ₛₗ[(primePowerEndomorphism E p K.char).comp v] E,
      ∀ (x : B) (y : C), K.φ (u x) - u (L.φ x) = p * y →
        h (D (ZMod p) A (q x)) = r y := by
  let F := u.comp L.φ
  let G := K.φ.comp u
  have hf (x : B) : r (F x) = v (q x) ^ p := by
    rw [show F x = u (L.φ x) from rfl, hu, L.pow, map_pow]
  have hg (x : B) : r (G x) = v (q x) ^ p := by
    rw [show G x = K.φ (u x) from rfl, K.pow, hu]
  have cancel (a b : C) (h : (p : C) * a = p * b) : r a = r b := by
    rw [← sub_eq_zero, ← map_sub, ← K.cancel, mul_sub, h, sub_self]
  choose s hs using L.onto
  choose m hm using L.difference K u v hu
  have eq (x : B) : G x - F x = p * m x := hm x
  let f (a : A) := r (m (s a))
  have val (x : B) (y : C) (hy : G x - F x = p * y) : f (q x) = r y := by
    obtain ⟨a, ha⟩ := (L.reduce (s (q x) - x)).mp (by rw [map_sub, hs, sub_self])
    have e : s (q x) = x + p * a := by rw [ha, add_sub_cancel]
    have h : (p : C) * m (s (q x)) = p * (y + (G a - F a)) := by
      rw [← eq, e, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast,
        mul_add, ← hy, mul_sub]
      abel
    exact (cancel _ _ h).trans (by rw [map_add, map_sub, hf, hg, sub_self, add_zero])
  have ha (a b : A) : f (a + b) = f a + f b := by
    obtain ⟨x, rfl⟩ := L.onto a
    obtain ⟨y, rfl⟩ := L.onto b
    rw [← map_add, val x _ (eq x), val y _ (eq y), ← map_add]
    apply val
    rw [map_add, map_add, mul_add, ← eq, ← eq]
    abel
  have hm' (a b : A) : f (a * b) = v a ^ p * f b + v b ^ p * f a := by
    obtain ⟨x, rfl⟩ := L.onto a
    obtain ⟨y, rfl⟩ := L.onto b
    rw [← map_mul, val x _ (eq x), val y _ (eq y), ← hf, ← hg,
      ← map_mul, ← map_mul, ← map_add]
    apply val
    rw [map_mul, map_mul, mul_add, mul_left_comm (p : C) (F x),
      mul_left_comm (p : C) (G y), ← eq, ← eq]
    ring
  obtain ⟨h, hh⟩ := liftSemilinear (ZMod p) ((primePowerEndomorphism E p K.char).comp v)
    ZMod.natCast_zmod_surjective f ha (fun a b => by
      rw [RingHom.comp_apply, RingHom.comp_apply, primePowerEndomorphism_apply,
        primePowerEndomorphism_apply]
      exact hm' a b)
  exact ⟨h, fun x y hy => (hh _).trans (val x y hy)⟩

end Lift

variable {X : PrimeFieldScheme p}

abbrev sectionAlgebra (X : PrimeFieldScheme p) (U : X.left.Opens) :
    Algebra (ZMod p) (sections X U) :=
  ((scalarMap p X).app (op U)).hom.toAlgebra

attribute [local instance] sectionAlgebra

abbrev OneForms (X : PrimeFieldScheme p) (U : X.left.Opens) :=
  Ω[sections X U⁄ZMod p]

variable {U V T : X.left.Opens}

abbrev pull (X : PrimeFieldScheme p) {U V : X.left.Opens} (i : V ≤ U) :
    OneForms X U →ₛₗ[res X i] OneForms X V :=
  (differentials p X).restrictₛₗ (homOfLE i).op

/-- Restriction commutes with the universal derivation on sections by
`PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d`. -/
theorem pull_D (i : V ≤ U) (a : sections X U) :
    pull X i (D (ZMod p) (sections X U) a) = D (ZMod p) (sections X V) (res X i a) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    (scalarMap p X) (homOfLE i).op a

namespace LiftedBasis

variable (S : LiftedBasis p X) {hU : U ∈ S.opens} {hV : V ∈ S.opens} {hT : T ∈ S.opens}

def change (hU : U ∈ S.opens) (hV : V ∈ S.opens) (i : V ≤ U) :
    OneForms X U →ₛₗ[(primePowerEndomorphism _ p (S.lift V hV).char).comp (res X i)]
      sections X V :=
  ((S.lift U hU).change_exists (S.lift V hV) (S.restriction i) (res X i) (S.natural i)).choose

theorem change_D (i : V ≤ U) (x : S.B U) (y : S.B V)
    (hy : (S.lift V hV).φ (S.restriction i x) - S.restriction i ((S.lift U hU).φ x) = p * y) :
    S.change hU hV i (D (ZMod p) (sections X U) (S.q U x)) = S.q V y :=
  ((S.lift U hU).change_exists (S.lift V hV) (S.restriction i) (res X i)
    (S.natural i)).choose_spec _ _ hy

/-- `LinearMap.map_smulₛₗ` for the difference of lifts on nested basis opens.
Scalars act by the p-th power of their restriction. -/
theorem change_smul (i : V ≤ U) (a : sections X U) (ω : OneForms X U) :
    S.change hU hV i (a • ω) = res X i a ^ p * S.change hU hV i ω := by
  rw [LinearMap.map_smulₛₗ, RingHom.comp_apply, primePowerEndomorphism_apply, smul_eq_mul]

theorem differential (i : V ≤ U) (ω : OneForms X U) :
    D (ZMod p) (sections X V) (S.change hU hV i ω) =
      (S.lift V hV).zeta (pull X i ω) - pull X i ((S.lift U hU).zeta ω) := by
  induction ω using DeRham.induction_D with
  | D a =>
    obtain ⟨x, rfl⟩ := (S.lift U hU).onto a
    obtain ⟨y, hy⟩ := (S.lift U hU).correction x
    obtain ⟨z, hz⟩ := (S.lift V hV).correction (S.restriction i x)
    have e : (S.lift V hV).φ (S.restriction i x) - S.restriction i ((S.lift U hU).φ x) =
        p * (z - S.restriction i y) := by
      rw [hy, hz, map_add, map_pow, map_mul, map_natCast, mul_sub, add_sub_add_left_eq_sub]
    rw [S.change_D i x _ e, pull_D, ← S.natural, (S.lift V hV).zeta_D _ _ hz,
      (S.lift U hU).zeta_D _ _ hy, map_add, LinearMap.map_smulₛₗ, pull_D, pull_D,
      map_pow, map_sub, map_sub, S.natural, S.natural, add_sub_add_left_eq_sub]
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add, map_add]; abel
  | smul a x hx =>
    rw [S.change_smul, Derivation.leibniz, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul (sections X V), (S.lift V hV).char, zero_smul,
      smul_zero, add_zero, hx, smul_sub, LinearMap.map_smulₛₗ, Lift.zeta_smul,
      Lift.zeta_smul, LinearMap.map_smulₛₗ, map_pow]

theorem cocycle (i : V ≤ U) (j : T ≤ V) (ω : OneForms X U) :
    S.change hU hT (j.trans i) ω =
      S.change hV hT j (pull X i ω) + res X j (S.change hU hV i ω) := by
  induction ω using DeRham.induction_D with
  | D a =>
    obtain ⟨x, rfl⟩ := (S.lift U hU).onto a
    obtain ⟨y, hy⟩ := (S.lift U hU).difference (S.lift V hV)
      (S.restriction i) (res X i) (S.natural i) x
    obtain ⟨z, hz⟩ := (S.lift V hV).difference (S.lift T hT)
      (S.restriction j) (res X j) (S.natural j) (S.restriction i x)
    have e : (S.lift T hT).φ (S.restriction (j.trans i) x) -
        S.restriction (j.trans i) ((S.lift U hU).φ x) = p * (z + S.restriction j y) := by
      rw [mul_add, ← hz, ← map_natCast (S.restriction j) p, ← map_mul, ← hy, map_sub,
        S.comp i j, S.comp i j]
      abel
    rw [S.change_D _ _ _ e, pull_D, ← S.natural, S.change_D _ _ _ hz, S.change_D _ _ _ hy,
      map_add, S.natural]
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, map_add, map_add]; abel
  | smul a x hx =>
    have eq : res X j (res X i a) = res X (j.trans i) a := by
      change (X.left.presheaf.map _ ≫ X.left.presheaf.map _) a = _
      rw [← Functor.map_comp]
      rfl
    rw [S.change_smul, hx, LinearMap.map_smulₛₗ, S.change_smul, S.change_smul, map_mul,
      map_pow, eq, mul_add]

end LiftedBasis

end MathlibExt.AlgebraicGeometry.DeligneIllusie
