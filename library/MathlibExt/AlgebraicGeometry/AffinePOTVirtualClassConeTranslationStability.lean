/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GlobalPOTVirtualClass
public import MathlibExt.AlgebraicGeometry.POTVirtualPullback

import Mathlib.Algebra.Polynomial.Laurent

/-!
# Cone translation stability

* `WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted.cone_translation_stability`
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.GeometricChowOperators
open MathlibExt.AlgebraicGeometry.POTVirtualPullback

section Helpers

open scoped TensorProduct

variable {R D : Type} [CommRing R] [CommRing D]

private lemma laurent_coeff_mul_mem (f g : LaurentPolynomial R) (n : ℤ) (J : Ideal R)
    (h : ∀ i j : ℤ, i + j = n → f.coeff i * g.coeff j ∈ J) :
    (f * g).coeff n ∈ J := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.sum_mem
  intro j _
  change (if i + j = n then f.coeff i * g.coeff j else 0) ∈ J
  split_ifs with hij
  · exact h i j hij
  · exact J.zero_mem

private def extendedRees (I : Ideal R) : Subalgebra R (LaurentPolynomial R) where
  carrier := {f | ∀ n : ℤ, f.coeff n ∈ I ^ n.toNat}
  mul_mem' {f g} hf hg n := by
    apply laurent_coeff_mul_mem
    intro i j hij
    apply Ideal.pow_le_pow_right (show n.toNat ≤ i.toNat + j.toNat by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul (hf i) (hg j)
  add_mem' hf hg n := Ideal.add_mem _ (hf n) (hg n)
  zero_mem' n := (I ^ n.toNat).zero_mem
  one_mem' n := by
    change (LaurentPolynomial.C (1 : R)).coeff n ∈ I ^ n.toNat
    by_cases h : n = 0
    · subst n
      simp
    · simp only [LaurentPolynomial.C_apply, ite_eq_right h, Ideal.zero_mem]
  algebraMap_mem' r n := by
    change (LaurentPolynomial.C r).coeff n ∈ I ^ n.toNat
    by_cases h : n = 0
    · subst n
      simp
    · simp [h]

private def reesTrunc {I : Ideal R} (f : extendedRees I) : reesAlgebra I :=
  ⟨LaurentPolynomial.trunc f.val, fun n => by
    change f.val.coeff (n : ℤ) ∈ I ^ n
    simpa only [Int.toNat_natCast] using f.prop (n : ℤ)⟩

private lemma toLaurent_coeff_nat (f : Polynomial R) (n : ℕ) :
    f.toLaurent.coeff (n : ℤ) = f.coeff n :=
  Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ _

-- A negative exponent that contributes to degree n forces the other exponent above n.
private lemma trunc_mul_sub_mem {I : Ideal R} (f g : extendedRees I) :
    reesTrunc (f * g) - reesTrunc f * reesTrunc g ∈
      I.map (algebraMap R (reesAlgebra I)) := by
  rw [mem_map_algebraMap_reesAlgebra_iff]
  intro n
  let p := (reesTrunc f).val.toLaurent
  let q := (reesTrunc g).val.toLaurent
  have hp (i : ℤ) (hi : 0 ≤ i) : p.coeff i = f.val.coeff i := by
    lift i to ℕ using hi
    exact toLaurent_coeff_nat _ _
  have hq (i : ℤ) (hi : 0 ≤ i) : q.coeff i = g.val.coeff i := by
    lift i to ℕ using hi
    exact toLaurent_coeff_nat _ _
  have h₁ : ((f.val - p) * g.val).coeff (n : ℤ) ∈ I ^ (n + 1) := by
    apply laurent_coeff_mul_mem
    intro i j hij
    by_cases hi : 0 ≤ i
    · change (f.val.coeff i - p.coeff i) * g.val.coeff j ∈ _
      simp [hp i hi]
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (g.prop j))
  have h₂ : (p * (g.val - q)).coeff (n : ℤ) ∈ I ^ (n + 1) := by
    apply laurent_coeff_mul_mem
    intro i j hij
    by_cases hj : 0 ≤ j
    · change p.coeff i * (g.val.coeff j - q.coeff j) ∈ _
      simp [hq j hj]
    · have hi : 0 ≤ i := by omega
      rw [hp i hi]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (f.prop i))
  have hdiff : f.val * g.val - p * q = (f.val - p) * g.val + p * (g.val - q) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  have hprod : (p * q).coeff (n : ℤ) = ((reesTrunc f).val * (reesTrunc g).val).coeff n := by
    change ((reesTrunc f).val.toLaurent * (reesTrunc g).val.toLaurent).coeff _ = _
    rw [← map_mul, toLaurent_coeff_nat]
  change (f.val * g.val).coeff (n : ℤ) -
    ((reesTrunc f).val * (reesTrunc g).val).coeff n ∈ _
  rw [← hprod]
  change (f.val * g.val - p * q).coeff (n : ℤ) ∈ _
  rw [hdiff]
  exact Ideal.add_mem _ h₁ h₂

private def extendedReesPoint {I : Ideal R} (a : reesAlgebra I →+* D)
    (ha : I ≤ RingHom.ker (a.comp (algebraMap R (reesAlgebra I)))) :
    extendedRees I →+* D where
  toFun f := a (reesTrunc f)
  map_zero' := by
    rw [← a.map_zero]
    apply congrArg a
    exact Subtype.ext (map_zero LaurentPolynomial.trunc)
  map_one' := by
    rw [← a.map_one]
    apply congrArg a
    apply Subtype.ext
    change LaurentPolynomial.trunc (1 : LaurentPolynomial R) = 1
    simpa only [map_one] using Polynomial.trunc_toLaurent (1 : Polynomial R)
  map_add' f g := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (map_add LaurentPolynomial.trunc f.val g.val)
  map_mul' f g := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    exact (Ideal.map_le_iff_le_comap (f := algebraMap R (reesAlgebra I))
      (K := RingHom.ker a)).mpr ha (trunc_mul_sub_mem f g)

private def inverseParameter (I : Ideal R) : extendedRees I :=
  ⟨LaurentPolynomial.T (-1), fun n => by
    by_cases h : n = -1
    · subst n
      simp
    · simp [Ne.symm h]⟩

private def includeRees (I : Ideal R) : reesAlgebra I →ₐ[R] extendedRees I :=
  (Polynomial.toLaurentAlg.comp (reesAlgebra I).val).codRestrict _ fun f n => by
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      rw [Int.toNat_natCast]
      exact (toLaurent_coeff_nat f.val n).symm ▸ f.prop n
    · have hz : n.toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge hn)
      simp [hz]

private lemma extendedReesPoint_include {I : Ideal R} (a : reesAlgebra I →+* D)
    (ha) (f : reesAlgebra I) : extendedReesPoint a ha (includeRees I f) = a f := by
  apply congrArg a
  exact Subtype.ext (Polynomial.trunc_toLaurent f.val)

private lemma extendedReesPoint_parameter {I : Ideal R} (a : reesAlgebra I →+* D) (ha) :
    extendedReesPoint a ha (inverseParameter I) = 0 := by
  rw [← map_zero a]
  apply congrArg a
  apply Subtype.ext
  change LaurentPolynomial.trunc (LaurentPolynomial.T (-1)) = 0
  simpa only [map_one, one_mul, ite_eq_right (show ¬ (0 : ℤ) ≤ -1 by decide)] using
    LaurentPolynomial.trunc_C_mul_T (-1) (1 : R)

variable [Algebra ℂ R] {σ : Type}

-- Substitute the inverse Rees parameter for the Taylor variable. On a degree-one generator,
-- the factor of the Taylor variable cancels the positive Rees parameter.
set_option backward.isDefEq.respectTransparency false in
private lemma translateRees {I : Ideal R} (a : reesAlgebra I →+* D)
    (ha : I ≤ RingHom.ker (a.comp (algebraMap R (reesAlgebra I))))
    (h : R →ₐ[ℂ] Polynomial (MvPolynomial σ R))
    (h₀ : ∀ r, (h r).coeff 0 = MvPolynomial.C r) (v : σ → D) :
    ∃ b : reesAlgebra I →+* D,
      (∀ r, b (algebraMap R (reesAlgebra I) r) = a (algebraMap R (reesAlgebra I) r)) ∧
      ∀ (x : R) (hx : x ∈ I),
        b ⟨Polynomial.monomial 1 x, reesAlgebra.monomial_mem.mpr (by simpa using hx)⟩ =
          a ⟨Polynomial.monomial 1 x, reesAlgebra.monomial_mem.mpr (by simpa using hx)⟩ +
            MvPolynomial.eval₂Hom (a.comp (algebraMap R (reesAlgebra I))) v
              ((h x).coeff 1) := by
  let E := extendedRees I
  let L : MvPolynomial σ E →ₐ[ℂ] MvPolynomial σ (LaurentPolynomial R) :=
    MvPolynomial.mapAlgHom ((extendedRees I).val.restrictScalars ℂ)
  have hL : Function.Injective L := MvPolynomial.map_injective _ Subtype.val_injective
  let k : MvPolynomial σ R →ₐ[ℂ] MvPolynomial σ E :=
    MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom ℂ R E)
  let e := Polynomial.aevalTower k (MvPolynomial.C (inverseParameter I))
  let u : MvPolynomial σ (LaurentPolynomial R) := MvPolynomial.C (LaurentPolynomial.T 1)
  let f := Polynomial.aevalTower (L.comp (e.comp h)) u
  let z := MvPolynomial.eval₂Hom (extendedReesPoint a ha) v
  have heval (p : Polynomial (MvPolynomial σ R)) :
      z (e p) = MvPolynomial.eval₂Hom (a.comp (algebraMap R (reesAlgebra I))) v
        (p.coeff 0) := by
    have heq : z.comp e.toRingHom =
        Polynomial.eval₂RingHom
          (MvPolynomial.eval₂Hom (a.comp (algebraMap R (reesAlgebra I))) v) 0 := by
      apply Polynomial.ringHom_ext
      · intro r
        change z (e (Polynomial.C r)) = _
        rw [show e (Polynomial.C r) = k r from Polynomial.aevalTower_C _ _ _]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change z (MvPolynomial.map (algebraMap R E) r) = _
        have H : (extendedReesPoint a ha).comp (algebraMap R E) =
            a.comp (algebraMap R (reesAlgebra I)) := by
          apply RingHom.ext
          intro x
          change extendedReesPoint a ha (algebraMap R E x) = a (algebraMap R (reesAlgebra I) x)
          rw [← (includeRees I).commutes]
          exact extendedReesPoint_include a ha _
        rw [MvPolynomial.eval₂Hom_map_hom, H]
      · change z (e Polynomial.X) = _
        rw [show e Polynomial.X = MvPolynomial.C (inverseParameter I)
          from Polynomial.aevalTower_X _ _]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        exact (MvPolynomial.eval₂Hom_C _ _ _).trans (extendedReesPoint_parameter a ha)
    have hp := DFunLike.congr_fun heq p
    exact hp.trans (Polynomial.eval₂_at_zero ..)
  have hf (r : R) : f (Polynomial.C r) = L (e (h r)) :=
    Polynomial.aevalTower_C _ _ _
  have hm (x : R) (hx : x ∈ I) :
      f (Polynomial.monomial 1 x) = L
        (MvPolynomial.C (includeRees I
          ⟨Polynomial.monomial 1 x, reesAlgebra.monomial_mem.mpr (by simpa using hx)⟩) +
          e (h x).divX) := by
    have hu : L (e Polynomial.X) * u = 1 := by
      rw [show e Polynomial.X = MvPolynomial.C (inverseParameter I)
        from Polynomial.aevalTower_X _ _]
      change MvPolynomial.map (extendedRees I).val.toRingHom
        (MvPolynomial.C (inverseParameter I)) * u = 1
      rw [MvPolynomial.map_C, ← MvPolynomial.C_mul]
      change MvPolynomial.C (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) = (1 :
        MvPolynomial σ (LaurentPolynomial R))
      rw [← LaurentPolynomial.T_add]
      norm_num [LaurentPolynomial.T_zero]
    have hc : L (e (Polynomial.C (MvPolynomial.C x))) * u =
        L (MvPolynomial.C (includeRees I
          ⟨Polynomial.monomial 1 x, reesAlgebra.monomial_mem.mpr (by simpa using hx)⟩)) := by
      rw [show e (Polynomial.C (MvPolynomial.C x)) = k (MvPolynomial.C x)
        from Polynomial.aevalTower_C _ _ _]
      change MvPolynomial.map (extendedRees I).val.toRingHom
        (MvPolynomial.map (algebraMap R E) (MvPolynomial.C x)) * u =
          MvPolynomial.map (extendedRees I).val.toRingHom (MvPolynomial.C _)
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, ← MvPolynomial.C_mul]
      exact congrArg MvPolynomial.C (Polynomial.toLaurent_C_mul_T 1 x).symm
    conv_lhs =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul, hf,
        show f Polynomial.X = u from Polynomial.aevalTower_X _ _]
    conv_lhs => rw [← Polynomial.divX_mul_X_add (h x)]
    rw [h₀, map_add, map_add, add_mul, hc, map_mul, map_mul, mul_assoc, hu, mul_one,
      add_comm, map_add]
  have hr (p : Polynomial R) (hp : p ∈ reesAlgebra I) : f p ∈ L.range := by
    rw [← adjoin_monomial_eq_reesAlgebra] at hp
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨x, hx, rfl⟩ := hp
      exact hm x hx ▸ L.mem_range_self _
    | algebraMap r => exact hf r ▸ L.mem_range_self _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let lift : reesAlgebra I →ₐ[ℂ] MvPolynomial σ E :=
    (AlgEquiv.ofInjective L hL).symm.toAlgHom.comp
      ((f.comp ((reesAlgebra I).val.restrictScalars ℂ)).codRestrict L.range
        (fun p => hr p.val p.prop))
  have hl (p : reesAlgebra I) : L (lift p) = f p.val :=
    congrArg Subtype.val ((AlgEquiv.ofInjective L hL).apply_symm_apply ⟨_, hr p.val p.prop⟩)
  refine ⟨z.comp lift.toRingHom, ?_, ?_⟩
  · intro r
    have H : lift (algebraMap R (reesAlgebra I) r) = e (h r) := hL ((hl _).trans (hf r))
    change z (lift (algebraMap R (reesAlgebra I) r)) = _
    rw [H, heval, h₀, MvPolynomial.eval₂Hom_C]
    rfl
  · intro x hx
    let m : reesAlgebra I :=
      ⟨Polynomial.monomial 1 x, reesAlgebra.monomial_mem.mpr (by simpa using hx)⟩
    have H : lift m = MvPolynomial.C (includeRees I m) + e (h x).divX :=
      hL ((hl m).trans (hm x hx))
    change z (lift m) = _
    rw [H, map_add, heval, Polynomial.coeff_divX]
    simp only [z, MvPolynomial.eval₂Hom_C, extendedReesPoint_include, m]

variable {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra B C]
  (P : Algebra.Extension.{0} ℂ B)

set_option backward.isDefEq.respectTransparency false in
private lemma normalCotangent_mk (x : P.ker) :
    normalCotangent P (Algebra.Extension.Cotangent.mk x) =
      Algebra.TensorProduct.includeRight (degreeOne P x) := by
  change normalCotangentR P (P.ker.toCotangent x) = _
  exact Ideal.Cotangent.lift_toCotangent _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma translateNormal (iso : P.Ring ≃ₐ[ℂ] MvPolynomial σ ℂ)
    (a : normalAlgebra P →ₐ[B] C) (τ : P.CotangentSpace →ₗ[B] C) :
    ∃ b : normalAlgebra P →ₐ[B] C, ∀ x,
      b (normalCotangent P x) = a (normalCotangent P x) + τ (P.cotangentComplex x) := by
  let : Algebra P.Ring C := ((algebraMap B C).comp (algebraMap P.Ring B)).toAlgebra
  let : IsScalarTower P.Ring B C := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra ℂ C := ((algebraMap B C).comp (algebraMap ℂ B)).toAlgebra
  let : IsScalarTower ℂ B C := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℂ P.Ring C := IsScalarTower.of_algebraMap_eq' (by
    change (algebraMap B C).comp (algebraMap ℂ B) =
      ((algebraMap B C).comp (algebraMap P.Ring B)).comp (algebraMap ℂ P.Ring)
    rw [IsScalarTower.algebraMap_eq ℂ P.Ring B, RingHom.comp_assoc])
  let ar : reesAlgebra P.ker →ₐ[P.Ring] C :=
    (a.restrictScalars P.Ring).comp Algebra.TensorProduct.includeRight
  let δ : Derivation ℂ P.Ring C :=
    ((τ.restrictScalars P.Ring) ∘ₗ
      TensorProduct.mk P.Ring B (Ω[P.Ring⁄ℂ]) 1).compDer (KaehlerDifferential.D ℂ P.Ring)
  let x (i : σ) := iso.symm (MvPolynomial.X i)
  let v (i : σ) := δ (x i)
  let h : P.Ring →ₐ[ℂ] Polynomial (MvPolynomial σ P.Ring) :=
    (MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.C (x i)) +
      Polynomial.C (MvPolynomial.X i) * Polynomial.X).comp iso.toAlgHom
  have hX (i : σ) : h (x i) = Polynomial.C (MvPolynomial.C (x i)) +
      Polynomial.C (MvPolynomial.X i) * Polynomial.X := by
    simp [h, x, MvPolynomial.aeval_X]
  have h₀ (r : P.Ring) : (h r).coeff 0 = MvPolynomial.C r := by
    have he : ((Polynomial.aeval (0 : MvPolynomial σ P.Ring)).restrictScalars ℂ).comp h =
        IsScalarTower.toAlgHom ℂ P.Ring (MvPolynomial σ P.Ring) := by
      apply (AlgHom.cancel_right (f := iso.symm.toAlgHom) iso.symm.surjective).mp
      apply MvPolynomial.algHom_ext
      intro i
      change Polynomial.aeval (0 : MvPolynomial σ P.Ring) (h (x i)) = _
      rw [hX]
      simp [x]
    have H := DFunLike.congr_fun he r
    change Polynomial.aeval (0 : MvPolynomial σ P.Ring) (h r) =
      algebraMap P.Ring (MvPolynomial σ P.Ring) r at H
    rw [MvPolynomial.algebraMap_eq] at H
    simpa only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coe_aeval_eq_eval] using H
  let ev : MvPolynomial σ P.Ring →ₐ[ℂ] C :=
    (MvPolynomial.aeval v).restrictScalars ℂ
  have hevar : ar.toRingHom.comp (algebraMap P.Ring (reesAlgebra P.ker)) =
      algebraMap P.Ring C := RingHom.ext ar.commutes
  let g : P.Ring →ₐ[ℂ] Polynomial C := (Polynomial.mapAlgHom ev).comp h
  have g₀ (r : P.Ring) : (g r).coeff 0 = algebraMap P.Ring C r := by
    change ((h r).map ev.toRingHom).coeff 0 = _
    rw [Polynomial.coeff_map, h₀]
    exact MvPolynomial.aeval_C v r
  let δ' : Derivation ℂ P.Ring C :=
    { toFun := fun r => (g r).coeff 1
      map_add' := fun r s => by simp
      map_smul' := fun c r => by
        change (g (c • r)).coeff 1 = c • (g r).coeff 1
        rw [map_smul, AddMonoidAlgebra.coeff_smul_apply]
      map_one_eq_zero' := by
        change (g 1).coeff 1 = 0
        rw [show g 1 = Polynomial.C (1 : C) from (map_one g).trans Polynomial.C_1.symm,
          Polynomial.coeff_C_succ]
      leibniz' := fun r s => by
        change (g (r * s)).coeff 1 = r • (g s).coeff 1 + s • (g r).coeff 1
        rw [map_mul, Polynomial.mul_coeff_one, g₀, g₀]
        simp only [Algebra.smul_def]
        rw [mul_comm ((g r).coeff 1)] }
  have hδ : δ' = δ := by
    apply Derivation.ext_of_adjoin_eq_top (Set.range x)
    · change Algebra.adjoin ℂ (Set.range ((iso.symm.toAlgHom : _ →ₐ[ℂ] P.Ring) ∘
        MvPolynomial.X)) = ⊤
      rw [Set.range_comp, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
      exact (AlgHom.range_eq_top iso.symm.toAlgHom).mpr iso.symm.surjective
    · rintro _ ⟨i, rfl⟩
      change ((h (x i)).map ev.toRingHom).coeff 1 = v i
      rw [Polynomial.coeff_map, hX]
      simp [Polynomial.coeff_C, ev, MvPolynomial.aeval_X]
  have ha : P.ker ≤ RingHom.ker (ar.toRingHom.comp (algebraMap P.Ring (reesAlgebra P.ker))) := by
    rw [hevar]
    intro r hr
    change algebraMap B C (algebraMap P.Ring B r) = 0
    rw [show algebraMap P.Ring B r = 0 from hr, map_zero]
  obtain ⟨br, hb₀, hb₁⟩ := translateRees ar.toRingHom ha h h₀ v
  let b : reesAlgebra P.ker →ₐ[P.Ring] C :=
    ⟨br, fun r => (hb₀ r).trans (ar.commutes r)⟩
  refine ⟨AlgHom.liftEquiv P.Ring B (reesAlgebra P.ker) C b, ?_⟩
  intro y
  obtain ⟨y, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y
  rw [normalCotangent_mk, Algebra.Extension.cotangentComplex_mk]
  have H : MvPolynomial.eval₂Hom (ar.toRingHom.comp (algebraMap P.Ring (reesAlgebra P.ker))) v
      ((h y.val).coeff 1) = τ (1 ⊗ₜ KaehlerDifferential.D ℂ P.Ring y.val) := by
    rw [hevar]
    have hd := DFunLike.congr_fun hδ y.val
    change ((h y.val).map ev.toRingHom).coeff 1 = _ at hd
    rwa [Polynomial.coeff_map] at hd
  rw [Algebra.TensorProduct.includeRight_apply, AlgHom.liftEquiv_tmul, one_smul, ← H]
  change br (degreeOne P y) =
    ar (degreeOne P y) +
      MvPolynomial.eval₂Hom (ar.toRingHom.comp (algebraMap P.Ring (reesAlgebra P.ker))) v
        ((h y.val).coeff 1)
  exact hb₁ y.val y.prop

set_option backward.isDefEq.respectTransparency false in
private lemma coordinates_apply (F : ConePresentation P) (a : AtlasPoint F C)
    (x : Fin F.negativeRank → B) :
    coordinates F C a x =
      a.map ((Algebra.TensorProduct.includeLeft : normalAlgebra P →ₐ[B] atlasAlgebra F)
        (normalCotangent P (F.negativeMap x))) +
      a.map (Algebra.TensorProduct.includeRight (A := normalAlgebra P)
        (SymmetricAlgebra.ι B _ (excessProjection F (F.differential x)))) := by
  change a.map (atlasHom F (SymmetricAlgebra.ι B _ x)) = _
  simp [atlasHom]

end Helpers

variable {B : Type} [CommRing B] [Algebra ℂ B]
  (P : Algebra.Extension.{0} ℂ B) (F : ConePresentation P)

/-- Every actual degree-zero dual translation preserves the concrete atlas
image, giving its affine quotient-cone presentation. It needs only a polynomial ambient
ring in some, possibly infinite, set of variables, the finite case being a special case;
neither Noetherianity of $B$ nor the obstruction-theory condition on the presentation is
used. -/
public theorem cone_translation_stability
    (_polynomial : ∃ σ : Type, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial σ ℂ))
    (C : Type) [CommRing C] [Algebra B C]
    (a : AtlasPoint F C) (t : (Fin F.zeroRank → B) →ₗ[B] C) :
    ∃ b : AtlasPoint F C, coordinates F C b = coordinates F C a + t ∘ₗ F.differential
    := by
  obtain ⟨σ, ⟨iso⟩⟩ := _polynomial
  let aN := a.map.comp Algebra.TensorProduct.includeLeft
  let aE := a.map.comp Algebra.TensorProduct.includeRight
  obtain ⟨bN, hN⟩ := translateNormal P iso aN (t ∘ₗ F.splitting)
  let bE : SymmetricAlgebra B (LinearMap.ker F.zeroMap) →ₐ[B] C :=
    SymmetricAlgebra.lift (aE.toLinearMap ∘ₗ SymmetricAlgebra.ι B _ +
      t ∘ₗ (LinearMap.ker F.zeroMap).subtype)
  let b : AtlasPoint F C :=
    ⟨Algebra.TensorProduct.lift bN bE (fun _ _ => Commute.all _ _)⟩
  refine ⟨b, LinearMap.ext fun x => ?_⟩
  rw [coordinates_apply P F b, LinearMap.add_apply, LinearMap.comp_apply,
    coordinates_apply P F a]
  change
    b.map ((Algebra.TensorProduct.includeLeft : normalAlgebra P →ₐ[B] atlasAlgebra F)
      (normalCotangent P (F.negativeMap x))) +
      b.map (Algebra.TensorProduct.includeRight (A := normalAlgebra P) (SymmetricAlgebra.ι B _
        (excessProjection F (F.differential x)))) =
    aN (normalCotangent P (F.negativeMap x)) +
      aE (SymmetricAlgebra.ι B _ (excessProjection F (F.differential x))) + t (F.differential x)
  have hc : P.cotangentComplex (F.negativeMap x) = F.zeroMap (F.differential x) :=
    LinearMap.congr_fun F.comm x
  simp only [b, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, hN, hc, LinearMap.comp_apply,
    bE, SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply]
  change _ + t (F.splitting (F.zeroMap (F.differential x))) +
      (_ + t (F.differential x - F.splitting (F.zeroMap (F.differential x)))) = _
  rw [map_sub]
  abel

end WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted
