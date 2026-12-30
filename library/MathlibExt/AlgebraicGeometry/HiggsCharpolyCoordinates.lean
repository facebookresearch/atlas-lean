/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsLocalPowerFrames
import MathlibExt.AlgebraicGeometry.VectorBundleTrace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Localization.Module

/-!
# Comparing twisted characteristic coefficients

On a principal open of an affine frame we can use the restricted bundle basis.
On a common principal open, a change of line generator scales the untwisted
endomorphism in the opposite direction to the generator. The principal minor
formula measures this effect without any reducedness assumption.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.BundleTrace (basic_restriction)

namespace MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies.AffineTwistedFrame

universe u

variable {X : Scheme.{u}} {L : X.Modules} {r : ℕ} {E : TwistedBundle X L r}
  {U V W : X.Opens}

/-- The coefficient of degree `r - i` (natural subtraction) in the framed
characteristic polynomial times `(-1) ^ i` and the `i`th power of the line generator.
The characteristic section uses this formula only for `i ≤ r`. -/
@[expose] public def localCoefficient (F : AffineTwistedFrame E U) (i : ℕ) :
    Γ(power L i, U) :=
  ((-1 : Γ(X, U)) ^ i * (framedCharpoly E F).coeff (r - i)) • localPower L U (F.lineBasis ()) i

private lemma exists_restricted_end (F : AffineTwistedFrame E U) (j : W ⟶ U)
    (f : Γ(X, U)) (hf : X.basicOpen f = W) :
    ∃ (b : Basis (Fin r) Γ(X, W) Γ(E.module, W)) (a : Module.End Γ(X, W) Γ(E.module, W)),
      (∀ x, localTensor E.module L W (a x) (L.presheaf.map j.op (F.lineBasis ())) =
        (E.field.val.app (op W)).hom x) ∧
      (LinearMap.toMatrix b b a).charpoly =
        (framedCharpoly E F).map (X.presheaf.map j.op).hom := by
  subst W
  let D := X.basicOpen f
  let R := Γ(X, U)
  let S := Γ(X, D)
  let : Module R Γ(E.module, D) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ(E.module, D) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsLocalization.Away f S := F.affine.isLocalization_basicOpen f
  let ρ : Γ(E.module, U) →ₗ[R] Γ(E.module, D) := (E.module.val.map j.op).hom
  have : IsLocalizedModule.Away f ρ := basic_restriction E.bundle F.affine f
  let b := F.basis.ofIsLocalizedModule S (.powers f) ρ
  have hb (k) : b k = E.module.presheaf.map j.op (F.basis k) :=
    F.basis.ofIsLocalizedModule_apply S _ ρ k
  let A := LinearMap.toMatrix F.basis F.basis (framedEnd E F)
  let a := Matrix.toLin b b (A.map (X.presheaf.map j.op).hom)
  refine ⟨b, a, ?_, ?charpoly⟩
  case charpoly =>
    unfold a
    rw [LinearMap.toMatrix_toLin, Matrix.charpoly_map]
    rfl
  let t := L.presheaf.map j.op (F.lineBasis ())
  suffices (tensorWith E.module t).comp a = (E.field.val.app (op D)).hom from
    LinearMap.congr_fun this
  apply b.ext
  intro k
  have ha : a (b k) = E.module.presheaf.map j.op (framedEnd E F (F.basis k)) := by
    unfold a
    rw [Matrix.toLin_self]
    conv_rhs => rw [← F.basis.sum_repr (framedEnd E F (F.basis k))]
    simp only [map_sum, Scheme.Modules.map_smul, hb, Matrix.map_apply, A,
      LinearMap.toMatrix_apply]
  have field (x : Γ(E.module, U)) :
      localTensor E.module L U (framedEnd E F x) (F.lineBasis ()) =
        (E.field.val.app (op U)).hom x := by
    apply F.untwist.injective
    exact F.untwist_normalization _
  rw [LinearMap.comp_apply, ha, hb]
  change localTensor E.module L D _ (L.presheaf.map j.op (F.lineBasis ())) = _
  erw [← map_localTensor, field]
  exact (PresheafOfModules.naturality_apply E.field.val j.op (F.basis k)).symm

private lemma charpoly_smul_coeff {R : Type*} [CommRing R] (A : Matrix (Fin r) (Fin r) R)
    (c : R) (i : ℕ) (hi : i ≤ r) :
    (c • A).charpoly.coeff (r - i) = c ^ i * A.charpoly.coeff (r - i) := by
  have h : i ≤ Fintype.card (Fin r) := by simpa
  have h₁ := (c • A).charpoly_coeff_eq_sum_minors i h
  have h₂ := A.charpoly_coeff_eq_sum_minors i h
  rw [Fintype.card_fin] at h₁ h₂
  rw [h₁, h₂, mul_left_comm (c ^ i), Finset.mul_sum (a := c ^ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.det_smul, Fintype.card_coe,
    (Finset.mem_powersetCard.mp hs).2]

private lemma agree_on_basicOpen (F : AffineTwistedFrame E U) (G : AffineTwistedFrame E V)
    (ht : Scheme.Modules.IsFrameOn (F.lineBasis ()) U) (i : ℕ) (hi : i ≤ r)
    (j : W ⟶ U) (k : W ⟶ V) (f : Γ(X, U)) (g : Γ(X, V))
    (hf : X.basicOpen f = W) (hg : X.basicOpen g = W) :
    (power L i).presheaf.map j.op (F.localCoefficient i) =
      (power L i).presheaf.map k.op (G.localCoefficient i) := by
  obtain ⟨b, a, ha, pa⟩ := F.exists_restricted_end j f hf
  obtain ⟨d, q, hq, pq⟩ := G.exists_restricted_end k g hg
  obtain ⟨c, hc⟩ := (ht j.le j.le).2 (L.presheaf.map k.op (G.lineBasis ()))
  change c • L.presheaf.map j.op (F.lineBasis ()) = _ at hc
  have eq : a = c • q := by
    apply LinearMap.ext
    intro x
    apply (tensorWith_bijective E.module ((ht.map j).mono j.le)).1
    change localTensor _ _ _ (a x) _ = localTensor _ _ _ (c • q x) _
    rw [ha, ← localTensor_smul_right, hc, hq]
  have cp : (X.presheaf.map j.op).hom ((framedCharpoly E F).coeff (r - i)) =
      c ^ i * (X.presheaf.map k.op).hom ((framedCharpoly E G).coeff (r - i)) := by
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← pa, ← pq, eq, map_smul,
      charpoly_smul_coeff _ _ i hi, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  unfold localCoefficient
  rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, map_localPower, map_localPower,
    ← hc, localPower_smul, smul_smul]
  congr 1
  change (X.presheaf.map j.op).hom _ = (X.presheaf.map k.op).hom _ * _
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, cp]
  ac_rfl

/-- On an intersection of two affine twisted frames for the same rank-`r` twisted
bundle, the local sections of degree `i ≤ r` agree if the first line generator is
a frame on its domain. The second frame is arbitrary. -/
public theorem localCoefficient_compatible (F : AffineTwistedFrame E U)
    (G : AffineTwistedFrame E V) (ht : Scheme.Modules.IsFrameOn (F.lineBasis ()) U)
    (i : ℕ) (hi : i ≤ r) :
    (power L i).presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (F.localCoefficient i) =
      (power L i).presheaf.map (homOfLE inf_le_right).op (G.localCoefficient i) := by
  apply (power L i).isSheaf.section_ext
  intro x hx
  obtain ⟨f, g, e, hx'⟩ := exists_basicOpen_le_affine_inter F.affine G.affine x hx
  have hu := X.basicOpen_le f
  have hv : X.basicOpen f ≤ V := e.le.trans (X.basicOpen_le g)
  refine ⟨X.basicOpen f, le_inf hu hv, hx', ?_⟩
  rw [← comp_apply, ← comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  exact F.agree_on_basicOpen G ht i hi (homOfLE hu) (homOfLE hv) f g rfl e.symm

end MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies.AffineTwistedFrame
