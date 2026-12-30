/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Wedge of holomorphic one-forms

On a complex manifold modelled on $ℂ^n$, with the section calculus and sheaf conditions for
holomorphic functions and forms and the additive sheafification hypotheses, the morphism
$Ω^1 ⊗ Ω^1 → Ω^2$ sends a pure tensor $α ⊗ β$ to the form with value
$α(u)β(v) - α(v)β(u)$ on tangent vectors $u,v$ at each point.
-/

open CategoryTheory Opposite TopologicalSpace ContinuousAlternatingMap
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels
open scoped Manifold ContDiff TensorProduct

noncomputable section

private def covectorWedge (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E [⋀^Fin 1]→L[ℂ] ℂ) →L[ℂ] (E [⋀^Fin 1]→L[ℂ] ℂ) →L[ℂ] (E [⋀^Fin 2]→L[ℂ] ℂ) :=
  let L := (ofSubsingletonLIE (𝕜 := ℂ) (E := E) (F := ℂ) (0 : Fin 1)).symm
  let A := alternatizeUncurryFinCLM (n := 1) ℂ E ℂ
  ContinuousLinearMap.compL ℂ _ _ _ A ∘L
    ContinuousLinearMap.smulRightL ℂ E (E [⋀^Fin 1]→L[ℂ] ℂ) ∘L L.toContinuousLinearEquiv

private lemma covectorWedge_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α β : E [⋀^Fin 1]→L[ℂ] ℂ) (v : Fin 2 → E) :
    covectorWedge E α β v = α ![v 0] * β ![v 1] - α ![v 1] * β ![v 0] := by
  have single (w : Fin 1 → E) : w = ![w 0] := by ext i; fin_cases i; rfl
  let L := (ofSubsingletonLIE (𝕜 := ℂ) (E := E) (F := ℂ) (0 : Fin 1)).symm α
  change alternatizeUncurryFin (L.smulRight β) v = _
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    sub_eq_add_neg]
  rw [single (Fin.removeNth 0 v), single (Fin.removeNth 1 v)]
  have h (x : E) : L x = α ![x] := congrArg α (single (fun _ => x))
  rw [h, h]
  rfl

private lemma covectorWedge_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α β : E [⋀^Fin 1]→L[ℂ] ℂ) (g : E →L[ℂ] E) :
    (covectorWedge E α β).compContinuousLinearMap g =
      covectorWedge E (α.compContinuousLinearMap g) (β.compContinuousLinearMap g) := by
  have single (y : E) : g ∘ ![y] = ![g y] := by ext i; fin_cases i; rfl
  ext v
  simp only [compContinuousLinearMap_apply, covectorWedge_apply, Function.comp_apply, single]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)]

private def wedgeSection {U : Opens M} (α β : holomorphicFormModule (n := n) U 1) :
    holomorphicFormModule (n := n) U 2 := by
  refine ⟨fun x => covectorWedge (Coordinates n) (α.val x) (β.val x), ?_⟩
  intro a
  apply (((covectorWedge (Coordinates n)).contDiff.comp_contDiffOn
    (α.property a)).clm_apply (β.property a)).congr
  intro z hz
  simp only [Function.comp_apply, chartForm, dite_eq_left hz]
  exact covectorWedge_comp (E := Coordinates n) _ _ _

private def wedgeBilinear (U : Opens M) :
    holomorphicFormModule (n := n) U 1 →ₗ[HolomorphicScalars (n := n) U]
      holomorphicFormModule (n := n) U 1 →ₗ[HolomorphicScalars (n := n) U]
        holomorphicFormModule (n := n) U 2 :=
  LinearMap.mk₂ _ wedgeSection
    (fun α γ β => Subtype.ext <| funext fun x =>
      DFunLike.congr_fun (map_add (covectorWedge (Coordinates n)) (α.val x) (γ.val x)) (β.val x))
    (fun f α β => Subtype.ext <| funext fun x =>
      DFunLike.congr_fun (map_smul (covectorWedge (Coordinates n)) (f.val x) (α.val x)) (β.val x))
    (fun α β γ => Subtype.ext <| funext fun x =>
      map_add (covectorWedge (Coordinates n) (α.val x)) (β.val x) (γ.val x))
    (fun f α β => Subtype.ext <| funext fun x =>
      map_smul (covectorWedge (Coordinates n) (α.val x)) (f.val x) (β.val x))

variable [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

set_option backward.isDefEq.respectTransparency false in
private def wedgePresheaf :
    holomorphicPresheafTensor (holomorphicOmega (n := n) (M := M) 1)
      (holomorphicOmega (n := n) (M := M) 1) ⟶ (holomorphicOmega (n := n) (M := M) 2).val where
  app U := ModuleCat.ofHom (TensorProduct.lift (wedgeBilinear (n := n) U.unop))
  naturality _ := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual tangent-covector wedge induces the normalized native Omega1 tensor Omega1 map. -/
public def native_holomorphic_cotangent_wedge : CotangentWedgeSource (n := n) (M := M) := by
  let Ω := holomorphicOmega (n := n) (M := M)
  let P := holomorphicPresheafTensor (Ω 1) (Ω 1)
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (holomorphicStructureRing (n := n) (M := M)).obj)
  let e := adj.homEquiv P (Ω 2)
  let w := wedgePresheaf (n := n) (M := M)
  refine ⟨e.symm w, ?_⟩
  intro U α β x u v
  have h : ((e.symm w).val.app (op U)).hom (holomorphicTensorSection (Ω 1) (Ω 1) U α β) =
      wedgeSection α β :=
    congrArg (fun f : P ⟶ (Ω 2).val => (f.app (op U)).hom
      (α ⊗ₜ[HolomorphicScalars (n := n) U] β)) (e.apply_symm_apply w)
  exact (congrArg (fun s : holomorphicFormModule (n := n) U 2 => s.val x ![u, v]) h).trans
    (covectorWedge_apply (E := Coordinates n) (α.val x) (β.val x) ![u, v])
