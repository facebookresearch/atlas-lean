/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MetrizedLineDualFibre
import MathlibExt.AlgebraicGeometry.NativeTensorComparisons

/-!
# Evaluation of the dual unit on `Spec ℝ`

With multiplication as the pairing of the structure sheaf with itself, `lineDualFibre`
evaluates the two unit sections to `1` at the real point.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries LineBundleTaskContracts MetrizedLineOperationModels
open NativeTensorComparisons ValuedLineFibres
open WantedExt.AlgebraicGeometry.MetrizedLineOperations
open scoped TensorProduct

noncomputable section

private abbrev S := Spec (.of ℝ)
private abbrev X : Over S := Over.mk (𝟙 S)
private abbrev O := structureModule S
private abbrev x : S := Classical.choice inferInstance

private def point : Point ℝ X where
  schemePoint := x
  absoluteValue := AbsoluteValue.abs.comp (Scheme.Spec.residueFieldIsoOfField x).hom.hom.injective
  extends_norm a := by
    let e := Scheme.Spec.residueFieldIsoOfField x
    change |e.hom (BerkovichAnalytification.scalarMap ℝ X x a)| = ‖a‖
    rw [Real.norm_eq_abs]
    apply congrArg abs
    refine Eq.trans ?_ (e.inv_hom_id_apply a)
    apply congrArg (fun z ↦ e.hom z)
    simp [BerkovichAnalytification.scalarMap, X, e, Scheme.Spec.residueFieldIsoOfField_inv]

private abbrev adj := moduleAdjunction S
private abbrev P := (forgetModules S).obj O

-- Sheafify the sectionwise multiplication, using the presheaf left unitor.
private def mult : CurvePositivity.moduleTensor S O O ⟶ O :=
  (adj.homEquiv (P ⊗ P) O).symm (λ_ P).hom

private def selfDual : DualLine ℝ X O where
  line := O
  isLine := isLineBundle_structureModule S
  evaluation := mult
  universal T := by
    let Q := (forgetModules S).obj T
    let forgetEquiv :=
      (SheafOfModules.fullyFaithfulForget S.ringCatSheaf).homEquiv (X := T) (Y := O)
    let E := (forgetEquiv.trans ((λ_ Q).symm.homCongr (Iso.refl P))).trans
      (adj.homEquiv (P ⊗ Q) O).symm
    suffices h : (fun f : T ⟶ O ↦ tensorMap (𝟙 O) f ≫ mult) = E.toFun from h ▸ E.bijective
    funext f
    apply (adj.homEquiv _ _).injective
    rw [tensorMap_eq, (forgetModules S).map_id, id_tensorHom]
    let g := (forgetModules S).map f
    refine (adj.homEquiv_naturality_left (P ◁ g) mult).trans ?_
    refine (congrArg ((P ◁ g) ≫ ·) ((adj.homEquiv (P ⊗ P) O).apply_symm_apply _)).trans ?_
    refine (leftUnitor_naturality g).trans ?_
    refine Eq.trans ?_ ((adj.homEquiv (P ⊗ Q) O).apply_symm_apply _).symm
    exact (Category.comp_id _).symm

private abbrev oneSection : Γ(O, ⊤) := (1 : Γ(S, ⊤))

-- Both inputs are the actual section 1, not formal vectors in an unspecified dual pair.
example : (lineDualFibre ℝ X O (isLineBundle_structureModule S) selfDual).map point
    (evaluateSection ℝ X O oneSection point trivial)
    (evaluateSection ℝ X O oneSection point trivial) = 1 := by
  refine ((lineDualFibre ℝ X O (isLineBundle_structureModule S) selfDual).evaluation
    ⊤ oneSection oneSection point trivial).trans ?_
  have h := congrArg (fun q : P ⊗ P ⟶ P ↦ q.app' (op (⊤ : S.Opens))
    (oneSection ⊗ₜ[Γ(S, ⊤)] oneSection)) ((adj.homEquiv (P ⊗ P) O).apply_symm_apply (λ_ P).hom)
  have hmul : mult.app ⊤ (MetrizedFibrePowerModels.tensorSectionAt O O ⊤ oneSection oneSection) =
      oneSection := h.trans (mul_one (1 : Γ(S, ⊤)))
  let v := (completionUnit ℝ X point).comp (S.Γevaluation x).hom
  exact (congrArg v hmul).trans v.map_one
