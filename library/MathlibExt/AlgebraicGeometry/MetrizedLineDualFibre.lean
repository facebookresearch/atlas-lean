/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import MathlibExt.AlgebraicGeometry.AlgebraicLineDual
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.SheafTensorSections
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The completed fibre of a dual line

Let `L` be a line bundle on a scheme over a normed field, and let `D` be any dual representing
pairings with `L`. At each valued point, `lineDualFibre` identifies the completed fibre of `D`
with the linear dual of the completed fibre of `L` over the completed residue field. On the
values of two local sections, the functional returns the value of their sheaf pairing.

## References

* [X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*
  (arXiv:2105.13587v9, §§2.1–2.2)][yuanZhangAdelicV9] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries MetrizedLineOperationModels ValuedLineFibres MetrizedFibrePowerModels
open Scheme.Modules
open TensorProduct

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L : X.left.Modules}

private local instance localAlgebra (p : Point K X) :
    Algebra (X.left.presheaf.stalk p.schemePoint) (CompletedResidue K X p) :=
  completedLocalAlgebra K X p

private local instance fibreModule (p : Point K X) :
    Module (CompletedResidue K X p) (Fibre K X L p) :=
  TensorProduct.leftModule (R := X.left.presheaf.stalk p.schemePoint)
    (M := CompletedResidue K X p) (N := moduleStalk K X L p)

private def stalkFrame {U : X.left.Opens} {e : Γ(L, U)} (he : IsFrameOn e U)
    (p : Point K X) (hp : p.schemePoint ∈ U) :
    X.left.presheaf.stalk p.schemePoint ≃ₗ[X.left.presheaf.stalk p.schemePoint]
      moduleStalk K X L p :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (L.presheaf.germ U p.schemePoint hp e))
    ((Function.bijective_iff_existsUnique _).2 <|
      existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq L e
        (fun _ h ↦ he.existsUnique h h) hp)

private def fibreFrame {U : X.left.Opens} {e : Γ(L, U)} (he : IsFrameOn e U)
    (p : Point K X) (hp : p.schemePoint ∈ U) : CompletedResidue K X p ≃ₗ[CompletedResidue K X p]
      Fibre K X L p :=
  (AlgebraTensorModule.rid _ (CompletedResidue K X p) _).symm ≪≫ₗ
    LinearEquiv.baseChange _ _ _ _ (stalkFrame he p hp)

private theorem fibreFrame_one {U : X.left.Opens} {e : Γ(L, U)} (he : IsFrameOn e U)
    (p : Point K X) (hp : p.schemePoint ∈ U) :
    fibreFrame he p hp 1 = evaluateSection K X L e p hp := by
  exact congrArg (fun z : moduleStalk K X L p ↦ (1 : CompletedResidue K X p) ⊗ₜ[_] z)
    (one_smul (X.left.presheaf.stalk p.schemePoint) (L.presheaf.germ U p.schemePoint hp e))

private abbrev res {U W : X.left.Opens} (h : W ≤ U) (s : Γ(L, U)) : Γ(L, W) :=
  L.presheaf.map (homOfLE h).op s

private def value {U : X.left.Opens} (p : Point K X) (hp : p.schemePoint ∈ U) :
    Γ(X.left, U) →+* CompletedResidue K X p :=
  (completionUnit K X p).comp (X.left.evaluation U p.schemePoint hp).hom

private theorem eval_res {U W : X.left.Opens} (i : W ≤ U) (s : Γ(L, U))
    (p : Point K X) (hp : p.schemePoint ∈ W) :
    evaluateSection K X L (res i s) p hp = evaluateSection K X L s p (i hp) :=
  congrArg (fun z : moduleStalk K X L p ↦ (1 : CompletedResidue K X p) ⊗ₜ[_] z)
    (L.presheaf.germ_res_apply (homOfLE i) p.schemePoint hp s)

private theorem value_res {U W : X.left.Opens} (i : W ≤ U) (a : Γ(X.left, U))
    (p : Point K X) (hp : p.schemePoint ∈ W) :
    value p hp (X.left.presheaf.map (homOfLE i).op a) = value p (i hp) a :=
  congrArg (localScalarMap K X p) (X.left.presheaf.germ_res_apply (homOfLE i) p.schemePoint hp a)

private theorem fibreFrame_coord {U V W : X.left.Opens} {e : Γ(L, V)} (he : IsFrameOn e V)
    (s : Γ(L, U)) (i : W ≤ U) (j : W ≤ V) (a : Γ(X.left, W)) (ha : res i s = a • res j e)
    (p : Point K X) (hW : p.schemePoint ∈ W) :
    evaluateSection K X L s p (i hW) = fibreFrame he p (j hW) (value p hW a) := by
  calc
    _ = evaluateSection K X L (res i s) p hW := (eval_res i s p hW).symm
    _ = value p hW a • evaluateSection K X L (res j e) p hW := by
      rw [ha]; exact evaluateSection_smul K X L a _ p hW
    _ = value p hW a • fibreFrame he p (j hW) 1 :=
      congrArg (value p hW a • ·) ((eval_res j e p hW).trans (fibreFrame_one he p _).symm)
    _ = _ := ((fibreFrame he p _).map_smul (value p hW a) 1).symm.trans
      (congrArg (fibreFrame he p _) (mul_one _))

private def pair (D : DualLine K X L) {U : X.left.Opens} (s : Γ(L, U)) (t : Γ(D.line, U)) :
    Γ(X.left, U) := D.evaluation.app U (tensorSectionAt L D.line U s t)

private theorem pair_res (D : DualLine K X L) {U W : X.left.Opens} (i : W ≤ U)
    (s : Γ(L, U)) (t : Γ(D.line, U)) :
    X.left.presheaf.map (homOfLE i).op (pair D s t) = pair D (res i s) (res i t) :=
  (NatTrans.naturality_apply D.evaluation.mapPresheaf (homOfLE i).op _).symm.trans
    (congrArg (D.evaluation.app W) (SheafTensorSections.tensorSection_restriction
      X.left L D.line U W i s t))

private theorem pair_smul (D : DualLine K X L) {U : X.left.Opens} (s : Γ(L, U))
    (t : Γ(D.line, U)) (a b : Γ(X.left, U)) : pair D (a • s) (b • t) = a * b * pair D s t := by
  let ev (z : Γ(CurvePositivity.moduleTensor X.left L D.line, U)) : Γ(X.left, U) :=
    D.evaluation.app U z
  let tensor := SheafTensorSections.tensorSection X.left L D.line U
  calc
    _ = ev (a • tensor s (b • t)) := congrArg ev
      (SheafTensorSections.tensorSection_smul_left X.left L D.line U a s (b • t))
    _ = a * ev (tensor s (b • t)) := D.evaluation.app_smul a _
    _ = a * ev (b • tensor s t) := congrArg (fun z ↦ a * ev z)
      (SheafTensorSections.tensorSection_smul_right X.left L D.line U b s t)
    _ = a * (b * pair D s t) := congrArg (a * ·) (D.evaluation.app_smul b _)
    _ = _ := (mul_assoc _ _ _).symm

private def framePairing {H V W : Type*} [CommSemiring H] [AddCommMonoid V] [Module H V]
    [AddCommMonoid W] [Module H W] (e : H ≃ₗ[H] V) (f : H ≃ₗ[H] W) : W ≃ₗ[H] Module.Dual H V :=
  f.symm ≪≫ₗ (LinearMap.ringLmapEquivSelf H H H).symm ≪≫ₗ e.arrowCongr (LinearEquiv.refl H H)

private theorem framePairing_apply {H V W : Type*} [CommSemiring H] [AddCommMonoid V] [Module H V]
    [AddCommMonoid W] [Module H W] (e : H ≃ₗ[H] V) (f : H ≃ₗ[H] W) (a b : H) :
    framePairing e f (f b) (e a) = a * b := by
  change e.symm (e a) * f.symm (f b) = _
  rw [e.symm_apply_apply, f.symm_apply_apply]

private theorem exists_pairing (hL : IsLineBundle L) (D : DualLine K X L) (p : Point K X) :
    ∃ F : Fibre K X D.line p ≃ₗ[CompletedResidue K X p] Module.Dual (CompletedResidue K X p)
      (Fibre K X L p), ∀ (U : X.left.Opens) (s : Γ(L, U)) (t : Γ(D.line, U))
        (hp : p.schemePoint ∈ U), F (evaluateSection K X D.line t p hp)
          (evaluateSection K X L s p hp) = value p hp (pair D s t) := by
  obtain ⟨V, hV, ⟨triv⟩⟩ := hL p.schemePoint
  obtain ⟨e, he⟩ := exists_isFrameOn_of_pullback_iso_unit V triv
  obtain ⟨f, hf, hef⟩ := exists_normalized_dualFrame D he
  let E := fibreFrame he p hV
  let F := fibreFrame hf p hV
  refine ⟨framePairing E F, fun U s t hU ↦ ?_⟩
  let W := U ⊓ V
  have hW : p.schemePoint ∈ W := ⟨hU, hV⟩
  have i : W ≤ U := inf_le_left
  have j : W ≤ V := inf_le_right
  obtain ⟨a, ha⟩ := (he j j).surjective (res i s)
  obtain ⟨b, hb⟩ := (hf j j).surjective (res i t)
  have hpair : pair D (res j e) (res j f) = 1 :=
    (pair_res D j e f).symm.trans ((congrArg (X.left.presheaf.map (homOfLE j).op) hef).trans
      (map_one _))
  have hab : X.left.presheaf.map (homOfLE i).op (pair D s t) = a * b := by
    rw [pair_res, ← ha, ← hb]
    exact (pair_smul D _ _ a b).trans ((congrArg (a * b * ·) hpair).trans (mul_one _))
  calc
    _ = framePairing E F (F (value p hW b)) (E (value p hW a)) :=
      congrArg₂ (fun u v ↦ framePairing E F u v) (fibreFrame_coord hf t i j b hb.symm p hW)
        (fibreFrame_coord he s i j a ha.symm p hW)
    _ = value p hW a * value p hW b := framePairing_apply E F _ _
    _ = value p hW (X.left.presheaf.map (homOfLE i).op (pair D s t)) :=
      ((value p hW).map_mul a b).symm.trans (congrArg (value p hW) hab.symm)
    _ = _ := value_res i _ p hW

variable (K X L)

/-- Native dual fibre functionals of an invertible sheaf agree with actual
section-pair evaluation. -/
public def lineDualFibre (hL : IsLineBundle L) (D : DualLine K X L) : DualFibre K X L D :=
  Classical.choice <| show Nonempty (DualFibre K X L D) by
    exact ⟨{ map := fun p ↦ (exists_pairing hL D p).choose
             evaluation := fun U s t p hp ↦ (exists_pairing hL D p).choose_spec U s t hp }⟩

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
