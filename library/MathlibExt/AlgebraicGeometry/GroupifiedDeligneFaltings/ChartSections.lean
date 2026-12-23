/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ProductComparison

/-!
# Testing a comparison of fractional lines on homogeneous sections

For two realizations in a Deligne–Faltings chart with equal numerator and denominator labels, a
morphism is normalized if its cleared values agree on generating local sections. On such
sections, the unit-labelled line acts through its trivialization.
-/

@[expose] public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories Scheme.Modules
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P} {U : X.Opens}
variable {v w : Groupification P}

/-- Equality of labelled cleared values on generators recognizes a normalized comparison. -/
lemma Tracks.by_sections {r : Rep v} {s : Rep w} (H : Realization D r) (K : Realization D s)
    (hn : r.num = s.num) (hd : r.den = s.den) (f : H.line ⟶ K.line)
    (l : Probes H.line) (d : Probes (D.module r.den))
    (h : ∀ (U : X.Opens) (x : l.args U) (b : d.args U),
      tag (K.act (f.app U (l.readout x)) (transport D hd (d.readout b))) = tag (H.act (l.readout
        x) (d.readout b))) : Tracks H K f := by
  apply Tracks.of_labels H K hn hd f
  apply (l.pair d).detect
  rintro U ⟨x, b⟩
  have q := h U x b
  have q' := tag_injective (q.trans (tag_transport hn _).symm)
  erw [Probes.pair_readout, Hom.comp_app, ConcreteCategory.comp_apply, Hom.comp_app,
    ConcreteCategory.comp_apply, tensorMap_elem]
  exact q'

/-- A product of generating local sections is a generating family for the product label. -/
def productProbe {a b : P} (l : Probes (D.module a)) (d : Probes (D.module b)) :=
  (l.pair d).post (D.multiplication a b)

/-- A product probe reads out the chart product of its two values. -/
lemma productProbe_readout {a b : P} (l : Probes (D.module a)) (d : Probes (D.module b))
    (x : l.args U) (y : d.args U) : (productProbe l d).readout (U := U) (x, y) = mulElem D
      (l.readout x) (d.readout y) :=
  congrArg ((D.multiplication a b).hom.app U) (Probes.pair_readout l d x y)

/-- The pure tensor of local sections is linear in its first input. -/
lemma tensorElem_smul_left {B M : X.Modules} (r : Γ(X, U)) (x : Γ(B, U)) (y : Γ(M, U)) :
    localTensor _ _ _ (r • x) y = r • localTensor _ _ _ x y := by
  let i := ((moduleAdjunction X).unit.app (B.val ⊗ M.val)).app' (op U)
  exact (congrArg i (TensorProduct.smul_tmul' (R := Γ(X, U)) r x y).symm).trans (i.hom.map_smul _ _)

/-- Clearing a local fraction section commutes with scalar multiplication. -/
lemma Realization.act_smul {r : Rep v} (H : Realization D r) (a : Γ(X, U)) (x : Γ(H.line, U))
    (b : Γ(D.module r.den, U)) : H.act (a • x) b = a • H.act x b :=
  (congrArg (H.clear.hom.app U) (tensorElem_smul_left a x b)).trans (H.clear.hom.app_smul _ _)

/-- The native left unitor sends a pure scalar tensor to the scalar multiple. -/
lemma leftUnit_elem {L : X.Modules} (a : Γ(X, U)) (x : Γ(L, U)) :
    (tensorLeftUnit X L).hom.app U (localTensor (structureModule X) _ _ a x) = a • x := by
  let c := SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property L
  refine (congrArg (c.hom.val.app (op U)) (unit_naturality_apply X (λ_ L.val).hom (op U)
    (a ⊗ₜ[Γ(X, U)] x))).trans ?_
  exact congrArg (fun f : L.val ⟶ L.val ↦ f.app' (op U) (a • x)) ((moduleAdjunction
    X).right_triangle_components L)

/-- The native right unitor sends a pure tensor with a scalar factor to the scalar multiple. -/
lemma rightUnit_elem {L : X.Modules} (x : Γ(L, U)) (a : Γ(X, U)) :
    (tensorRightUnit X L).hom.app U (localTensor _ (structureModule X) _ x a) = a • x := by
  let c := SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property L
  refine (congrArg (c.hom.val.app (op U)) (unit_naturality_apply X (ρ_ L.val).hom (op U)
    (x ⊗ₜ[Γ(X, U)] a))).trans ?_
  exact congrArg (fun f : L.val ⟶ L.val ↦ f.app' (op U) (a • x)) ((moduleAdjunction
    X).right_triangle_components L)

/-- The scalar corresponding to a section of the unit-labelled line. -/
def unitValue (D : DeligneFaltingsChart X P) (e : Γ(D.module 1, U)) : Γ(X, U) := D.unit.hom.app U e

/-- Multiplication by a unit-labelled section acts by its image in the structure sheaf. -/
lemma tag_one_action {p : P} (e : Γ(D.module 1, U)) (x : Γ(D.module p, U)) :
    tag e * tag x = tag (unitValue D e • x) := by
  have h := congrArg (fun m : moduleTensor X (D.module 1) (D.module p) ⟶ D.module p ↦
    m.app U (localTensor _ _ _ e x)) (D.left_unit p)
  have h' : transport D (one_mul p) (mulElem D e x) = unitValue D e • x :=
    h.trans ((congrArg ((tensorLeftUnit X (D.module p)).hom.app U) (tensorMap_elem D.unit.hom
      (𝟙 _) e x)).trans
      (leftUnit_elem _ x))
  exact (tag_transport (one_mul p) _).symm.trans (congrArg tag h')

/-- Clearing a positive realization multiplies the two tagged sections. -/
lemma tag_pos_act (a : P) (x : Γ(D.module a, U)) (b : Γ(D.module 1, U)) :
    tag ((posReal D a).act x b) = tag x * tag b := tag_push (mul_one a) x b

end FractionDescent
end
