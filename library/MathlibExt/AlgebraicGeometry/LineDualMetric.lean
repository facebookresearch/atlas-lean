/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The dual metric on a metrized line

`lineDualMetric` computes the dual norm by evaluation on any nonzero fibre vector.
In a local frame this is the quotient of a regular evaluation by the norm of the frame.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open scoped TensorProduct

noncomputable section

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L : X.left.Modules}
  {D : DualLine K X L} (F : DualFibre K X L D) (N : MetrizedLine K X L)

-- Base change sends the germ of a frame to a basis of the completed fibre.
private theorem frame_basis {U : X.left.Opens} {s : Γ(L, U)}
    (hs : Scheme.Modules.IsFrameOn s U) (p : Point K X) (hp : p.schemePoint ∈ U) :
    evaluateSection K X L s p hp ≠ 0 ∧
      Function.Surjective fun a : CompletedResidue K X p ↦ a • evaluateSection K X L s p hp := by
  let R := X.left.presheaf.stalk p.schemePoint
  let H := CompletedResidue K X p
  let g := L.presheaf.germ U p.schemePoint hp s
  let e : R ≃ₗ[R] moduleStalk K X L p :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ g)
      ((Function.bijective_iff_existsUnique _).mpr
        (L.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq s
          (fun _ h ↦ hs.existsUnique h h) hp))
  let b := (TensorProduct.AlgebraTensorModule.rid R H H).symm.trans (e.baseChange R H _ _)
  have hb : b 1 = evaluateSection K X L s p hp := by
    change (1 : H) ⊗ₜ[R] ((1 : R) • g) = (1 : H) ⊗ₜ[R] g
    rw [one_smul]
  rw [← hb]
  refine ⟨mt b.map_eq_zero_iff.mp one_ne_zero, fun v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := b.surjective v
  exact ⟨a, (map_smul b a (1 : H)).symm.trans (congrArg b (mul_one a))⟩

private theorem exists_dualNorm (p : Point K X) :
    ∃ n : FibreNorm K X D.line p,
      ∀ f v, v ≠ 0 → n.norm f = ‖F.map p f v‖ / (N.fibreNorm p).norm v := by
  obtain ⟨U, hp, ⟨e⟩⟩ := N.line p.schemePoint
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  let w := evaluateSection K X L s p hp
  obtain ⟨hw, hb⟩ := frame_basis hs p hp
  have hpos := lt_of_le_of_ne ((N.fibreNorm p).nonnegative w)
    (Ne.symm (mt ((N.fibreNorm p).zero w).mp hw))
  refine ⟨{ norm := fun f ↦ ‖F.map p f w‖ / (N.fibreNorm p).norm w
            nonnegative := fun _ ↦ div_nonneg (norm_nonneg _) hpos.le
            zero := ?_
            triangle := ?_
            homogeneous := ?_ }, ?_⟩
  · intro f
    rw [div_eq_zero_iff, or_iff_left hpos.ne', norm_eq_zero]
    constructor
    · intro h
      apply (F.map p).map_eq_zero_iff.mp
      apply LinearMap.ext
      intro v
      obtain ⟨a, rfl⟩ := hb v
      rw [map_smul, h, smul_zero, LinearMap.zero_apply]
    · rintro rfl
      rw [map_zero, LinearMap.zero_apply]
  · intro f g
    rw [map_add, LinearMap.add_apply, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) hpos.le
  · intro a f
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_div_assoc]
  · intro f v hv
    obtain ⟨a, rfl⟩ := hb v
    have ha : a ≠ 0 := by rintro rfl; exact hv (zero_smul _ _)
    change ‖F.map p f w‖ / (N.fibreNorm p).norm w =
      ‖F.map p f (a • w)‖ / (N.fibreNorm p).norm (a • w)
    rw [(N.fibreNorm p).homogeneous, map_smul, smul_eq_mul, norm_mul,
      mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ha)]

private theorem eval_open (U : X.left.Opens) (s : Γ(X.left, U)) {W : Set ℝ} (hW : IsOpen W) :
    IsOpen {p : Point K X | ∃ hp : p.schemePoint ∈ U, p.eval K X s hp ∈ W} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := basicSets K X) ⟨U, s, W, hW, rfl⟩

private theorem continuous_eval (U : X.left.Opens) (s : Γ(X.left, U)) :
    Continuous (fun p : {p : Point K X // p.schemePoint ∈ U} ↦
      ‖completionUnit K X p.val (X.left.evaluation U p.val.schemePoint p.property s)‖) := by
  have h : Continuous (fun p : {p : Point K X // p.schemePoint ∈ U} ↦
      p.val.eval K X s p.property) := by
    apply continuous_def.mpr
    intro W hW
    convert (eval_open U s hW).preimage continuous_subtype_val using 1
    ext p
    exact ⟨fun h ↦ ⟨p.property, h⟩, fun ⟨_, h⟩ ↦ h⟩
  apply h.congr
  intro p
  exact (UniformSpace.Completion.norm_coe (E := Residue K X p.val)
    (X.left.evaluation U p.val.schemePoint p.property s)).symm

private theorem continuous_dualNorm (n : ∀ p : Point K X, FibreNorm K X D.line p)
    (hn : ∀ p f v, v ≠ 0 → (n p).norm f = ‖F.map p f v‖ / (N.fibreNorm p).norm v)
    (U : X.left.Opens) (t : Γ(D.line, U)) :
    Continuous (fun p : {p : Point K X // p.schemePoint ∈ U} ↦
      (n p.val).norm (evaluateSection K X D.line t p.val p.property)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨W, hp, ⟨e⟩⟩ := N.line p.val.schemePoint
  obtain ⟨u, hu⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit W e
  let V := U ⊓ W
  let i : V ⟶ U := homOfLE inf_le_left
  let j : V ⟶ W := homOfLE inf_le_right
  let s := L.presheaf.map j.op u
  let t' := D.line.presheaf.map i.op t
  have hs : Scheme.Modules.IsFrameOn s V := (hu.map j).mono inf_le_right
  have hV : IsOpen {q : Point K X | q.schemePoint ∈ V} := by
    simpa using eval_open (K := K) (X := X) V 0 isOpen_univ
  let T := {q : {q : Point K X // q.schemePoint ∈ U} | q.val.schemePoint ∈ V}
  have hT : IsOpen T := hV.preimage continuous_subtype_val
  apply ContinuousOn.continuousAt (s := T) _ (hT.mem_nhds (show p ∈ T from ⟨p.property, hp⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  have hne (q : {q : Point K X // q.schemePoint ∈ V}) :
      evaluateSection K X L s q.val q.property ≠ 0 := (frame_basis hs q.val q.property).1
  have hc := (continuous_eval V (D.evaluation.app V (tensorSectionAt L D.line V s t'))).div
    (N.continuous V s) (fun q ↦ mt ((N.fibreNorm q.val).zero _).mp (hne q))
  let r : T → {q : Point K X // q.schemePoint ∈ V} := fun q ↦ ⟨q.val.val, q.property⟩
  have hr : Continuous r := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  apply (hc.comp hr).congr
  intro q
  have ht : evaluateSection K X D.line t' q.val.val q.property =
      evaluateSection K X D.line t q.val.val q.val.property := by
    exact congrArg (fun z : moduleStalk K X D.line q.val.val ↦
      (1 : CompletedResidue K X q.val.val) ⊗ₜ[X.left.presheaf.stalk q.val.val.schemePoint] z)
      (D.line.presheaf.germ_res_apply i _ q.property t)
  dsimp only [Function.comp_apply, Set.domRestrict, Pi.div_apply, r]
  rw [← ht, hn _ _ _ (hne (r q)), F.evaluation]

variable (K X L) in
/-- Native operator norms give the metric on the same actual dual line. -/
public def lineDualMetric (D : DualLine K X L) (F : DualFibre K X L D)
    (N : MetrizedLine K X L) : DualMetric K X L D F N := by
  choose n hn using exists_dualNorm F N
  exact ⟨⟨D.isLine, n, continuous_dualNorm F N n hn⟩, hn⟩

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
