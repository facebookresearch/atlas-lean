/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections

/-!
# The metric on a tensor product of metrized line bundles

Let `L` and `M` be line bundles with continuous metrics on a scheme over a normed field. At every
absolute-valued point `p`, archimedean or not, let `F` identify the tensor product of the completed
fibres of `L` and `M` with the completed fibre of `L ⊗ M`, taking `s(p) ⊗ t(p)` to `(s ⊗ t)(p)` for
all local sections `s` and `t`. Then the line bundle `L ⊗ M` has a continuous metric in which the
image of `v ⊗ w` under `F` has norm `‖v‖ * ‖w‖`, for all vectors `v` and `w` of the completed
fibres (`lineTensorMetric`).

The structure `TensorMetric` and its source are recorded in
`MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels`. The construction is derived here.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries ValuedLineFibres MetrizedFibrePowerModels MetrizedLineOperationModels
open scoped TensorProduct

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

section LocalSections

variable {Y : Scheme.{0}} {L M : Y.Modules}

/-- The stalks of a line bundle are free of rank one. -/
private theorem nonempty_stalkEquiv (hL : IsLineBundle L) (x : Y) :
    Nonempty (L.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hL x
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  have h := L.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq s
    (fun _ h ↦ hs.existsUnique h h) hU
  exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (L.presheaf.germ U x hU s))
    ((Function.bijective_iff_existsUnique _).2 h)).symm⟩

/-- Every section of a tensor product of line bundles is locally the tensor of two sections. -/
private theorem exists_res_eq_tensorSectionAt (hL : IsLineBundle L) (hM : IsLineBundle M)
    {V : Y.Opens} (t : Γ(CurvePositivity.moduleTensor Y L M, V)) {x : Y} (hx : x ∈ V) :
    ∃ (W : Y.Opens) (h : W ≤ V) (s : Γ(L, W)) (s' : Γ(M, W)), x ∈ W ∧
      (CurvePositivity.moduleTensor Y L M).presheaf.map (homOfLE h).op t =
        tensorSectionAt L M W s s' := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hL x
  obtain ⟨U', hU', ⟨e'⟩⟩ := hM x
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  obtain ⟨s', hs'⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U' e'
  let W := V ⊓ (U ⊓ U')
  let i : W ⟶ U := homOfLE (inf_le_right.trans inf_le_left)
  let i' : W ⟶ U' := homOfLE (inf_le_right.trans inf_le_right)
  let E := (Scheme.Modules.moduleTensorIso L M).hom.app W
  have hT := ((hs.map i).mono i.le).tensorSections ((hs'.map i').mono i'.le)
  obtain ⟨a, ha⟩ := (hT.bijective le_rfl le_rfl).surjective
    (E ((CurvePositivity.moduleTensor Y L M).presheaf.map (homOfLE inf_le_left).op t))
  refine ⟨W, inf_le_left, a • L.presheaf.map i.op s, M.presheaf.map i'.op s', ⟨hx, hU, hU'⟩, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso E).injective
  refine ha.symm.trans (.trans ?_ (Scheme.Modules.tensorSections_smul_left a _ _).symm)
  simp

end LocalSections

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L M : X.left.Modules}

/-- The completed fibre of `L ⊗ M` has a norm whose value on each `v ⊗ w` is `‖v‖ * ‖w‖`. -/
private theorem exists_tensorNorm (F : TensorFibre K X L M) (N : MetrizedLine K X L)
    (P : MetrizedLine K X M) (p : Point K X) :
    ∃ n : FibreNorm K X (CurvePositivity.moduleTensor X.left L M) p, ∀ v w,
      n.norm (F.map p (v ⊗ₜ w)) = (N.fibreNorm p).norm v * (P.fibreNorm p).norm w := by
  let e : Fibre K X L p ≃ₗ[CompletedResidue K X p] CompletedResidue K X p :=
    ((nonempty_stalkEquiv N.line p.schemePoint).some.baseChange _ _ _ _).trans
      (TensorProduct.AlgebraTensorModule.rid _ _ _)
  let φ := (F.map p).symm ≪≫ₗ TensorProduct.congr e (.refl _ _) ≪≫ₗ TensorProduct.lid _ _
  have he : (N.fibreNorm p).norm (e.symm 1) ≠ 0 := by simp [(N.fibreNorm p).zero]
  refine ⟨
    { norm z := (N.fibreNorm p).norm (e.symm 1) * (P.fibreNorm p).norm (φ z)
      nonnegative z := mul_nonneg ((N.fibreNorm p).nonnegative _) ((P.fibreNorm p).nonnegative _)
      zero z := by simp [he, (P.fibreNorm p).zero]
      triangle z z' := by
        rw [map_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((P.fibreNorm p).triangle _ _)
          ((N.fibreNorm p).nonnegative _)
      homogeneous a z := by rw [map_smul, (P.fibreNorm p).homogeneous, mul_left_comm] },
    fun v w ↦ ?_⟩
  have hφ : φ (F.map p (v ⊗ₜ w)) = e v • w := by simp [φ]
  have hv : e v • e.symm 1 = v := by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  change _ * (P.fibreNorm p).norm (φ _) = _
  rw [hφ, (P.fibreNorm p).homogeneous, mul_left_comm, ← mul_assoc,
    ← (N.fibreNorm p).homogeneous, hv]

/-- Fibre norms on `L ⊗ M` with value `‖v‖ * ‖w‖` on each `v ⊗ w` vary continuously on sections. -/
private theorem continuous_norm_evaluateSection (F : TensorFibre K X L M) (N : MetrizedLine K X L)
    (P : MetrizedLine K X M) {n : ∀ p, FibreNorm K X (CurvePositivity.moduleTensor X.left L M) p}
    (hn : ∀ p v w, (n p).norm (F.map p (v ⊗ₜ w)) =
      (N.fibreNorm p).norm v * (P.fibreNorm p).norm w)
    (V : X.left.Opens) (t : Γ(CurvePositivity.moduleTensor X.left L M, V)) :
    Continuous fun p : {p : Point K X // p.schemePoint ∈ V} ↦
      (n p.1).norm (evaluateSection K X _ t p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  obtain ⟨W, hW, s, s', hq, ht⟩ := exists_res_eq_tensorSectionAt N.line P.line t q.2
  have ho : IsOpen {p : Point K X | p.schemePoint ∈ W} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, 0, .univ, isOpen_univ, by simp⟩
  have hi := Topology.IsOpenEmbedding.inclusion (t := {p : Point K X | p.schemePoint ∈ V})
    (fun _ h ↦ hW h) (ho.preimage continuous_subtype_val)
  refine (hi.continuousAt_iff (x := ⟨q.1, hq⟩)).1
    (((N.continuous W s).mul (P.continuous W s')).congr fun p ↦ ?_).continuousAt
  change (N.fibreNorm p.1).norm _ * (P.fibreNorm p.1).norm _ = (n p.1).norm _
  rw [← hn, F.section_normalized, ← ht]
  exact congrArg (fun y ↦ (n p.1).norm (1 ⊗ₜ y))
    (TopCat.Presheaf.germ_res_apply (CurvePositivity.moduleTensor X.left L M).presheaf
      (homOfLE hW) p.1.schemePoint p.2 t)

variable (K X L M) in
/-- Construct tensor norms on the literal tensor line, normalized on every pure tensor. -/
public def lineTensorMetric (F : TensorFibre K X L M)
    (N : MetrizedLine K X L) (P : MetrizedLine K X M) : TensorMetric K X L M F N P where
  metric :=
    { line := N.line.moduleTensor P.line
      fibreNorm p := (exists_tensorNorm F N P p).choose
      continuous := continuous_norm_evaluateSection F N P
        fun p ↦ (exists_tensorNorm F N P p).choose_spec }
  normalized p := (exists_tensorNorm F N P p).choose_spec

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
