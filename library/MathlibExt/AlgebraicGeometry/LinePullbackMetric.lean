/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Pullback of a metrized line

`linePullbackMetric` extends the norm along the isometric embedding of completed residue
fields. To check continuity, compare an arbitrary local section with a pulled-back frame
in a common trivialization of the target line.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open scoped TensorProduct

noncomputable section

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [NormedField K] {X Y : Over (Spec (.of K))} {L : X.left.Modules}
  {f : Y ⟶ X} (F : PullbackFibre K X L f) (N : MetrizedLine K X L)

private theorem frame_equiv {U : X.left.Opens} {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s U)
    (p : Point K X) (hp : p.schemePoint ∈ U) :
    ∃ b : CompletedResidue K X p ≃ₗ[CompletedResidue K X p] Fibre K X L p,
      b 1 = evaluateSection K X L s p hp := by
  let R := X.left.presheaf.stalk p.schemePoint
  let H := CompletedResidue K X p
  let g := L.presheaf.germ U p.schemePoint hp s
  let e : R ≃ₗ[R] moduleStalk K X L p :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ g)
      ((Function.bijective_iff_existsUnique _).mpr
        (L.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq s
          (fun _ h ↦ hs.existsUnique h h) hp))
  refine ⟨(TensorProduct.AlgebraTensorModule.rid R H H).symm.trans (e.baseChange R H _ _), ?_⟩
  change (1 : H) ⊗ₜ[R] ((1 : R) • g) = (1 : H) ⊗ₜ[R] g
  rw [one_smul]

-- The pure-tensor formula holds for every vector, not just for the chosen frame.
private theorem exists_pullbackNorm (p : Point K Y) :
    ∃ n : FibreNorm K Y ((Scheme.Modules.pullback f.left).obj L) p,
      ∀ (a : CompletedResidue K Y p) (v : Fibre K X L (mapPoint K Y f p)),
        letI := (F.embedding p).toAlgebra
        n.norm (F.comparison p (a ⊗ₜ v)) = ‖a‖ * (N.fibreNorm _).norm v := by
  let q := mapPoint K Y f p
  let H := CompletedResidue K X q
  let S := CompletedResidue K Y p
  let := (F.embedding p).toAlgebra
  obtain ⟨U, hq, ⟨e⟩⟩ := N.line q.schemePoint
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  obtain ⟨b, _⟩ := frame_equiv hs q hq
  let c := (F.comparison p).symm.trans ((b.symm.baseChange H S _ _).trans
    (TensorProduct.AlgebraTensorModule.rid H S S))
  let w := (N.fibreNorm q).norm (b 1)
  have hw : 0 < w := lt_of_le_of_ne ((N.fibreNorm q).nonnegative _) (Ne.symm
    (mt ((N.fibreNorm q).zero _).mp (mt b.map_eq_zero_iff.mp one_ne_zero)))
  refine ⟨{ norm := fun z ↦ ‖c z‖ * w
            nonnegative := fun _ ↦ mul_nonneg (norm_nonneg _) hw.le
            zero := fun z ↦ by simp [hw.ne']
            triangle := fun z t ↦ by
              rw [map_add, ← add_mul]
              exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hw.le
            homogeneous := fun a z ↦ by rw [map_smul, smul_eq_mul, norm_mul, mul_assoc] }, ?_⟩
  intro a v
  obtain ⟨r, rfl⟩ := b.surjective v
  have hc : c (F.comparison p (a ⊗ₜ b r)) = F.embedding p r * a := by
    simp only [c, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change F.embedding p (b.symm (b r)) * a = F.embedding p r * a
    rw [b.symm_apply_apply]
  have hb : (N.fibreNorm q).norm (b r) = ‖r‖ * w := by
    rw [show w = (N.fibreNorm q).norm (b 1) by rfl, ← (N.fibreNorm q).homogeneous,
      ← map_smul, smul_eq_mul, mul_one]
  change ‖c (F.comparison p (a ⊗ₜ b r))‖ * w = ‖a‖ * (N.fibreNorm q).norm (b r)
  rw [hc, norm_mul, F.isometry, hb, mul_comm ‖r‖, mul_assoc]

private abbrev points (K : Type) [NormedField K] {X : Over (Spec (.of K))} (U : X.left.Opens) :=
  {p : Point K X // p.schemePoint ∈ U}

private theorem continuous_mapPoint (f : Y ⟶ X) : Continuous (mapPoint K Y f) := by
  rw [pointTopology, continuous_generateFrom_iff]
  rintro _ ⟨U, s, W, hW, rfl⟩
  apply TopologicalSpace.GenerateOpen.basic
  refine ⟨f.left ⁻¹ᵁ U, f.left.app U s, W, hW, ?_⟩
  ext p
  change (∃ hp : f.left p.schemePoint ∈ U, _ ∈ W) ↔ ∃ hp : f.left p.schemePoint ∈ U, _ ∈ W
  refine exists_congr fun hp ↦ ?_
  change p.absoluteValue (f.left.residueFieldMap p.schemePoint
    (X.left.evaluation U (f.left p.schemePoint) hp s)) ∈ W ↔ _
  rw [Scheme.evaluation_naturality_apply]
  rfl

private theorem continuous_value {U : X.left.Opens} (a : Γ(X.left, U)) :
    Continuous (fun p : points K U ↦ p.val.eval K X a p.property) := by
  apply continuous_def.mpr
  intro W hW
  have ho : IsOpen {p : Point K X | ∃ hp : p.schemePoint ∈ U, p.eval K X a hp ∈ W} :=
    TopologicalSpace.isOpen_generateFrom_of_mem (g := basicSets K X) ⟨U, a, W, hW, rfl⟩
  convert ho.preimage continuous_subtype_val using 1
  ext p
  exact ⟨fun h ↦ ⟨p.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

private theorem norm_restrict (n : ∀ p : Point K X, FibreNorm K X L p)
    {U V : X.left.Opens} (h : V ≤ U) (t : Γ(L, U)) (s : Γ(L, V)) (a : Γ(X.left, V))
    (ha : a • s = L.presheaf.map (homOfLE h).op t) (p : points K V) :
    (n p.val).norm (evaluateSection K X L t p.val (h p.property)) =
      p.val.eval K X a p.property * (n p.val).norm (evaluateSection K X L s p.val p.property) := by
  have he : evaluateSection K X L (a • s) p.val p.property =
      evaluateSection K X L t p.val (h p.property) := by
    rw [ha]
    exact congrArg (fun z : moduleStalk K X L p.val ↦
      (1 : CompletedResidue K X p.val) ⊗ₜ[X.left.presheaf.stalk p.val.schemePoint] z)
      (L.presheaf.germ_res_apply (homOfLE h) _ p.property t)
  rw [← he, evaluateSection_smul, (n p.val).homogeneous]
  exact congrArg (· * _) (UniformSpace.Completion.norm_coe (E := Residue K X p.val)
    (X.left.evaluation V p.val.schemePoint p.property a))

-- A section with continuous, nowhere zero norm determines the norm of any section
-- locally: divide their coefficients in a common algebraic frame.
private theorem continuous_of_nonvanishing (hL : IsLineBundle L)
    (n : ∀ p : Point K X, FibreNorm K X L p)
    (loc : ∀ x : X.left, ∃ (W : X.left.Opens) (_ : x ∈ W) (u : Γ(L, W)),
      Continuous (fun p : points K W ↦ (n p.val).norm (evaluateSection K X L u p.val p.property)) ∧
      ∀ p : points K W, (n p.val).norm (evaluateSection K X L u p.val p.property) ≠ 0)
    (U : X.left.Opens) (t : Γ(L, U)) :
    Continuous (fun p : points K U ↦
      (n p.val).norm (evaluateSection K X L t p.val p.property)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨W, hpW, u, hu, hne⟩ := loc p.val.schemePoint
  obtain ⟨Z, hpZ, ⟨e⟩⟩ := hL p.val.schemePoint
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit Z e
  let V := U ⊓ W ⊓ Z
  have hU : V ≤ U := inf_le_left.trans inf_le_left
  have hW : V ≤ W := inf_le_left.trans inf_le_right
  have hZ : V ≤ Z := inf_le_right
  obtain ⟨a, ha⟩ := (hs.bijective hZ hZ).surjective (L.presheaf.map (homOfLE hU).op t)
  obtain ⟨b, hb⟩ := (hs.bijective hZ hZ).surjective (L.presheaf.map (homOfLE hW).op u)
  let r : points K V → points K W := fun q ↦ ⟨q.val, hW q.property⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  have hn (q : points K V) := norm_restrict n hW u _ b hb q
  have hb0 (q : points K V) : q.val.eval K X b q.property ≠ 0 := by
    intro h
    apply hne (r q)
    exact (hn q).trans (by rw [h, zero_mul])
  have hc := (continuous_value a).mul ((hu.comp hr).div (continuous_value b) hb0)
  let T := {q : points K U | q.val.schemePoint ∈ V}
  have ho : IsOpen {q : Point K X | q.schemePoint ∈ V} := by
    apply TopologicalSpace.GenerateOpen.basic
    refine ⟨V, 0, Set.univ, isOpen_univ, ?_⟩
    ext q
    simp
  have hT : IsOpen T := ho.preimage continuous_subtype_val
  apply ContinuousOn.continuousAt (s := T) _
    (hT.mem_nhds (show p ∈ T from ⟨⟨p.property, hpW⟩, hpZ⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  let j : T → points K V := fun q ↦ ⟨q.val.val, q.property⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  apply (hc.comp hj).congr
  intro q
  dsimp only [Function.comp_apply, Set.domRestrict, Pi.mul_apply, Pi.div_apply, r, j]
  rw [norm_restrict n hU t _ a ha (j q), hn (j q), mul_div_cancel_left₀ _ (hb0 (j q))]

variable (K X L) in
/-- Construct the metric on the actual algebraic pullback, with its full pure-tensor rule. -/
public def linePullbackMetric {Y : Over (Spec (.of K))} (f : Y ⟶ X)
    (F : PullbackFibre K X L f) (N : MetrizedLine K X L) : PullbackMetric K X L f F N := by
  choose n hn using exists_pullbackNorm F N
  refine ⟨⟨N.line.pullback f.left, n, continuous_of_nonvanishing (N.line.pullback f.left) n ?_⟩, hn⟩
  intro y
  obtain ⟨U, hy, ⟨e⟩⟩ := N.line (f.left y)
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  let V := f.left ⁻¹ᵁ U
  let u := localPullbackSection f.left L U V le_rfl s
  let g : points K V → points K U := fun p ↦ ⟨mapPoint K Y f p.val, p.property⟩
  have hg : Continuous g := ((continuous_mapPoint f).comp continuous_subtype_val).subtype_mk _
  have he (p : points K V) : (n p.val).norm (evaluateSection K Y _ u p.val p.property) =
      (N.fibreNorm (g p).val).norm (evaluateSection K X L s (g p).val (g p).property) := by
    unfold u
    rw [← F.section_normalized U s p.val p.property, hn, norm_one, one_mul]
  refine ⟨V, hy, u, ((N.continuous U s).comp hg).congr (fun p ↦ (he p).symm), ?_⟩
  intro p
  obtain ⟨b, hb⟩ := frame_equiv hs (g p).val (g p).property
  rw [he, ← hb]
  exact mt ((N.fibreNorm _).zero _).mp (mt b.map_eq_zero_iff.mp one_ne_zero)

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
