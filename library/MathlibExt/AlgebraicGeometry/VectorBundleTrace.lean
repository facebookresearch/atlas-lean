/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BundleTrace
import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Trace of a locally free sheaf

Matrix trace is independent of the frame and commutes with restriction of frames. We glue
these traces in the structure sheaf. On an affine open a basis of sections restricts to a
basis on principal opens, so the glued morphism also has the required affine normalization.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Module AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.BundleTrace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)
open MathlibExt.AlgebraicGeometry.CurveVectorBundles

namespace MathlibExt.AlgebraicGeometry.BundleTrace

attribute [local implicit_reducible] Scheme.Modules Scheme.Modules.Hom
  ModuleInternalHom.ORestr ModuleInternalHom.restrFun

universe u

variable {X : Scheme.{u}} {E : X.Modules} {r : ℕ} {U V W : X.Opens}

private abbrev resR (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

private abbrev resM (E : X.Modules) (h : V ≤ U) := (E.presheaf.map (homOfLE h).op).hom

private lemma resR_comp (h : V ≤ U) (k : W ≤ V) (x : Γ(X, U)) :
    resR k (resR h x) = resR (k.trans h) x := by
  change (X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE k).op).hom x = _
  rw [← Functor.map_comp]
  rfl

private lemma resM_comp (h : V ≤ U) (k : W ≤ V) (x : Γ(E, U)) :
    resM E k (resM E h x) = resM E (k.trans h) x := by
  change (E.presheaf.map (homOfLE h).op ≫ E.presheaf.map (homOfLE k).op).hom x = _
  rw [← Functor.map_comp]
  rfl

private lemma res_smul (h : V ≤ U) (c : Γ(X, U)) (x : Γ(E, U)) :
    resM E h (c • x) = resR h c • resM E h x := E.map_smul _ _ _

private abbrev Frame (E : X.Modules) (r : ℕ) (U : X.Opens) := Basis (Fin r) Γ(X, U) Γ(E, U)

private def Framed (E : X.Modules) (r : ℕ) (U : X.Opens) : Prop :=
  ∃ e : Fin r → Γ(E, U), ∀ (V : X.Opens) (h : V ≤ U),
    ∃ b : Frame E r V, ∀ i, b i = resM E h (e i)

private lemma framed_mono (H : Framed E r U) (h : V ≤ U) : Framed E r V := by
  obtain ⟨e, he⟩ := H
  refine ⟨fun i => resM E h (e i), fun W k => ?_⟩
  obtain ⟨b, hb⟩ := he W (k.trans h)
  exact ⟨b, fun i => (hb i).trans (resM_comp h k _).symm⟩

private abbrev sliceEnd (a : Γ(endSheaf X E, U)) (h : V ≤ U) : Module.End Γ(X, V) Γ(E, V) :=
  (a.app (op (Over.mk (homOfLE h)))).hom

private lemma sliceEnd_naturality (a : Γ(endSheaf X E, U)) (h : V ≤ U) (k : W ≤ V)
    (x : Γ(E, V)) :
    sliceEnd a (k.trans h) (resM E k x) = resM E k (sliceEnd a h x) := by
  let i : Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h) := Over.homMk (homOfLE k)
  exact ConcreteCategory.congr_hom (a.naturality i.op) x

private abbrev trAt (a : Γ(endSheaf X E, U)) (h : V ≤ U) : Γ(X, V) :=
  LinearMap.trace Γ(X, V) Γ(E, V) (sliceEnd a h)

private lemma coord_res (h : V ≤ U) (b : Frame E r U) (c : Frame E r V)
    (hc : ∀ j, c j = resM E h (b j)) (x : Γ(E, U)) (i : Fin r) :
    c.repr (resM E h x) i = resR h (b.repr x i) := by
  change c.coord i (resM E h x) = _
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, res_smul, ← hc, map_smul, Basis.coord_apply, Basis.repr_self_apply]
  simp

private lemma tr_res_basis (a : Γ(endSheaf X E, U)) (h : V ≤ U) (k : W ≤ V)
    (b : Frame E r V) (c : Frame E r W) (hc : ∀ i, c i = resM E k (b i)) :
    resR k (trAt a h) = trAt a (k.trans h) := by
  rw [trAt, trAt, LinearMap.trace_eq_matrix_trace _ b, LinearMap.trace_eq_matrix_trace _ c]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc, sliceEnd_naturality, coord_res k b c hc]

private lemma tr_res_framed (a : Γ(endSheaf X E, U)) (h : V ≤ U) (k : W ≤ V)
    (H : Framed E r V) : resR k (trAt a h) = trAt a (k.trans h) := by
  obtain ⟨e, he⟩ := H
  obtain ⟨b, hb⟩ := he V le_rfl
  obtain ⟨c, hc⟩ := he W k
  exact tr_res_basis a h k b c fun i => by rw [hb, hc, resM_comp]

private abbrev Pieces (E : X.Modules) (r : ℕ) (U : X.Opens) :=
  {V : X.Opens // V ≤ U ∧ Framed E r V}

private lemma pieces_cover (hE : IsVectorBundle E r) (U : X.Opens) :
    U ≤ ⨆ i : Pieces E r U, i.val := by
  intro x hx
  obtain ⟨V, hxV, hV⟩ := hE.exists_basis x
  exact Opens.mem_iSup.mpr ⟨⟨U ⊓ V, inf_le_left, framed_mono hV inf_le_right⟩, hx, hxV⟩

private lemma ring_ext (hE : IsVectorBundle E r) {s t : Γ(X, U)}
    (H : ∀ (V : X.Opens) (h : V ≤ U), Framed E r V → resR h s = resR h t) : s = t :=
  X.sheaf.eq_of_locally_eq' (fun i : Pieces E r U => i.val) U (fun i => homOfLE i.property.1)
    (pieces_cover hE U) s t fun i => H i.val i.property.1 i.property.2

private lemma exists_trace_section (hE : IsVectorBundle E r) (a : Γ(endSheaf X E, U)) :
    ∃ s : Γ(X, U), ∀ (V : X.Opens) (h : V ≤ U), Framed E r V → resR h s = trAt a h := by
  let D := Pieces E r U
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' (fun i : D => i.val) U
    (fun i => homOfLE i.property.1) (pieces_cover hE U) (fun i => trAt a i.property.1) (by
      intro i j
      exact (tr_res_framed a i.property.1 inf_le_left i.property.2).trans
        (tr_res_framed a j.property.1 inf_le_right j.property.2).symm)
  exact ⟨s, fun V h hv => hs ⟨V, h, hv⟩⟩

private def trSection (hE : IsVectorBundle E r) (a : Γ(endSheaf X E, U)) : Γ(X, U) :=
  (exists_trace_section hE a).choose

private lemma trSection_spec (hE : IsVectorBundle E r) (a : Γ(endSheaf X E, U))
    (h : V ≤ U) (hv : Framed E r V) : resR h (trSection hE a) = trAt a h :=
  (exists_trace_section hE a).choose_spec V h hv

private lemma trSection_add (hE : IsVectorBundle E r) (a b : Γ(endSheaf X E, U)) :
    trSection hE (a + b) = trSection hE a + trSection hE b := by
  apply ring_ext hE
  intro V h hv
  rw [map_add, trSection_spec hE _ h hv, trSection_spec hE _ h hv, trSection_spec hE _ h hv]
  exact (LinearMap.trace Γ(X, V) Γ(E, V)).map_add _ _

private lemma trSection_smul (hE : IsVectorBundle E r) (c : Γ(X, U)) (a : Γ(endSheaf X E, U)) :
    trSection hE (c • a) = c * trSection hE a := by
  apply ring_ext hE
  intro V h hv
  rw [map_mul, trSection_spec hE _ h hv, trSection_spec hE _ h hv]
  have hs : sliceEnd (c • a) h = resR h c • sliceEnd a h := by ext; rfl
  exact (congrArg (LinearMap.trace Γ(X, V) Γ(E, V)) hs).trans (map_smul _ _ _)

private lemma trSection_res (hE : IsVectorBundle E r) (a : Γ(endSheaf X E, U)) (h : V ≤ U) :
    trSection hE (resM (endSheaf X E) h a) = resR h (trSection hE a) := by
  apply ring_ext hE
  intro W k hw
  rw [resR_comp, trSection_spec hE _ k hw, trSection_spec hE _ (k.trans h) hw]
  rfl

private def traceMap (hE : IsVectorBundle E r) : endSheaf X E ⟶ structureModule X where
  val := {
    app := fun U =>
      let := ModuleInternalHom.homModule X.presheaf E.val E.val U.unop
      ModuleCat.ofHom (X := (endSheaf X E).val.obj U) (Y := (structureModule X).val.obj U) {
        toFun := fun a => trSection hE (U := U.unop) a
        map_add' := trSection_add hE
        map_smul' := trSection_smul hE }
    naturality := fun {U V} f => ModuleCat.hom_ext (LinearMap.ext fun a =>
      trSection_res hE (U := U.unop) a (V := V.unop) f.unop.le) }

/-- For a vector bundle of finite rank on a scheme, restriction from an affine open
`U` to the principal open of a section `f` of the structure sheaf on `U` localizes the
module of sections away from `f`, by `Scheme.Modules.isLocalizedModule_basicOpen_of_locally`. -/
public lemma basic_restriction (hE : IsVectorBundle E r) (hU : IsAffineOpen U) (f : Γ(X, U)) :
    IsLocalizedModule.Away f (E.val.map (homOfLE (X.basicOpen_le f)).op).hom := by
  apply Scheme.Modules.isLocalizedModule_basicOpen_of_locally E U f _ hU
  intro x
  obtain ⟨V, hxV, e, he⟩ := hE.exists_basis x
  refine ⟨V, hxV, fun W hW hWV g => ?_⟩
  let D := X.basicOpen g
  let k : D ≤ W := X.basicOpen_le g
  obtain ⟨b, hb⟩ := he W hWV
  obtain ⟨c, hc⟩ := he D (k.trans hWV)
  let S := Γ(X, D)
  let R := Γ(X, W)
  let : Module R Γ(E, D) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ(E, D) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsLocalization.Away g S := hW.isLocalization_basicOpen g
  let ρ : Γ(E, W) →ₗ[R] Γ(E, D) := (E.val.map (homOfLE k).op).hom
  let l := Finsupp.linearCombination R (c : Fin r → Γ(E, D))
  have : IsLocalizedModule.Away g l := (isLocalizedModule_iff_isBaseChange (.powers g) S l).mpr
    (IsBaseChange.of_basis R c)
  have eq : ρ = l ∘ₗ b.repr.toLinearMap := b.ext fun i => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.repr_self, l,
      Finsupp.linearCombination_single, one_smul]
    change resM E k (b i) = c i
    rw [hb, hc, resM_comp]
  change IsLocalizedModule.Away g ρ
  rw [eq]
  exact IsLocalizedModule.of_linearEquiv_right _ l b.repr

private lemma trSection_affine (hE : IsVectorBundle E r) (hU : IsAffineOpen U) (b : Frame E r U)
    (a : Γ(endSheaf X E, U)) : trSection hE a = trAt a le_rfl := by
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  obtain ⟨V, hxV, hV⟩ := hE.exists_basis x
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
  let D := X.basicOpen f
  let k : D ≤ U := X.basicOpen_le f
  let R := Γ(X, U)
  let S := Γ(X, D)
  let : Module R Γ(E, D) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ(E, D) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsLocalization.Away f S := hU.isLocalization_basicOpen f
  let ρ : Γ(E, U) →ₗ[R] Γ(E, D) := (E.val.map (homOfLE k).op).hom
  have : IsLocalizedModule.Away f ρ := basic_restriction hE hU f
  let c := b.ofIsLocalizedModule S (.powers f) ρ
  have hd : resR k (trSection hE a) = resR k (trAt a le_rfl) :=
    (trSection_spec hE a k (framed_mono hV hf)).trans
      (tr_res_basis a le_rfl k b c (fun i => b.ofIsLocalizedModule_apply S _ ρ i)).symm
  exact (X.presheaf.germ_res_apply (homOfLE k) x hxf (trSection hE a)).symm.trans
    ((congrArg (X.presheaf.germ D x hxf) hd).trans
      (X.presheaf.germ_res_apply (homOfLE k) x hxf (trAt a le_rfl)))

private lemma nsmul_id_apply (n : ℕ) (c : Γ(X, U)) :
    ((n • 𝟙 (structureModule X)).val.app (op U)).hom c = n • c := by
  let ev : (structureModule X ⟶ structureModule X) →+ Γ(X, U) :=
    { toFun := fun g => (g.val.app (op U)).hom c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ev.map_nsmul n (𝟙 (structureModule X))

private lemma trSection_scalar (hE : IsVectorBundle E r) (c : Γ(X, U)) :
    trSection hE ((scalarEndomorphisms X E).val.app (op U) c) = r • c := by
  let a : Γ(endSheaf X E, U) := (scalarEndomorphisms X E).val.app (op U) c
  change trSection hE a = r • c
  apply ring_ext hE
  intro V h H
  obtain ⟨e, he⟩ := H
  obtain ⟨b, -⟩ := he V le_rfl
  rw [trSection_spec hE a h ⟨e, he⟩, map_nsmul]
  have hs : sliceEnd a h = resR h c • LinearMap.id := by ext; rfl
  rw [trAt, hs, LinearMap.trace_eq_matrix_trace _ b, map_smul, LinearMap.toMatrix_id,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp [nsmul_eq_mul, mul_comm]

private lemma scalar_comp (hE : IsVectorBundle E r) :
    scalarEndomorphisms X E ≫ traceMap hE = r • 𝟙 (structureModule X) := by
  ext U c
  exact (trSection_scalar hE (U := U) c).trans (nsmul_id_apply (X := X) (U := U) r c).symm

end MathlibExt.AlgebraicGeometry.BundleTrace

namespace WantedExt.AlgebraicGeometry.BundleTraceWanted

universe u

/-- **The trace map of a vector bundle.** For a scheme $X$ and a sheaf $E$ of
$\mathcal{O}_X$-modules that is locally free of rank $r$ (every point has an open neighbourhood on
which $E$ is isomorphic to $\mathcal{O}^r$): a trace for $E$ (`TraceData X E r`), that is, a
morphism of $\mathcal{O}_X$-modules $\operatorname{tr} : \mathcal{E}nd(E) \to \mathcal{O}_X$ from
the internal endomorphism sheaf which, on every affine open $U$ and for every basis of $E(U)$ over
$\mathcal{O}_X(U)$ indexed by $r$ elements, sends each local endomorphism to the trace of its
matrix in that basis, and whose composite with the scalar map
$\mathcal{O}_X \to \mathcal{E}nd(E)$ is multiplication by $r$. -/
public def bundle_trace (X : Scheme.{u}) (E : X.Modules) (r : ℕ)
    (hE : IsVectorBundle E r) : TraceData X E r where
  vectorBundle := hE
  trace := traceMap hE
  frame_trace U hU b a := (trSection_affine hE hU b a).trans
    (LinearMap.trace_eq_matrix_trace _ b (localEndomorphism X E U a))
  scalar_trace := scalar_comp hE

end WantedExt.AlgebraicGeometry.BundleTraceWanted
