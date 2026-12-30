/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.SectionObstruction
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveLineVanishingDegree
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.TransitionScalars

@[expose] public noncomputable section

/-!
# Matrix section spaces of glued bundles on a curve
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal
open _root_.WantedExt.AlgebraicGeometry.HermitianModels
open MathlibExt.LinearAlgebra.SectionPencil.Internal

universe u

local notation "Πₛ[" t "] " D:arg =>
  Submodule.pi Set.univ (fun _ : Fin t ↦ Subalgebra.toSubmodule D)
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [Algebra k X.functionField] (hf : algebraMap k X.functionField = kK f)
  {U V : X.Opens} {r : ℕ} {M : Matrix (Fin r) (Fin r) X.functionField}

-- Regular functions on an open subscheme, viewed in the function field.
def regularAlgebra (W : X.Opens) : Subalgebra k X.functionField where
  carrier := {x | IsRegularOn W x}
  zero_mem' := IsRegularOn.zero _
  one_mem' := isRegularOn_one _
  add_mem' := fun hx hy ↦ IsRegularOn.add hx hy
  mul_mem' := fun hx hy ↦ IsRegularOn.mul hx hy
  algebraMap_mem' := fun c ↦ by rw [hf]; exact isRegularOn_kK f W c

-- The chart rings for two opens of an integral scheme.
def chartRings (U V : X.Opens) : Charts k X.functionField where
  A := regularAlgebra f hf U
  B := regularAlgebra f hf V
  C := regularAlgebra f hf (U ⊓ V)
  left := fun _ hx ↦ IsRegularOn.mono inf_le_left hx
  right := fun _ hx ↦ IsRegularOn.mono inf_le_right hx

-- The rational tuple of a section of a glued bundle.
def gluedTuple {W : X.Opens} (hW : Nonempty W) (x : Γ(gluedSheaf U V M, W)) :=
  ratTuple W hW (gluedIncl U V M W x)

-- A section of a glued bundle is determined by its rational tuple.
theorem gluedTuple_injective {W : X.Opens} (hW : Nonempty W) :
    Function.Injective (gluedTuple (U := U) (V := V) (M := M) hW) :=
  fun _ _ h ↦ Subtype.ext (ratTuple_injective hW h)

-- Construct a section from its rational tuple.
theorem exists_gluedTuple {W : X.Opens} (hW : Nonempty W) (x : Fin r → X.functionField)
    (hV : IsRegularTuple (W ⊓ V) x) (hU : IsRegularTuple (W ⊓ U) (M.mulVec x)) :
    ∃ s : Γ(gluedSheaf U V M, W), gluedTuple hW s = x := by
  have h : gluedPred U V M W (ofRatTuple W hW x) := by
    intro hW'
    rw [ratTuple_ofRatTuple]
    exact ⟨hV, hU⟩
  exact ⟨⟨_, h⟩, ratTuple_ofRatTuple W hW x⟩

-- Rational tuples of global sections give the matrix section space.
private def sectionEquiv (U V : X.Opens) (M : Matrix (Fin r) (Fin r) X.functionField) :
    (sectionsFunctor f).obj (gluedSheaf U V M) ≃ₗ[k] (chartRings f hf U V).sections M := by
  let ht : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let E := gluedSheaf U V M
  have hm : ∀ s : Γ(E, ⊤), gluedTuple ht s ∈ (chartRings f hf U V).sections M := by
    intro s
    have h := s.2 ht
    rw [top_inf_eq, top_inf_eq] at h
    rw [Charts.mem_sections]
    exact h
  have hAdd (x y : Γ(gluedSheaf U V M, ⊤)) :
      gluedTuple ht (x + y) = gluedTuple ht x + gluedTuple ht y := by
    simp only [gluedTuple, map_add, ratTuple_add]
  have hSmul (c : k) (x : Γ(gluedSheaf U V M, ⊤)) :
      gluedTuple ht (globalScalarMap f c • x) = c • gluedTuple ht x := by
    rw [← algebraMap_smul X.functionField c, hf]
    simp only [gluedTuple, map_smul, ratTuple_smul]
    rfl
  let g : (sectionsFunctor f).obj E →ₗ[k] (chartRings f hf U V).sections M :=
    { toFun := fun s ↦ ⟨_, hm s⟩
      map_add' := fun x y ↦ Subtype.ext (hAdd x y)
      map_smul' := fun c x ↦ Subtype.ext (hSmul c x) }
  refine LinearEquiv.ofBijective g ⟨fun x y h ↦ gluedTuple_injective ht
    (congrArg (fun t : (chartRings f hf U V).sections M ↦ t.val) h), ?_⟩
  intro x
  have hx := (Charts.mem_sections _ _ _).mp x.property
  obtain ⟨s, hs⟩ := exists_gluedTuple (M := M) (U := U) (V := V) ht x.val
    (by rw [top_inf_eq]; exact hx.1) (by rw [top_inf_eq]; exact hx.2)
  exact ⟨s, Subtype.ext hs⟩

-- The dimensions computed using the chart rings are dimensions of `H⁰`.
theorem finrank_sectionEquiv (U V : X.Opens)
    (M : Matrix (Fin r) (Fin r) X.functionField) :
    Module.finrank k ((chartRings f hf U V).sections M) =
      Module.finrank k (cohomology f (gluedSheaf U V M) 0) := by
  rw [← (sectionEquiv f hf U V M).finrank_eq]
  exact ((sectionsFunctor f).rightDerivedZeroIsoSelf.app _).toLinearEquiv.finrank_eq.symm

-- On a proper curve, the matrix section space is finite-dimensional when the glued sheaf is a
-- vector bundle.
theorem finite_sectionEquiv [IsProperCurve f] (hM : IsVectorBundle (gluedSheaf U V M) r) :
    FiniteDimensional k ((chartRings f hf U V).sections M) := by
  have h := finiteDimensional_cohomology f hM (Nat.zero_le 1)
  let e := ((sectionsFunctor f).rightDerivedZeroIsoSelf.app (gluedSheaf U V M)).toLinearEquiv
  exact LinearEquiv.finiteDimensional (e.trans (sectionEquiv f hf U V M))

omit [Algebra k X.functionField] in
private theorem tuple_cech (hne : Nonempty (U ⊓ V : X.Opens))
    (a : sectionsK f (gluedSheaf U V M) U) (b : sectionsK f (gluedSheaf U V M) V) :
    gluedTuple hne (cechMap f (gluedSheaf U V M) U V (a, b) : Γ(gluedSheaf U V M, U ⊓ V)) =
      gluedTuple ⟨⟨_, hne.some.2.1⟩⟩ (a : Γ(gluedSheaf U V M, U)) -
      gluedTuple ⟨⟨_, hne.some.2.2⟩⟩ (b : Γ(gluedSheaf U V M, V)) := by
  let E := gluedSheaf U V M
  have ha : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
  have hb : Nonempty V := ⟨⟨_, hne.some.2.2⟩⟩
  rw [cechMap_apply]
  have hsub (x y : Γ(E, U ⊓ V)) : gluedTuple hne (x - y) = gluedTuple hne x - gluedTuple hne y := by
    rw [eq_sub_iff_add_eq]
    have h := ratTuple_add _ hne (gluedIncl U V M _ (x - y)) (gluedIncl U V M _ y)
    rw [← map_add, sub_add_cancel] at h
    exact h.symm
  change gluedTuple hne ((E.presheaf.map (homOfLE inf_le_left).op (a : Γ(E, U))) -
    E.presheaf.map (homOfLE inf_le_right).op (b : Γ(E, V))) = _
  erw [hsub]
  exact congrArg₂ (· - ·) (ratTuple_map ha hne inf_le_left (gluedIncl U V M _ a))
    (ratTuple_map hb hne inf_le_right (gluedIncl U V M _ b))

private theorem regularTuple_mono {O O' : X.Opens} (h : O' ≤ O)
    {x : Fin r → X.functionField} (hx : IsRegularTuple O x) : IsRegularTuple O' x :=
  fun i ↦ (hx i).mono h

omit [Algebra k X.functionField] in
private theorem range_cech_of_splitting (hne : Nonempty (U ⊓ V : X.Opens))
    (hm : ∀ i j, IsRegularOn (U ⊓ V) (M i j))
    (h : ∀ y, IsRegularTuple (U ⊓ V) y → ∃ x, IsRegularTuple V x ∧
      IsRegularTuple U (y + M.mulVec x)) :
    LinearMap.range (cechMap f (gluedSheaf U V M) U V) = ⊤ := by
  have hu : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
  have hv : Nonempty V := ⟨⟨_, hne.some.2.2⟩⟩
  apply top_unique
  intro s _
  let s' : Γ(gluedSheaf U V M, U ⊓ V) := s
  let y := gluedTuple hne s'
  have hy : IsRegularTuple (U ⊓ V) y := regularTuple_mono
    (le_inf le_rfl inf_le_right) ((s'.2 hne).1)
  obtain ⟨x, hx, hxy⟩ := h _ (hy.mulVec hm)
  have hx' : IsRegularTuple (U ⊓ V) x := regularTuple_mono inf_le_right hx
  have hsum : IsRegularTuple (U ⊓ V) (y + x) := fun j ↦ (hy j).add (hx' j)
  obtain ⟨a, ha⟩ := exists_gluedTuple (U := U) (V := V) (M := M) hu (y + x) hsum
    (by rw [inf_idem, Matrix.mulVec_add]; exact hxy)
  obtain ⟨b, hb⟩ := exists_gluedTuple (U := U) (V := V) (M := M) hv x
    (by rw [inf_idem]; exact hx) (by rw [inf_comm]; exact hx'.mulVec hm)
  refine ⟨(a, b), ?_⟩
  apply gluedTuple_injective (M := M) (U := U) (V := V) hne
  exact (tuple_cech f (M := M) hne a b).trans
    ((congrArg₂ (· - ·) ha hb).trans (add_sub_cancel_right y x))

omit [Algebra k X.functionField] in
private theorem splitting_of_range_cech (hne : Nonempty (U ⊓ V : X.Opens))
    (N : Matrix (Fin r) (Fin r) X.functionField) (hmn : M * N = 1)
    (hn : ∀ i j, IsRegularOn (U ⊓ V) (N i j))
    (h : LinearMap.range (cechMap f (gluedSheaf U V M) U V) = ⊤)
    (y : Fin r → X.functionField) (hy : IsRegularTuple (U ⊓ V) y) :
    ∃ x, IsRegularTuple V x ∧ IsRegularTuple U (y + M.mulVec x) := by
  have hu : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
  have hv : Nonempty V := ⟨⟨_, hne.some.2.2⟩⟩
  obtain ⟨s, hs⟩ := exists_gluedTuple (U := U) (V := V) (M := M) hne (N.mulVec y)
    (regularTuple_mono inf_le_left (hy.mulVec hn)) (by
      rw [Matrix.mulVec_mulVec, hmn, Matrix.one_mulVec]
      exact regularTuple_mono inf_le_left hy)
  obtain ⟨⟨a, b⟩, hab⟩ := (show (s : sectionsK f (gluedSheaf U V M) (U ⊓ V)) ∈
    LinearMap.range (cechMap f (gluedSheaf U V M) U V) by rw [h]; trivial)
  let a' : Γ(gluedSheaf U V M, U) := a
  let b' : Γ(gluedSheaf U V M, V) := b
  have he : gluedTuple hu a' - gluedTuple hv b' = N.mulVec y := by
    have h1 := tuple_cech f (M := M) hne a b
    rw [hab] at h1
    exact h1.symm.trans hs
  have h2 := congrArg M.mulVec he
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hmn, Matrix.one_mulVec] at h2
  refine ⟨gluedTuple hv b', regularTuple_mono (le_inf le_rfl le_rfl) (b'.2 hv).1, ?_⟩
  rw [← h2, sub_add_cancel]
  exact regularTuple_mono (le_inf le_rfl le_rfl) (a'.2 hu).2

variable [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

omit [SmoothOfRelativeDimension 1 f] in
-- Čech vanishing in terms of the matrix over the chart rings.
theorem chart_vanishing_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hne : Nonempty (U ⊓ V : X.Opens)) (hM : IsVectorBundle (gluedSheaf U V M) r)
    (N : Matrix (Fin r) (Fin r) X.functionField) (hmn : M * N = 1)
    (hm : ∀ i j, IsRegularOn (U ⊓ V) (M i j)) (hn : ∀ i j, IsRegularOn (U ⊓ V) (N i j)) :
    Module.finrank k (cohomology f (gluedSheaf U V M) 1) = 0 ↔
      ∀ y ∈ Πₛ[r] (chartRings f hf U V).C, ∃ x ∈ Πₛ[r] (chartRings f hf U V).B,
        y + M.mulVec x ∈ Πₛ[r] (chartRings f hf U V).A := by
  obtain ⟨e⟩ :=
    nonempty_cohomology_one_equiv_cech f (gluedSheaf U V M) (vb_isQuasicoherent hM) hU hV hUV
  have hfd := finiteDimensional_cohomology f hM le_rfl
  have hfd' := LinearEquiv.finiteDimensional e
  rw [e.finrank_eq, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
  simp only [Submodule.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun h ↦ splitting_of_range_cech f hne N hmn hn h,
    fun h ↦ range_cech_of_splitting f hne hm h⟩

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
