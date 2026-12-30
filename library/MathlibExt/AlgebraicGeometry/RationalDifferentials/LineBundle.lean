/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RationalDifferentials.LocallyConstant
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.ProjectiveLineSystems
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import MathlibExt.AlgebraicGeometry.CurveAdeles.Degree
import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.Modules.PullbackStalk
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Logarithmic differentials of line bundles and degrees on curves

Let `X` be an integral scheme, locally of finite presentation over a field `k`, with function field
`K`. Rational functions that express local generators of a line bundle on `X` in terms of one of
them have logarithmic differentials in `Ω[K⁄k]` that are locally constant modulo regular
differentials. A linear relation over `k` between these families, for several line bundles, modulo
the constant families holds in `k` between the degrees of the pullbacks of the line bundles to any
integral proper curve over `X` whose generic point maps into the smooth locus of `X` over `k`, hence
to every integral proper curve over `X` when `X` is smooth over `k`.

## Main results

* `MathlibExt.AlgebraicGeometry.exists_isLocallyConstantModRegular_lineBundle_of_mem_smoothLocus`:
  the existence of families of differentials with these two properties, for the curves whose
  generic point maps into the smooth locus.
* `MathlibExt.AlgebraicGeometry.exists_isLocallyConstantModRegular_lineBundle`: the same for a
  smooth `X` and every integral proper curve.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace KaehlerDifferential Module Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems (LineBundle)
open CurveAdeles

universe u

namespace MathlibExt.AlgebraicGeometry

/-- Sections of a sheaf of modules near each point that are frames there. -/
structure LocalGenerators {X : Scheme.{u}} (L : X.Modules) where
  /-- The neighbourhood of a point. -/
  W : X → X.Opens
  mem : ∀ x, x ∈ W x
  /-- The section on the neighbourhood of a point. -/
  s : ∀ x, Γ(L, W x)
  isFrameOn : ∀ x, Scheme.Modules.IsFrameOn (s x) (W x)

theorem nonempty_localGenerators {X : Scheme.{u}} {L : X.Modules} (hL : IsLineBundle L) :
    Nonempty (LocalGenerators L) := by
  choose W hW e using hL
  choose s hs using fun x ↦ Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit (W x) (e x).some
  exact ⟨⟨W, hW, s, hs⟩⟩

namespace LocalGenerators

section Basic

variable {X : Scheme.{u}} {L : X.Modules} (G : LocalGenerators L)

theorem existsUnique {x y : X} (hy : y ∈ G.W x) (m : L.presheaf.stalk y) :
    ∃! r : X.presheaf.stalk y, r • L.presheaf.germ (G.W x) y hy (G.s x) = m :=
  Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq L (G.s x)
    (fun _ hW ↦ (G.isFrameOn x).existsUnique hW hW) hy m

theorem span_germ {x y : X} (hy : y ∈ G.W x) :
    Submodule.span (X.presheaf.stalk y) {L.presheaf.germ (G.W x) y hy (G.s x)} = ⊤ :=
  eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr (G.existsUnique hy m).exists

/-- On the intersection of their domains, two of the sections differ by an invertible function. -/
theorem exists_isUnit (x x' : X) : ∃ g : Γ(X, G.W x ⊓ G.W x'), IsUnit g ∧
    ∀ y (hy : y ∈ G.W x ⊓ G.W x'), X.presheaf.germ _ y hy g •
      L.presheaf.germ (G.W x) y hy.1 (G.s x) = L.presheaf.germ (G.W x') y hy.2 (G.s x') := by
  have h := (G.isFrameOn x).existsUnique (W := G.W x ⊓ G.W x') inf_le_left inf_le_left
  have h' := (G.isFrameOn x').existsUnique (W := G.W x ⊓ G.W x') inf_le_right inf_le_right
  obtain ⟨g, hg, -⟩ := h (L.presheaf.map (homOfLE inf_le_right).op (G.s x'))
  obtain ⟨g', hg', -⟩ := h' (L.presheaf.map (homOfLE inf_le_left).op (G.s x))
  refine ⟨g, IsUnit.of_mul_eq_one_right g' ((h _).unique ?_ (one_smul _ _)), fun y hy ↦ ?_⟩
  · dsimp only at hg hg' ⊢
    rw [mul_smul, hg, hg']
  · have h1 := congrArg (L.presheaf.germ _ y hy) hg
    dsimp only at h1
    rwa [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply] at h1

end Basic

variable {X : Scheme.{u}} [IsIntegral X] {L : X.Modules} (G : LocalGenerators L)

theorem genericPoint_mem (x : X) : genericPoint X ∈ G.W x :=
  (genericPoint_specializes x).mem_open (G.W x).isOpen (G.mem x)

/-- The rational function that expresses the section near a point in terms of the section near the
generic point. -/
noncomputable def ratio (x : X) : X.functionField :=
  (G.existsUnique (G.mem (genericPoint X))
    (L.presheaf.germ (G.W x) (genericPoint X) (G.genericPoint_mem x) (G.s x))).choose

theorem ratio_smul (x : X) :
    (show X.presheaf.stalk (genericPoint X) from G.ratio x) •
      L.presheaf.germ (G.W (genericPoint X)) (genericPoint X) (G.mem _) (G.s (genericPoint X)) =
        L.presheaf.germ (G.W x) (genericPoint X) (G.genericPoint_mem x) (G.s x) :=
  (G.existsUnique (G.mem (genericPoint X))
    (L.presheaf.germ (G.W x) (genericPoint X) (G.genericPoint_mem x) (G.s x))).choose_spec.1

/-- At a common point of their domains, two of the sections differ by a unit of the local ring, and
their ratios differ by the same unit. -/
theorem exists_ratio_eq_mul {x x' y : X} (hx : y ∈ G.W x) (hx' : y ∈ G.W x') :
    ∃ r : X.presheaf.stalk y, IsUnit r ∧
      r • L.presheaf.germ (G.W x) y hx (G.s x) = L.presheaf.germ (G.W x') y hx' (G.s x') ∧
        G.ratio x' = algebraMap _ X.functionField r * G.ratio x := by
  obtain ⟨g, hg, h⟩ := G.exists_isUnit x x'
  have hη : genericPoint X ∈ G.W x ⊓ G.W x' := ⟨G.genericPoint_mem x, G.genericPoint_mem x'⟩
  have : Nonempty (G.W x ⊓ G.W x' : X.Opens) := ⟨⟨_, hη⟩⟩
  have hy : y ∈ G.W x ⊓ G.W x' := ⟨hx, hx'⟩
  refine ⟨X.presheaf.germ _ y hy g, hg.map (X.presheaf.germ _ y hy).hom, h y hy, ?_⟩
  rw [X.algebraMap_germ_eq_germToFunctionField (U := G.W x ⊓ G.W x') hy]
  refine (G.existsUnique (G.mem (genericPoint X)) (L.presheaf.germ (G.W x') (genericPoint X)
    (G.genericPoint_mem x') (G.s x'))).unique (G.ratio_smul x') ?_
  change (X.presheaf.germ (G.W x ⊓ G.W x') (genericPoint X) hη g *
    (show X.presheaf.stalk (genericPoint X) from G.ratio x)) • _ = _
  rw [mul_smul, G.ratio_smul x]
  exact h _ hη

theorem ratio_ne_zero (x : X) : G.ratio x ≠ 0 := by
  obtain ⟨r, -, -, h⟩ := G.exists_ratio_eq_mul (G.genericPoint_mem x) (G.mem (genericPoint X))
  have h1 : G.ratio (genericPoint X) = 1 :=
    (G.existsUnique (G.mem (genericPoint X)) _).unique (G.ratio_smul (genericPoint X))
      (one_smul _ _)
  intro h0
  rw [h0, mul_zero, h1] at h
  exact one_ne_zero h

end LocalGenerators

/-- The logarithmic differential of an element of a field. -/
noncomputable def dlog (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (g : K) :
    Ω[K⁄k] := g⁻¹ • D k K g

theorem dlog_mul {k K : Type*} [Field k] [Field K] [Algebra k K] {u v : K} (hu : u ≠ 0)
    (hv : v ≠ 0) : dlog k (u * v) = dlog k u + dlog k v := by
  rw [dlog, dlog, dlog, Derivation.leibniz, smul_add, smul_smul, smul_smul, add_comm]
  congr 2 <;> field_simp

/-- The logarithmic differentials of the ratios of the sections are locally constant modulo regular
differentials. -/
theorem LocalGenerators.isLocallyConstantModRegular {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
    (hf : ∀ c : k, algebraMap k X.functionField c =
      X.germToFunctionField ⊤ (globalScalarMap f c)) {L : X.Modules} (G : LocalGenerators L) :
    IsLocallyConstantModRegular hf fun x ↦ dlog k (G.ratio x) := by
  refine fun x ↦ ⟨G.W x, G.mem x, fun x' hx' ↦ ?_⟩
  obtain ⟨r, hr, -, h⟩ := G.exists_ratio_eq_mul hx' (G.mem x')
  have h0 : algebraMap _ X.functionField r ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hr.ne_zero
  dsimp only
  rw [h, dlog_mul h0 (G.ratio_ne_zero x), add_sub_cancel_right]
  exact inv_smul_D_mem_regularForms hf hr

section Transport

variable {k R K E : Type*} [Field k] [CommRing R] [Algebra k R] [Field K] [Algebra k K] [Field E]
  [Algebra k E]

/-- The map on differentials induced by a homomorphism of algebras. -/
noncomputable def mapForms {A : Type*} [CommRing A] [Algebra k A] (a : R →ₐ[k] A) :
    Ω[R⁄k] →ₗ[k] Ω[A⁄k] :=
  letI := a.toRingHom.toAlgebra
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c ↦ (a.commutes c).symm
  (KaehlerDifferential.map k k R A).restrictScalars k

theorem mapForms_D {A : Type*} [CommRing A] [Algebra k A] (a : R →ₐ[k] A) (r : R) :
    mapForms a (D k R r) = D k A (a r) := by
  let := a.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c ↦ (a.commutes c).symm
  exact KaehlerDifferential.map_D k k R A r

theorem mapForms_smul {A : Type*} [CommRing A] [Algebra k A] (a : R →ₐ[k] A) (r : R)
    (η : Ω[R⁄k]) : mapForms a (r • η) = a r • mapForms a η := by
  let := a.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c ↦ (a.commutes c).symm
  change KaehlerDifferential.map k k R A (r • η) =
    algebraMap R A r • KaehlerDifferential.map k k R A η
  rw [map_smul, algebraMap_smul]

/-- The differential whose image under a homomorphism to a field is the logarithmic differential of
the image of a unit. -/
theorem mapForms_unit_smul (a : R →ₐ[k] K) (r : Rˣ) :
    mapForms a (((r⁻¹ : Rˣ) : R) • D k R r) = dlog k (a r) := by
  rw [mapForms_smul, mapForms_D, dlog]
  congr 1
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, r.inv_mul, map_one]

/-- Regular differentials lift along a homomorphism that has compatible lifts of functions. -/
theorem exists_lift_regularForms (a : R →ₐ[k] K) (b : R →ₐ[k] E) {A : Subalgebra k K}
    {A' : Subalgebra k E} (h : ∀ g ∈ A, ∃ t, a t = g ∧ b t ∈ A') {θ : Ω[K⁄k]}
    (hθ : θ ∈ regularForms A) : ∃ η, mapForms a η = θ ∧ mapForms b η ∈ regularForms A' := by
  induction hθ using Submodule.span_induction with
  | mem θ hθ =>
    obtain ⟨g, rfl⟩ := hθ
    obtain ⟨t, ht, ht'⟩ := h g g.2
    refine ⟨D k R t, by rw [mapForms_D, ht], ?_⟩
    rw [mapForms_D]
    exact D_mem_regularForms ht'
  | zero => exact ⟨0, map_zero _, by rw [map_zero]; exact zero_mem _⟩
  | add θ θ' _ _ hθ hθ' =>
    obtain ⟨η, rfl, h1⟩ := hθ
    obtain ⟨η', rfl, h2⟩ := hθ'
    exact ⟨η + η', map_add _ _ _, by rw [map_add]; exact add_mem h1 h2⟩
  | smul g θ _ hθ =>
    obtain ⟨η, rfl, h1⟩ := hθ
    obtain ⟨t, ht, ht'⟩ := h g g.2
    refine ⟨t • η, by rw [mapForms_smul, ht]; rfl, ?_⟩
    rw [mapForms_smul]
    exact smul_mem_regularForms ht' h1

/-- A relation between logarithmic differentials modulo regular ones is transported by a
homomorphism from a ring whose differentials embed in those of a field. -/
theorem exists_sub_mem_of_relation {J Z : Type*} (s : Finset J) (c : J → k) (a : R →ₐ[k] K)
    (b : R →ₐ[k] E) (ha : Function.Injective (mapForms a)) {A : Z → Subalgebra k K}
    {A' : Z → Subalgebra k E} (h : ∀ z, ∀ g ∈ A z, ∃ t, a t = g ∧ b t ∈ A' z) (z₀ : Z)
    (w : J → Z → Rˣ) (p : J → Z → Ω[K⁄k])
    (hp : ∀ j z, p j z = dlog k (a (w j z)) + p j z₀) {v : Ω[K⁄k]}
    (hv : ∀ z, ∑ j ∈ s, c j • p j z - v ∈ regularForms (A z)) :
    ∃ ω : Ω[E⁄k], ∀ z, ∑ j ∈ s, c j • dlog k (b (w j z)) - ω ∈ regularForms (A' z) := by
  choose η hη hη' using fun z ↦ exists_lift_regularForms a b (h z) (hv z)
  refine ⟨-mapForms b (η z₀), fun z ↦ ?_⟩
  have h1 : ∑ j ∈ s, c j • (((w j z)⁻¹ : Rˣ) : R) • D k R (w j z : R) = η z - η z₀ := by
    refine ha ?_
    rw [map_sub, hη, hη, map_sum, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, mapForms_unit_smul, hp j z, ← smul_sub, add_sub_cancel_right]
  have h2 := congrArg (mapForms b) h1
  rw [map_sub, map_sum] at h2
  simp only [map_smul, mapForms_unit_smul] at h2
  rw [h2, sub_neg_eq_add, sub_add_cancel]
  exact hη' z

end Transport

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

/-- The structure of algebra on a stalk induced by the structure morphism. -/
@[reducible] noncomputable def stalkAlgebra (f : X ⟶ Spec (.of k)) (x : X) :
    Algebra k (X.presheaf.stalk x) :=
  ((X.presheaf.germ ⊤ x trivial).hom.comp (globalScalarMap f)).toAlgebra

/-- The map from a stalk to the function field, as a homomorphism of algebras. -/
noncomputable def stalkToFunctionField (x : X) :
    letI := stalkAlgebra f x
    X.presheaf.stalk x →ₐ[k] X.functionField :=
  letI := stalkAlgebra f x
  { algebraMap (X.presheaf.stalk x) X.functionField with
    commutes' := fun c ↦ (X.algebraMap_germ_eq_germToFunctionField (U := ⊤) trivial _).trans
      (hf c).symm }

variable {S : Scheme.{u}} [IsIntegral S] [Algebra k S.functionField] {γ : S ⟶ X}
  (hg : ∀ c : k, algebraMap k S.functionField c =
    S.germToFunctionField ⊤ (globalScalarMap (γ ≫ f) c))

/-- The map from the stalk at the image of the generic point to the function field of the source, as
a homomorphism of algebras. -/
noncomputable def stalkToSource :
    letI := stalkAlgebra f (γ (genericPoint S))
    X.presheaf.stalk (γ (genericPoint S)) →ₐ[k] S.functionField :=
  letI := stalkAlgebra f (γ (genericPoint S))
  { (γ.stalkMap (genericPoint S)).hom with
    commutes' := fun c ↦ by
      rw [hg c, CurveCohomologyCalculus.globalScalarMap_comp]
      exact γ.germ_stalkMap_apply ⊤ (genericPoint S) trivial _ }

/-- A function regular at `γ x` comes from the stalk at the image of the generic point, and its
pullback is regular at `x`. -/
theorem exists_lift_localRings (x : S) {h : X.functionField} (hh : h ∈ localRings hf (γ x)) :
    letI := stalkAlgebra f (γ (genericPoint S))
    ∃ t : X.presheaf.stalk (γ (genericPoint S)), stalkToFunctionField hf _ t = h ∧
      stalkToSource hg t ∈ localRings hg x := by
  obtain ⟨r, rfl⟩ := hh
  have hs := (genericPoint_specializes x).map γ.continuous
  refine ⟨X.presheaf.stalkSpecializes hs r, ?_, γ.stalkMap x r, ?_⟩
  · exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf
      (genericPoint_specializes (γ (genericPoint S))) hs r
  · exact (γ.stalkSpecializes_stalkMap_apply (genericPoint S) x (genericPoint_specializes x) r).symm

variable {L : X.Modules} (G : LocalGenerators L)

omit [IsIntegral X] in
theorem LocalGenerators.image_genericPoint_mem (x : S) :
    γ (genericPoint S) ∈ G.W (γ x) :=
  ((genericPoint_specializes x).map γ.continuous).mem_open (G.W (γ x)).isOpen (G.mem (γ x))

omit [Algebra k X.functionField] in
/-- The degree of the pullback of a line bundle to a curve is the degree of an idele whose values
are, up to a constant, the pullbacks of the units that relate the local generators to the one near
the image of the generic point. -/
theorem LocalGenerators.exists_idele [IsProperCurve (γ ≫ f)] (hL : IsLineBundle L) :
    ∃ (w : S → (X.presheaf.stalk (γ (genericPoint S)))ˣ) (κ : S.functionField)
      (a : (adeles (localRings hg))ˣ), κ ≠ 0 ∧
        (∀ x, G.ratio (γ x) = algebraMap _ X.functionField
          (w x : X.presheaf.stalk (γ (genericPoint S))) * G.ratio (γ (genericPoint S))) ∧
        (∀ x, (a : adeles (localRings hg)).1 x =
          γ.stalkMap (genericPoint S) (w x : X.presheaf.stalk (γ (genericPoint S))) * κ) ∧
        degree (γ ≫ f) ((Scheme.Modules.pullback γ).obj L) (hL.pullback γ) =
          ((isAdelic_localRings hg).degree a).toAdd := by
  choose w hw hwG hwr using fun x : S ↦
    G.exists_ratio_eq_mul (G.mem (γ (genericPoint S))) (G.image_genericPoint_mem (γ := γ) x)
  let M := (Scheme.Modules.pullback γ).obj L
  let e : ∀ x, M.presheaf.stalk x := fun x ↦ M.presheaf.germ (γ ⁻¹ᵁ G.W (γ x)) x (G.mem (γ x))
    (ModuleTensorPullbackSections.localPullback γ L (G.W (γ x)) (G.s (γ x)))
  obtain ⟨c, a, ha, hdeg⟩ := exists_degree_eq hg (hL.pullback γ) e fun x ↦
    Scheme.Modules.span_germ_localPullback_eq_top γ L x (G.mem (γ x)) (G.s (γ x))
      (G.span_germ (G.mem (γ x)))
  refine ⟨fun x ↦ (hw x).unit, (a : adeles (localRings hg)).1 (genericPoint S), a, ?_, fun x ↦ ?_,
    fun x ↦ ?_, hdeg⟩
  · intro h
    have h1 := congrFun (congrArg Subtype.val a.mul_inv) (genericPoint S)
    have h2 : (a : adeles (localRings hg)).1 (genericPoint S) *
        ((a⁻¹ : (adeles (localRings hg))ˣ) : adeles (localRings hg)).1 (genericPoint S) = 1 := h1
    rw [h, zero_mul] at h2
    exact zero_ne_one h2
  · exact hwr x
  · have h1 := Scheme.Modules.stalkMap_smul_germ_localPullback γ L (genericPoint S)
      (G.mem (γ (genericPoint S))) (G.image_genericPoint_mem (γ := γ) x)
      (G.s (γ (genericPoint S))) (G.s (γ x)) (w x) (hwG x)
    have h2 : ∀ x, (a : adeles (localRings hg)).1 x =
        c (M.presheaf.germ (γ ⁻¹ᵁ G.W (γ x)) (genericPoint S) (G.image_genericPoint_mem (γ := γ) x)
          (ModuleTensorPullbackSections.localPullback γ L (G.W (γ x)) (G.s (γ x)))) := fun x ↦
      (ha x).trans (congrArg c (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _))
    rw [h2 x, h2 (genericPoint S), ← h1]
    exact c.map_smul _ _

/-- A relation between the logarithmic differentials of the ratios of line bundles, modulo regular
differentials and a constant one, pulls back to a relation between the logarithmic differentials of
the pullbacks of the units that relate the local generators. -/
theorem exists_sub_mem_regularForms_source {J : Type*} (s : Finset J) (c : J → k)
    {L : J → X.Modules} (G : ∀ j, LocalGenerators (L j)) {v : Ω[X.functionField⁄k]}
    (hv : ∀ x, ∑ j ∈ s, c j • dlog k ((G j).ratio x) - v ∈ regularForms (localRings hf x))
    (hinj : letI := stalkAlgebra f (γ (genericPoint S))
      Function.Injective (mapForms (stalkToFunctionField hf (γ (genericPoint S)))))
    (w : J → S → (X.presheaf.stalk (γ (genericPoint S)))ˣ)
    (hw : ∀ j x, (G j).ratio (γ x) = algebraMap _ X.functionField
      (w j x : X.presheaf.stalk (γ (genericPoint S))) * (G j).ratio (γ (genericPoint S))) :
    ∃ ω, ∀ x, ∑ j ∈ s, c j • dlog k (γ.stalkMap (genericPoint S)
      (w j x : X.presheaf.stalk (γ (genericPoint S)))) - ω ∈ regularForms (localRings hg x) := by
  let := stalkAlgebra f (γ (genericPoint S))
  have hw0 : ∀ j x, algebraMap _ X.functionField
      (w j x : X.presheaf.stalk (γ (genericPoint S))) ≠ 0 := fun j x ↦ by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact (w j x).ne_zero
  have hp : ∀ j x, dlog k ((G j).ratio (γ x)) =
      dlog k (stalkToFunctionField hf (γ (genericPoint S)) (w j x)) +
        dlog k ((G j).ratio (γ (genericPoint S))) := fun j x ↦
    (congrArg (dlog k) (hw j x)).trans (dlog_mul (hw0 j x) ((G j).ratio_ne_zero _))
  exact exists_sub_mem_of_relation s c (stalkToFunctionField hf (γ (genericPoint S)))
    (stalkToSource hg) hinj (A := fun x : S ↦ localRings hf (γ x)) (A' := localRings hg)
    (fun x h hh ↦ exists_lift_localRings hf hg x hh) (genericPoint S) w
    (fun j x ↦ dlog k ((G j).ratio (γ x))) hp (fun x ↦ hv (γ x))

omit [Algebra k S.functionField] in
/-- A relation over `k` between the logarithmic differentials of the ratios of line bundles, modulo
regular differentials and a constant one, holds in `k` between the degrees of their pullbacks to a
curve. -/
theorem sum_mul_degree_pullback_eq_zero [IsProperCurve (γ ≫ f)] {J : Type*} (s : Finset J)
    (c : J → k) {L : J → X.Modules} (hL : ∀ j, IsLineBundle (L j))
    (G : ∀ j, LocalGenerators (L j)) {v : Ω[X.functionField⁄k]}
    (hv : ∀ x, ∑ j ∈ s, c j • dlog k ((G j).ratio x) - v ∈ regularForms (localRings hf x))
    (hinj : letI := stalkAlgebra f (γ (genericPoint S))
      Function.Injective (mapForms (stalkToFunctionField hf (γ (genericPoint S))))) :
    ∑ j ∈ s, c j * (degree (γ ≫ f) ((Scheme.Modules.pullback γ).obj (L j))
      ((hL j).pullback γ) : k) = 0 := by
  let : Algebra k S.functionField :=
    ((S.germToFunctionField ⊤).hom.comp (globalScalarMap (γ ≫ f))).toAlgebra
  have hg : ∀ c : k, algebraMap k S.functionField c =
    S.germToFunctionField ⊤ (globalScalarMap (γ ≫ f) c) := fun _ ↦ rfl
  choose w κ a hκ hratio ha hdeg using fun j ↦ (G j).exists_idele hg (hL j)
  obtain ⟨ω, hω⟩ := exists_sub_mem_regularForms_source hf hg s c G hv hinj w hratio
  have h1 : ∀ j x, dlog k ((a j : adeles (localRings hg)).1 x) =
      dlog k (γ.stalkMap (genericPoint S) (w j x : X.presheaf.stalk (γ (genericPoint S)))) +
        dlog k (κ j) := fun j x ↦ by
    have h2 : (γ.stalkMap (genericPoint S)
        (w j x : X.presheaf.stalk (γ (genericPoint S))) : S.functionField) ≠ 0 :=
      ((w j x).isUnit.map (γ.stalkMap (genericPoint S)).hom).ne_zero
    rw [ha j x]
    exact dlog_mul h2 (hκ j)
  have h3 : ∀ x, ∑ j ∈ s, c j • dlog k ((a j : adeles (localRings hg)).1 x) -
      (ω + ∑ j ∈ s, c j • dlog k (κ j)) ∈ regularForms (localRings hg x) := by
    intro x
    have h4 : ∑ j ∈ s, c j • dlog k ((a j : adeles (localRings hg)).1 x) =
        ∑ j ∈ s, c j • dlog k (γ.stalkMap (genericPoint S)
          (w j x : X.presheaf.stalk (γ (genericPoint S)))) + ∑ j ∈ s, c j • dlog k (κ j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [h1 j x, smul_add]
    rw [h4, add_sub_add_right_eq_sub]
    exact hω x
  have h := (isAdelic_localRings hg).sum_mul_degree_eq_zero s c a
    (ω + ∑ j ∈ s, c j • dlog k (κ j)) h3
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hdeg j]

end Curve

section Smooth

/-- The differentials of a formally smooth domain embed in those of its field of fractions. -/
theorem injective_mapForms_of_formallySmooth {k R K : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FormallySmooth k R] [Field K] [Algebra k K] (a : R →ₐ[k] K)
    (ha : letI := a.toRingHom.toAlgebra; IsFractionRing R K) :
    Function.Injective (mapForms a) := by
  let := a.toRingHom.toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun c ↦ (a.commutes c).symm
  have : IsFractionRing R K := ha
  rw [injective_iff_map_eq_zero]
  intro η hη
  have h : KaehlerDifferential.map k k R K η = 0 := hη
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)] at h
  obtain ⟨c, hc⟩ := h
  have : Module.Projective R Ω[R⁄k] := inferInstance
  have : Module.Flat R Ω[R⁄k] := inferInstance
  have : Module.IsTorsionFree R Ω[R⁄k] := inferInstance
  exact (smul_eq_zero.mp hc).resolve_left (nonZeroDivisors.ne_zero c.2)

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

omit [IsIntegral X] [Algebra k X.functionField] in
/-- The stalk at a point in the smooth locus over a field is formally smooth. -/
theorem formallySmooth_stalk [LocallyOfFinitePresentation f] (x : X) (hx : x ∈ f.smoothLocus) :
    letI := stalkAlgebra f x
    Algebra.FormallySmooth k (X.presheaf.stalk x) := by
  let := stalkAlgebra f x
  have h1 : (f.stalkMap x).hom.FormallySmooth := f.mem_smoothLocus.mp hx
  let ψ : k →+* (Spec (.of k)).presheaf.stalk (f x) :=
    ((Spec (.of k)).presheaf.germ ⊤ (f x) trivial).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have h2 : ψ.FormallySmooth := by
    let p : PrimeSpectrum k := f x
    have := StructureSheaf.IsLocalization.to_stalk k p
    have : Algebra.FormallySmooth k ((Spec.structureSheaf k).presheaf.stalk p) :=
      .of_isLocalization p.asIdeal.primeCompl
    exact RingHom.formallySmooth_algebraMap.mpr this
  have h3 : algebraMap k (X.presheaf.stalk x) = (f.stalkMap x).hom.comp ψ := by
    ext c
    exact (f.germ_stalkMap_apply ⊤ x trivial _).symm
  have h4 := h2.comp h1
  rw [← h3] at h4
  exact RingHom.formallySmooth_algebraMap.mp h4

/-- At a point in the smooth locus of an integral scheme over a field, the differentials of the
local ring embed in those of the function field. -/
theorem injective_mapForms_stalk [LocallyOfFinitePresentation f] (x : X) (hx : x ∈ f.smoothLocus) :
    letI := stalkAlgebra f x
    Function.Injective (mapForms (stalkToFunctionField hf x)) := by
  let := stalkAlgebra f x
  have := formallySmooth_stalk (f := f) x hx
  exact injective_mapForms_of_formallySmooth (stalkToFunctionField hf x)
    (inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField))

end Smooth

section Main

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

/-- Let `X` be an integral scheme, locally of finite presentation over a field `k`, with function
field `K`. To every line bundle `L` on `X` one can attach a family `p L` of differentials of `K`
over `k`, indexed by the points of `X` and locally constant modulo regular differentials, with the
following property. If a combination of the families `p (L j)` with coefficients `c j` in `k` is
constant modulo the differentials regular at each point of `X`, then, for every morphism `γ` to `X`
from an integral proper curve over `k` whose generic point maps into the smooth locus of `X` over
`k`, the same combination of the degrees of the pullbacks of the `L j` along `γ` is zero in `k`. -/
public theorem exists_isLocallyConstantModRegular_lineBundle_of_mem_smoothLocus
    [LocallyOfFinitePresentation f] :
    ∃ p : LineBundle X → X → Ω[X.functionField⁄k],
      (∀ L, IsLocallyConstantModRegular hf (p L)) ∧
      ∀ {n : ℕ} (c : Fin n → k) (L : Fin n → LineBundle X) (w : Ω[X.functionField⁄k]),
        (∀ x, ∑ j, c j • p (L j) x - w ∈ regularForms (localRings hf x)) →
        ∀ {S : Scheme.{u}} [IsIntegral S] (γ : S ⟶ X) [IsProperCurve (γ ≫ f)],
          γ (genericPoint S) ∈ f.smoothLocus →
          ∑ j, c j * (degree (γ ≫ f) ((Scheme.Modules.pullback γ).obj (L j).val)
            ((L j).2.pullback γ) : k) = 0 := by
  let G : ∀ L : LineBundle X, LocalGenerators L.val := fun L ↦ (nonempty_localGenerators L.2).some
  exact ⟨fun L x ↦ dlog k ((G L).ratio x), fun L ↦ (G L).isLocallyConstantModRegular hf,
    fun c L w hw S _ γ _ hγ ↦ sum_mul_degree_pullback_eq_zero hf Finset.univ c (fun j ↦ (L j).2)
      (fun j ↦ G (L j)) hw (injective_mapForms_stalk hf _ hγ)⟩

/-- Let `X` be an integral smooth scheme over a field `k`, with function field `K`. To every line
bundle `L` on `X` one can attach a family `p L` of differentials of `K` over `k`, indexed by the
points of `X` and locally constant modulo regular differentials, with the following property. If a
combination of the families `p (L j)` with coefficients `c j` in `k` is constant modulo the
differentials regular at each point of `X`, then, for every morphism `γ` to `X` from an integral
proper curve over `k`, the same combination of the degrees of the pullbacks of the `L j` along `γ`
is zero in `k`. -/
public theorem exists_isLocallyConstantModRegular_lineBundle [Smooth f] :
    ∃ p : LineBundle X → X → Ω[X.functionField⁄k],
      (∀ L, IsLocallyConstantModRegular hf (p L)) ∧
      ∀ {n : ℕ} (c : Fin n → k) (L : Fin n → LineBundle X) (w : Ω[X.functionField⁄k]),
        (∀ x, ∑ j, c j • p (L j) x - w ∈ regularForms (localRings hf x)) →
        ∀ {S : Scheme.{u}} [IsIntegral S] (γ : S ⟶ X) [IsProperCurve (γ ≫ f)],
          ∑ j, c j * (degree (γ ≫ f) ((Scheme.Modules.pullback γ).obj (L j).val)
            ((L j).2.pullback γ) : k) = 0 := by
  obtain ⟨p, hp, hdeg⟩ := exists_isLocallyConstantModRegular_lineBundle_of_mem_smoothLocus hf
  exact ⟨p, hp, fun c L w hw S _ γ _ ↦ hdeg c L w hw γ (by rw [f.smoothLocus_eq_top]; trivial)⟩

end Main

end MathlibExt.AlgebraicGeometry
