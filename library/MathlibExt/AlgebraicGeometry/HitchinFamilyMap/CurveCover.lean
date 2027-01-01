/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.Rectangle
public import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.FiniteEqualizer
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Expansion on a finite trivializing cover

Let `M` be a line bundle on a proper flat complex scheme `C`, and `U` a quasi-compact,
quasi-separated open of a complex parameter scheme `T`. For any complex basis of `Γ(T, U)`,
expansion identifies finitely supported families of global sections of `M` indexed by that basis
with sections of the pullback of `M` on `C × U`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.IntegrableHiggsBundles
open MathlibExt.AlgebraicGeometry.LineBundleTensor

@[expose] public noncomputable section
namespace AlgebraicGeometry.LineSectionBaseChange

private def trivialOn {X : Scheme} (M : X.Modules) (V : X.Opens) :=
  Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ structureModule V)

private lemma trivial_mono {X : Scheme} (M : X.Modules) {V W : X.Opens} (h : W ≤ V)
    (e : trivialOn M V) : trivialOn M W := by
  obtain ⟨t⟩ := e
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M).symm ≪≫
    restrictTrivializationOfLE M h ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M ≪≫ t)⟩

private lemma finite_charts {X : Scheme} [CompactSpace X] (M : X.Modules) (hm : IsLineBundle M) :
    ∃ (s : Finset X) (V : s → X.Opens), ⊤ ≤ iSup V ∧
      ∀ i, IsAffineOpen (V i) ∧ trivialOn M (V i) := by
  classical
  have local_chart (x : X) : ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ trivialOn M V := by
    obtain ⟨W, hxW, e⟩ := hm x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    exact ⟨V, hxV, hV, trivial_mono M hVW e⟩
  choose V hx ha ht using local_chart
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (V i : Set X))
    (fun i ↦ (V i).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s, fun i ↦ V i.val, fun x _ ↦ ?_, fun i ↦ ⟨ha _, ht _⟩⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hx⟩

/-- Over a quasi-compact quasi-separated parameter open, finite sums of pulled-back sections
have unique coefficients when indexed by a complex basis of its ring of functions. -/
theorem bijective_assemble {C T : ComplexScheme} [IsProper C.hom] [Flat C.hom]
    {J : Type} (M : C.left.Modules)
    (hm : IsLineBundle M) (U : T.left.Opens) (hc : IsCompact (X := T.left) U)
    (hs : IsQuasiSeparated (α := T.left) U) :
    let _sc := (constants T U).hom.toAlgebra
    ∀ b : Module.Basis J ℂ Γ(T.left, U), Function.Bijective (assemble M ⊤ U b) := by
  intro _sc b
  have _compact : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  have _sep : C.left.IsSeparated := by
    constructor
    have w : terminal.from C.left = C.hom ≫ terminal.from _ := Subsingleton.elim _ _
    rw [w]
    infer_instance
  obtain ⟨s, V, hcov, hV⟩ := finite_charts M hm
  let F : TopCat.Sheaf Ab C.left := ⟨M.presheaf, M.isSheaf⟩
  let G := rectanglePresheaf M U
  apply bijective_of_finite_cover F V hcov G (fun W ↦ assemble M W U b)
    (fun h x ↦ assemble_res M U b h x)
  · intro i j
    exact (affine_bijective M ((hV i).1.inf (hV j).1) hc hs
      (trivial_mono M inf_le_left (hV i).2).some b).1
  · intro i
    exact affine_bijective M (hV i).1 hc hs (hV i).2.some b
  · intro a d eqn
    apply ((Scheme.Modules.pullback (fst C T)).obj M).isSheaf.section_ext
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov (show fst C T z ∈ (⊤ : C.left.Opens) from trivial))
    exact ⟨rect (V i) U, rect_mono le_top U, ⟨hi, hz.2⟩, congrFun eqn i⟩

end AlgebraicGeometry.LineSectionBaseChange
