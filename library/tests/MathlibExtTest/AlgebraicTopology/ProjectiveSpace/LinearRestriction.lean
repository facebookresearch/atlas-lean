/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.LinearRestriction
import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Data.ZMod.Basic

/-! # A change of projective coordinates with a singular real midpoint -/

open Function Set CategoryTheory AlgebraicTopology Complex.LinearPencil
open scoped LinearAlgebra.Projectivization unitInterval

noncomputable section
namespace ProjectiveRestrictionTest

private abbrev E := Fin 2 → ℂ
private abbrev f : E →ₗ[ℂ] E := LinearMap.id
private def g : E →ₗ[ℂ] E := LinearMap.pi fun i =>
  if i = 0 then -(LinearMap.proj i) else LinearMap.proj i
private lemma g_apply (v : E) (i : Fin 2) : g v i = if i = 0 then -v i else v i := by
  by_cases h : i = 0 <;> simp [g, h]
private lemma hg : Injective g := by
  intro v w h; ext i; have he := congrFun h i
  by_cases hi : i = 0 <;> simpa [g_apply, hi] using he
private abbrev first : E := ![1, 0]
private abbrev both : E := ![1, 1]
private lemma first_ne : first ≠ 0 := fun h => one_ne_zero (congrFun h 0)
private lemma both_ne : both ≠ 0 := fun h => one_ne_zero (congrFun h 0)
private abbrev mark := Projectivization.mk ℂ first first_ne
private abbrev other := Projectivization.mk ℂ both both_ne
private lemma mov : projectiveMap g hg other ≠ other := by
  intro h; obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h₀ := congrFun hb 0; have h₁ := congrFun hb 1
  change b * 1 = g both 0 at h₀; change b * 1 = g both 1 at h₁
  simp [g_apply, both] at h₀ h₁; norm_num [h₁] at h₀
private lemma fixed : projectiveMap f injective_id mark = projectiveMap g hg mark := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr; use -1
  ext i; fin_cases i <;> simp [first, f, g]

-- Over the marked line the maps coincide only after projectivization. They genuinely differ
-- elsewhere, and the real straight-line interpolation kills the nonzero first basis vector.
example : g first ≠ f first ∧ projectiveMap g hg other ≠ other ∧
    {z : ℂ | ¬Injective (AffineMap.lineMap f g z)} = {(1 / 2 : ℂ)} := by
  refine ⟨fun h => ?_, mov, ?_⟩
  · have e := congrFun h 0; change g first 0 = 1 at e; norm_num [g_apply, first] at e
  · ext z; change ¬Injective (AffineMap.lineMap f g z) ↔ z = 1 / 2
    constructor
    · intro hn; by_contra h
      apply hn; apply (injective_iff_map_eq_zero _).mpr
      intro v hv; ext i; have e := congrFun hv i
      change z * (g v i - v i) + v i = 0 at e
      rw [g_apply] at e; split_ifs at e with hi
      · have prod : (1 - 2 * z) * v i = 0 := by linear_combination e
        exact (mul_eq_zero.mp prod).resolve_left (fun hz => h (by linear_combination -hz / 2))
      · simpa using e
    · rintro rfl hinj; apply first_ne
      apply hinj; rw [map_zero]; ext i
      change (1 / 2 : ℂ) * (g first i - first i) + first i = 0
      fin_cases i <;> norm_num [g_apply, first]

example : ∃ H : (projectiveMap f injective_id).Homotopy (projectiveMap g hg),
    (∀ t, H (t, mark) = mark) ∧ H (1, other) ≠ other := by
  let H := (homotopicRel_coincidence f g injective_id hg).some
  refine ⟨H.toHomotopy, fun t => ?_, ?_⟩
  · exact (H.eq_fst t fixed).trans (congrFun Projectivization.map_id mark)
  · rw [H.toHomotopy.apply_one]; exact mov

-- In sphere coordinates the nonidentity involution acts as +1, not −1, on an actual class
-- of order four. No assumed projective ring computation or choice of complex orientation.
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev X := TopCat.of (ℙ ℂ E)
private abbrev sphereCoordinate : X ≅ TopCat.sphere.{0} 2 := TopCat.isoOfHomeo
  (Projectivization.complexProjectiveLineHomeomorphSphere.trans Homeomorph.ulift.symm)
private abbrev absH := (singularHomologyFunctor AddCommGrpCat.{0} 2).obj G
private abbrev coord : absH.obj X ≅ G := absH.mapIso sphereCoordinate ≪≫
  sphereHomologyDiagonalIso G 2 (by decide)

example : let a := coord.inv (1 : ZMod 4)
    coord.hom (absH.map (TopCat.ofHom (projectiveMap g hg)) a) = (1 : ZMod 4) ∧
      (1 : ZMod 4) ≠ -1 := by
  intro a
  let H : TopCat.Homotopy (TopCat.ofHom (projectiveMap f injective_id))
      (TopCat.ofHom (projectiveMap g hg)) := (projective_homotopy f g injective_id hg).choose
  have he : TopCat.ofHom (projectiveMap f injective_id) = 𝟙 X := by
    ext x; exact congrFun Projectivization.map_id x
  have h : absH.map (TopCat.ofHom (projectiveMap g hg)) = 𝟙 _ :=
    (H.congr_homologyMap_singularChainComplexFunctor G 2).symm.trans (he ▸ absH.map_id X)
  rw [h]; exact ⟨Iso.inv_hom_id_apply coord _, by decide⟩

-- Actual local-cohomology pullbacks at the marked line (not at a line moved by the involution).
example : let A : Set (ℙ ℂ E) := {mark}
    let T := (projectiveMap f injective_id '' A)ᶜ
    ∃ (h₀ : MapsTo (projectiveMap f injective_id) Aᶜ T) (h₁ : MapsTo (projectiveMap g hg) Aᶜ T),
      (relativeSingularCohomologyFunctor G 2).map (mapPair Aᶜ T f injective_id h₀).op =
        (relativeSingularCohomologyFunctor G 2).map (mapPair Aᶜ T g hg h₁).op := by
  intro A T
  exact supported_pullback_eq f g injective_id hg A
    (by intro x hx; obtain rfl := hx; exact fixed) G 2

-- Plane sections with different images even on the support. The real midpoint still
-- embeds the entire source, but its image lies in the hyperplane: injectivity alone
-- would not define the supported cohomology comparison.
private abbrev u : E →ₗ[ℂ] ℂ := LinearMap.proj 0
private abbrev v : E →ₗ[ℂ] ℂ := LinearMap.proj 1
private abbrev j : E →ₗ[ℂ] E × ℂ := f.prod v
private abbrev shear : E →ₗ[ℂ] E := LinearMap.pi fun i => if i = 0 then u else v + u
private abbrev k : E →ₗ[ℂ] E × ℂ := shear.prod (-v)
private abbrev B := LinearMap.ker (LinearMap.snd ℂ E ℂ)
private abbrev U := LinearMap.ker v
private lemma hj : Injective j := fun _ _ h => congrArg Prod.fst h
private lemma hk : Injective k := by
  intro x y h
  have h₀ : x 0 = y 0 := congrArg (fun a : E × ℂ => a.1 0) h
  have h₁ : -x 1 = -y 1 := congrArg Prod.snd h
  ext i; fin_cases i
  · exact h₀
  · exact neg_inj.mp h₁
private lemma j_comap : B.comap j = U := by ext x; rfl
private lemma k_comap : B.comap k = U := by
  ext x; change -x 1 = 0 ↔ x 1 = 0; simp
private abbrev mid := AffineMap.lineMap j k (1 / 2 : ℂ)

example : Injective mid ∧ B.comap mid = ⊤ ∧ U ≠ ⊤ ∧
    projectiveMap j hj mark ≠ projectiveMap k hk mark := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h₀ := congrArg (fun a : E × ℂ => a.1 0) hx
    have h₁ := congrArg (fun a : E × ℂ => a.1 1) hx
    change 1 / 2 * (x 0 - x 0) + x 0 = 0 at h₀
    change 1 / 2 * ((x 1 + x 0) - x 1) + x 1 = 0 at h₁
    ext i; fin_cases i
    · simpa using h₀
    · change x 1 = 0; linear_combination h₁ - h₀ / 2
  · apply top_unique; intro x _; change 1 / 2 * (-x 1 - x 1) + x 1 = 0; ring
  · intro h; have H : both ∈ U := h ▸ Submodule.mem_top; exact one_ne_zero H
  · intro h; obtain ⟨c, he⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h.symm
    have e := congrArg (fun a : E × ℂ => a.1 1) he
    change c * 0 = 0 + 1 at e; norm_num at e

example : let S := (U.projectivization : Set (ℙ ℂ E))ᶜ
    let T := (B.projectivization : Set (ℙ ℂ (E × ℂ)))ᶜ
    ∃ (aj : MapsTo (projectiveMap j hj) S T) (ak : MapsTo (projectiveMap k hk) S T),
      (relativeSingularCohomologyFunctor G 2).map (mapPair S T j hj aj).op =
        (relativeSingularCohomologyFunctor G 2).map (mapPair S T k hk ak).op :=
  linearSupport_pullback_eq j k hj hk U B j_comap k_comap G 2

-- The marked line itself moves inside the target hyperplane in the pair homotopy.
example : let A : Set (ℙ ℂ E) := {mark}
    ∃ (aj : MapsTo (projectiveMap j hj) A B.projectivization)
      (ak : MapsTo (projectiveMap k hk) A B.projectivization),
      Nonempty (TopPair.Homotopy (mapPair A B.projectivization j hj aj)
        (mapPair A B.projectivization k hk ak)) := by
  intro A
  have aj : MapsTo (projectiveMap j hj) A B.projectivization := by
    intro x hx; obtain rfl := hx; exact (B.mk_mem_projectivization_iff _).mpr (by rfl)
  have ak : MapsTo (projectiveMap k hk) A B.projectivization := by
    intro x hx; obtain rfl := hx; apply (B.mk_mem_projectivization_iff _).mpr
    change -(0 : ℂ) = 0; exact neg_zero
  exact ⟨aj, ak, ⟨projectivePairHomotopy j k hj hk A B aj ak⟩⟩

-- The integral degree-two restriction is independent of these two different projective lines.
example : let H := singularCohomologyFunctor (AddCommGrpCat.of ℤ) 2
    H.map (TopCat.ofHom (projectiveMap j hj)).op = H.map (TopCat.ofHom (projectiveMap k hk)).op :=
  projective_pullback_eq j k hj hk _ 2

end ProjectiveRestrictionTest
