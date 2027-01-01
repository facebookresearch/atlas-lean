/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FieldEtaleSplitting
public import MathlibExt.AlgebraicGeometry.FieldEtaleGerms
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Simultaneous refinement of étale covers over a finite field extension

At a geometric lift of an étale test, a covering sieve after base change to
a finite extension admits a disjoint refinement after just one pointed
refinement of the original test. The cover can depend on the section.
-/

set_option backward.isDefEq.respectTransparency false
public section
namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality

variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Module.Finite k L]
  [Algebra k Ω] [IsAlgClosed Ω]

local notation "ιₗ" => Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω)

private theorem refineSieveAt (s : ιₗ) {U : (Spec (.of L)).Etale}
    (R : Sieve U) (hR : R ∈ (Spec (.of L)).smallEtaleTopology U) (t : GeometricLift s.val U) :
    ∃ F : IntermediateField k Ω, Module.Finite k F ∧ Algebra.IsSeparable k F ∧
      ∀ (C : (Spec (.of L)).Etale) (d : C ⟶ U),
        (∃ (H : Type) (_ : Field H), Nonempty (Spec (.of H) ≅ C.left)) →
        ∀ (v : Spec (.of Ω) ⟶ C.left), v ≫ d.left = t.left →
        ∀ (b : C.left ⟶ Spec (.of F)), v ≫ b = Spec.algebraMap F Ω → R.arrows d := by
  obtain ⟨W, i, hi, z, hz⟩ := (Scheme.pointSmallEtale s.val).jointly_surjective R hR t
  let σ : L →ₐ[k] Ω := Spec.homEquivAlgHom s
  let : Algebra L Ω := σ.toRingHom.toAlgebra
  have : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  have hs : Spec.algebraMap L Ω = s.val := Spec.map_preimage _
  have hz' : z.left ≫ W.hom = Spec.algebraMap L Ω := z.w.trans hs.symm
  obtain ⟨F, hf, hsep, h⟩ := fieldEtaleDescent k L Ω W z.left hz'
  refine ⟨F, hf, hsep, ?_⟩
  rintro C d ⟨H, _, ⟨e⟩⟩ v hv b hb
  let w := v ≫ e.inv
  have hw : w ≫ e.hom = v := by simp [w]
  have hv' : v ≫ C.hom = Spec.algebraMap L Ω := by
    rw [← MorphismProperty.Over.w d, ← Category.assoc, hv, hs]
    exact t.w
  obtain ⟨g, hg⟩ := h H w (e.hom ≫ C.hom) (by rw [← Category.assoc, hw, hv'])
    (e.hom ≫ b) (by rw [← Category.assoc, hw, hb])
  have : Epi w := Flat.epi_of_flat_of_surjective _
  have : Epi v := by rw [← hw]; infer_instance
  let q : C ⟶ W := MorphismProperty.Over.homMk (e.inv ≫ g) (by
    apply (cancel_epi v).mp
    rw [← Category.assoc, ← Category.assoc, hg]
    exact hz'.trans hv'.symm)
  have hq : q ≫ i = d := by
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_epi v).mp
    change v ≫ (e.inv ≫ g) ≫ i.left = _
    rw [← Category.assoc, ← Category.assoc, hg, hv]
    exact congrArg Over.Hom.left hz
  exact hq ▸ R.downward_closed hi q

/-- Given a finite field extension L/k, a geometric lift over an étale k-test
U, and a covering sieve on its base change to L, one pointed refinement of U
suffices to refine the sieve on a disjoint open cover. Each geometric point of
the new base change factors through exactly one member. -/
theorem simultaneousFieldRefinement {U : (Spec (.of k)).Etale}
    (t : GeometricLift (Spec.algebraMap k Ω) U)
    (R : Sieve ((baseChange (Spec.algebraMap k L)).obj U))
    (hR : R ∈ (Spec (.of L)).smallEtaleTopology _) :
    ∃ (V : (Spec (.of k)).Etale) (a : V ⟶ U) (v : Spec (.of Ω) ⟶ V.left),
      v ≫ a.left = t.left ∧
      ∃ (C : ιₗ → (Spec (.of L)).Etale)
        (d : ∀ s, C s ⟶ (baseChange (Spec.algebraMap k L)).obj V),
        (∀ s, IsOpenImmersion (d s).left) ∧
        (∀ (B : Type) [Field B] [IsAlgClosed B]
          (z : Spec (.of B) ⟶ ((baseChange (Spec.algebraMap k L)).obj V).left),
          ∃! i, ∃ w : Spec (.of B) ⟶ (C i).left, w ≫ (d i).left = z) ∧
        (∀ s, R.arrows (d s ≫ (baseChange (Spec.algebraMap k L)).map a)) := by
  let f := Spec.algebraMap k L
  let p := Spec.algebraMap k Ω
  have : Finite ιₗ := Finite.of_equiv _
    (Spec.homEquivAlgHom (R := k) (A := L) (B := Ω)).symm
  choose F hf hs hF using fun s : ιₗ => refineSieveAt s R hR (pulledLift f p s U t)
  obtain ⟨V, hfin, hsep, hFV', a, hv, hD⟩ := pointedSplittingField L t (⨆ s, F s)
  let W := @Scheme.Etale.mk _ _ (Spec.algebraMap k V) (etaleSpecOfSeparable k V)
  choose b ht hb using hD
  obtain ⟨C, d, hopen, hfield, hs', hlabels⟩ := fieldComponents V b ht hb
  refine ⟨W, a, Spec.algebraMap V Ω, hv, C, d, hopen, ?_, ?_⟩
  · intro B _ _ z
    let y := z ≫ pullback.fst W.hom f
    let q := y ≫ W.hom
    let l : Lifts f q :=
      ⟨z ≫ pullback.snd W.hom f, by rw [Category.assoc, ← pullback.condition, ← Category.assoc]⟩
    let y' : GeometricLift q W := Over.homMk y
    have hz : (pulledLift f q l W y').left = z := by
      change pullback.lift y l.val _ = z
      exact pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    obtain ⟨e, h⟩ := hlabels B q y'
    rw [← hz]
    exact ⟨e.symm l, (h _ _).mpr (e.apply_symm_apply l).symm,
      fun s h' => e.injective (((h s l).mp h').symm.trans (e.apply_symm_apply l).symm)⟩
  · intro s
    obtain ⟨v, h₁, h₂⟩ := hs' s
    have hFV : F s ≤ V := (le_iSup F s).trans hFV'
    let j := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hFV).toRingHom)
    refine hF s _ _ (hfield s) v ?_ ((d s).left ≫ pullback.fst W.hom f ≫ j) ?_
    · change v ≫ (d s).left ≫ ((baseChange f).map a).left =
        (pulledLift f p s U t).left
      apply pullback.hom_ext
      · have hh : ((baseChange f).map a).left ≫ pullback.fst U.hom f =
            pullback.fst W.hom f ≫ a.left := pullback.lift_fst _ _ _
        rw [Category.assoc, Category.assoc, hh, reassoc_of% h₁,
          show (pulledLift f p s U t).left ≫ pullback.fst U.hom f = t.left from
            pullback.lift_fst _ _ _]
        exact hv
      · have hh : ((baseChange f).map a).left ≫ pullback.snd U.hom f =
            pullback.snd W.hom f := pullback.lift_snd _ _ _
        rw [Category.assoc, Category.assoc, hh, h₂]
        exact (pullback.lift_snd _ _ _).symm
    · rw [reassoc_of% h₁]
      exact (Spec.map_comp _ _).symm

open _root_.Opposite
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

/-- For a finite extension L/k and an epimorphism of coefficient sheaves on
Spec L, every target section over the base change of an étale k-test lifts
after a single pointed refinement of that test at any lift from an
algebraically closed field Ω over k. -/
theorem fieldEpiLift {U : (Spec (.of k)).Etale}
    (t : GeometricLift (Spec.algebraMap k Ω) U)
    {F G : Coefficients (Spec (.of L))} (g : F ⟶ G) [Epi g]
    (x : G.obj.obj (op ((baseChange (Spec.algebraMap k L)).obj U))) :
    ∃ (V : (Spec (.of k)).Etale) (a : V ⟶ U) (v : Spec (.of Ω) ⟶ V.left),
      v ≫ a.left = t.left ∧ ∃ y, g.hom.app _ y =
        G.obj.map ((baseChange (Spec.algebraMap k L)).map a).op x := by
  let f := Spec.algebraMap k L
  have : Presheaf.IsLocallySurjective (Spec (.of L)).smallEtaleTopology g.hom :=
    (Sheaf.isLocallySurjective_iff_epi' _ g).mpr inferInstance
  let R := Presheaf.imageSieve g.hom (U := (baseChange f).obj U) x
  obtain ⟨V, a, v, hv, C, d, hd, hc, hr⟩ :=
    simultaneousFieldRefinement t R (Presheaf.imageSieve_mem _ _ x)
  have h (s : ιₗ) : ∃ y, g.hom.app (op (C s)) y =
      G.obj.map (d s).op (G.obj.map ((baseChange f).map a).op x) := by
    obtain ⟨y, hy⟩ := hr s
    exact ⟨y, hy.trans (by rw [op_comp, G.obj.map_comp]; rfl)⟩
  choose y hy using h
  obtain ⟨w, hw, _⟩ := glueDisjointEtaleSections F d hd hc y
  refine ⟨V, a, v, hv, w, ?_⟩
  have hu := glueDisjointEtaleSections G d hd hc
    (fun s => G.obj.map (d s).op (G.obj.map ((baseChange f).map a).op x))
  apply hu.unique _ (fun _ => rfl)
  intro s
  rw [← g.hom.naturality_apply, hw, hy]

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
