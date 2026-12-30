/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Orbit
public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Cartesian
public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Torsor

/-!
# A quotient over a given finite group torsor

Let `G → S` be finite, flat and locally of finite presentation. Given an equivariant map
from `D` to a `G`-torsor over `B`, if the composite `D → B` is affine, the quotient `D/G`
exists. Its action graph is the kernel pair of `D → D/G`, and pulling `D/G` back along
the original torsor recovers `D`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GroupTorsorGeometry
open scoped MonObj
universe u

namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient

variable {S : Scheme.{u}} {G B D : Over S} [GrpObj G] [ModObj G D]

private theorem actionSquare (τ : Torsor G B) (v : D ⟶ τ.total)
    (eqv : γ[G,D] ≫ v = (G ◁ v) ≫ γ[G,τ.total]) :
    IsPullback (snd G D).left (γ[G,D].left ≫ v.left) (v.left ≫ τ.projection.left)
      τ.projection.left := by
  have e : γ[G,D].left ≫ v.left = (G ◁ v).left ≫ γ[G,τ.total].left :=
    congrArg Over.Hom.left eqv
  rw [e]
  apply IsPullback.paste_vert _ (torsorSquare τ)
  apply IsPullback.of_bot _ (by exact (Over.whiskerLeft_left_snd v).symm)
    (IsPullback.of_hasPullback G.hom τ.total.hom).flip
  rw [Over.w, Over.whiskerLeft_left_fst]
  exact (IsPullback.of_hasPullback G.hom D.hom).flip

/-- For `G → S` finite, flat and locally of finite presentation, an equivariant map to a
`G`-torsor with affine composite to its base yields a quotient. The action graph is its kernel
pair, and the square over the torsor is cartesian. -/
theorem quotientOver (τ : Torsor G B) (v : D ⟶ τ.total)
    (eqv : γ[G,D] ≫ v = (G ◁ v) ≫ γ[G,τ.total]) [IsFinite G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] [IsAffineHom (v.left ≫ τ.projection.left)] :
    ∃ (Y : Scheme.{u}) (q : D.left ⟶ Y) (b : Y ⟶ B.left),
      IsPullback (snd G D).left γ[G,D].left q q ∧ IsPullback q v.left b τ.projection.left ∧
      Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q := by
  let s := (snd G D).left
  let t := γ[G,D].left
  let f := v.left ≫ τ.projection.left
  have E := actionSquare τ v eqv
  have invariant : s ≫ f = t ≫ f := by simpa only [Category.assoc] using E.w
  have both (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (h : P G.hom) :
      P s ∧ P t := by
    have hs : P s := MorphismProperty.pullback_snd G.hom D.hom h
    exact ⟨hs, propAction P hs⟩
  obtain ⟨finS, finT⟩ := both (@IsFinite) inferInstance
  obtain ⟨flatS, flatT⟩ := both (@Flat) inferInstance
  obtain ⟨lfpS, lfpT⟩ := both (@LocallyOfFinitePresentation) inferInstance
  have aff (x : D.left) : ∃ U : D.left.Opens, IsAffineOpen U ∧
      ∀ z : (G ⊗ D).left, s z = x → t z ∈ U := by
    obtain ⟨A, j, hj, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := f x) (U := ⊤) trivial
    exact ⟨f ⁻¹ᵁ j.opensRange, (isAffineOpen_opensRange j).preimage f, fun z hz => by
      change f (t z) ∈ Set.range j
      rw [← Scheme.Hom.comp_apply, ← invariant, Scheme.Hom.comp_apply, hz]
      exact hx⟩
  obtain ⟨Y, q, w, hfin, hfl, hfp, hsur, K, ⟨hcol⟩⟩ :=
    Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation s t
      (fun a b e₁ e₂ => E.hom_ext e₁ (by
        simpa only [← Category.assoc] using congrArg (· ≫ v.left) e₂)) (equivAction G D) aff
  obtain ⟨b, hb⟩ := Cofork.IsColimit.desc' hcol f invariant
  exact ⟨Y, q, b, K, cartesianOfKernelPair hb K E, hfl, hsur, hfp⟩

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
