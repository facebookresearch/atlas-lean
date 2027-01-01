/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.PullbackCarrier
import MathlibExt.AlgebraicGeometry.GroupSchemeTranslates

/-!
# Open images of homomorphisms of group schemes are closed

* `AlgebraicGeometry.isClosed_range_of_isOpen_range_of_isMonHom`: for a homomorphism `ψ : G' ⟶ G`
  of monoid schemes over a field whose target `G` is a group scheme, if the image of `ψ` is open,
  then it is closed. The case of a homomorphism of group schemes is the Stacks project's lemma.

For a point `z` outside the image `U` of `ψ`, let `V = ι⁻¹(U)` be the open set of points whose
inverse lies in `U`. The image of `Spec κ(z) ×_k V ⟶ G`, `(t, v) ↦ z(t) v`, is open
(`isOpen_range_mul_of_grpObj`), contains `z` (the identity lies in `V`), and misses `U`: if `z(t) v`
lay in `U`, then after a base change both `v⁻¹` and `z(t) v` come from `G'`, say as `ψ(g₁)` and
`ψ(g₂)`, so `z(t) = ψ(g₂) ψ(g₁) = ψ(g₂ g₁)`. No inverse in `G'` is used.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.7 (Tag 047S), for a homomorphism of
group schemes over a field; the result here contains it as the special case of a group scheme `G'`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

-- A morphism `y : S ⟶ G` over a ring `k` whose value at `p` lies in the image of the morphism `ψ`
-- lifts through `ψ` after a base change `e : S' ⟶ S` whose image contains `p`. Public for the
-- closed-immersion criterion for immersions of group schemes.
lemma exists_lift_comp_eq_of_mem_range {k : Type u} [CommRing k] {G G' : Scheme.{u}}
    {f : G ⟶ Spec (.of k)} {f' : G' ⟶ Spec (.of k)}
    (ψ : Over.mk f' ⟶ Over.mk f) {S : Over (Spec (.of k))}
    (y : S ⟶ Over.mk f) (p : S.left) (hp : y.left p ∈ Set.range ψ.left) :
    ∃ (S' : Over (Spec (.of k))) (e : S' ⟶ S) (y' : S' ⟶ Over.mk f') (p' : S'.left),
      e.left p' = p ∧ y' ≫ ψ = e ≫ y := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback x p hx
  refine ⟨Over.mk (pullback.snd ψ.left y.left ≫ S.hom), Over.homMk (pullback.snd _ _) rfl,
    Over.homMk (pullback.fst _ _) ?_, q, hq2, ?_⟩
  · have h1 : ψ.left ≫ f = f' := Over.w ψ
    have h2 : y.left ≫ f = S.hom := Over.w y
    change pullback.fst ψ.left y.left ≫ f' = pullback.snd ψ.left y.left ≫ S.hom
    refine (congrArg (pullback.fst ψ.left y.left ≫ ·) h1).symm.trans ?_
    rw [← Category.assoc, pullback.condition, Category.assoc, h2]
  · ext1
    simp [pullback.condition]

variable {k : Type u} [Field k] {G G' : Scheme.{u}} {f : G ⟶ Spec (.of k)}
  {f' : G' ⟶ Spec (.of k)} [GrpObj (Over.mk f)] [MonObj (Over.mk f')]

/-- **Open images of homomorphisms of group schemes are closed.** Let `ψ : G' ⟶ G` be a
homomorphism of monoid schemes over a field `k` whose target `G` is a group scheme (the source `G'`
need only be a monoid scheme). If the image of `ψ` is open in `G`, then it is also closed. The
Stacks project's statement, for a homomorphism of group schemes, is the special case where `G'` is
a group scheme. -/
theorem isClosed_range_of_isOpen_range_of_isMonHom (ψ : Over.mk f' ⟶ Over.mk f) [IsMonHom ψ]
    (h : IsOpen (Set.range ψ.left)) : IsClosed (Set.range ψ.left) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  let U : G.Opens := ⟨Set.range ψ.left, h⟩
  -- the open set of points whose inverse lies in the image
  let V : G.Opens := ι[Over.mk f].left ⁻¹ᵁ U
  let a : Spec (G.residueField z) ⟶ G := G.fromSpecResidueField z
  let A : Over.mk (a ≫ f) ⟶ Over.mk f := Over.homMk a rfl
  let ιV : Over.mk (V.ι ≫ f) ⟶ Over.mk f := Over.homMk V.ι rfl
  let Φ := (A ⊗ₘ ιV) ≫ μ
  have ha (t : Spec (G.residueField z)) : a t = z := by
    have : a t ∈ Set.range a := ⟨t, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  have hΦ : Φ = lift (fst _ _ ≫ A) (snd _ _ ≫ ιV) ≫ μ := by
    simp only [Φ, ← lift_fst_comp_snd_comp]
  refine ⟨Set.range Φ.left, ?_, isOpen_range_mul_of_grpObj f a V, ?_⟩
  · rintro _ ⟨ξ, rfl⟩ hw
    let v := snd (Over.mk (a ≫ f)) (Over.mk (V.ι ≫ f)) ≫ ιV
    let uc := v ≫ ι[Over.mk f]
    have huc : uc.left ξ ∈ Set.range ψ.left := by
      change ι[Over.mk f].left (V.ι ((snd (Over.mk (a ≫ f)) (Over.mk (V.ι ≫ f))).left ξ)) ∈
        (U : Set G)
      exact ((snd (Over.mk (a ≫ f)) (Over.mk (V.ι ≫ f))).left ξ).2
    obtain ⟨S₁, e₁, g₁, ξ₁, he₁, hg₁⟩ := exists_lift_comp_eq_of_mem_range ψ uc ξ huc
    obtain ⟨S₂, e₂, g₂, ξ₂, he₂, hg₂⟩ := exists_lift_comp_eq_of_mem_range ψ (e₁ ≫ Φ) ξ₁ (by
      rw [Over.comp_left, Scheme.Hom.comp_apply, he₁]; exact hw)
    have key : e₂ ≫ e₁ ≫ fst _ _ ≫ A = (g₂ * (e₂ ≫ g₁)) ≫ ψ := by
      have h1 : e₂ ≫ e₁ ≫ Φ = (e₂ ≫ e₁ ≫ fst _ _ ≫ A) * (e₂ ≫ e₁ ≫ v) := by
        rw [hΦ, Hom.mul_def, comp_lift_assoc, comp_lift_assoc]
      have h2 : e₂ ≫ e₁ ≫ uc = (e₂ ≫ e₁ ≫ v)⁻¹ := by
        simp only [uc, Hom.inv_def, Category.assoc]
      rw [mul_comp, Category.assoc, hg₁, hg₂, h1, h2, mul_inv_cancel_right]
    apply hz
    refine ⟨(g₂ * (e₂ ≫ g₁)).left ξ₂, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← key]
    simp only [Over.comp_left, Scheme.Hom.comp_apply]
    exact ha _
  · -- `z = a(t) * e`, and `e` lies in `V` since `e⁻¹ = e = ψ(e')`
    have hsub : Set.range η[Over.mk f].left ⊆ Set.range V.ι := by
      rw [V.range_ι]
      rintro _ ⟨p, rfl⟩
      change ι[Over.mk f].left (η[Over.mk f].left p) ∈ (U : Set G)
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, GrpObj.one_inv, ← IsMonHom.one_hom ψ,
        Over.comp_left, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    let e' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (V.ι ≫ f) :=
      Over.homMk (IsOpenImmersion.lift V.ι _ hsub) (by
        change IsOpenImmersion.lift V.ι _ hsub ≫ V.ι ≫ f = _
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
        exact Over.w η[Over.mk f])
    have he' : e' ≫ ιV = η := by
      ext1
      exact IsOpenImmersion.lift_fac _ _ _
    let σ : Over.mk (a ≫ f) ⟶ Over.mk (a ≫ f) ⊗ Over.mk (V.ι ≫ f) :=
      lift (𝟙 _) (toUnit _ ≫ e')
    have hσ : σ ≫ Φ = A := by
      rw [hΦ, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp, Category.assoc,
        he', ← Hom.one_def, ← Hom.mul_def, _root_.mul_one]
    obtain ⟨t⟩ : Nonempty (Spec (G.residueField z)) := inferInstance
    refine ⟨σ.left t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hσ]
    exact ha t

end AlgebraicGeometry
