/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.FiberwiseEquiv

/-!
# Maps which are equivalences over the simplices of a base

A map of simplicial sets over a base whose pullbacks to all simplices of the base realize to
homotopy equivalences realizes to a homotopy equivalence.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

open BasePullback

/-- **Equivalences over the simplices of a base.** Let `c : M ⟶ N` and `r : N ⟶ Y` be maps of
simplicial sets such that, for every simplex `σ` of `Y`, the map from the pullback of `c ≫ r` along
`σ` to the pullback of `r` along `σ` induced by `c` realizes to a homotopy equivalence. Then `c`
realizes to a homotopy equivalence. -/
theorem realizationEquiv_of_parts {M N Y : SSet.{u}} (c : M ⟶ N) (r : N ⟶ Y)
    (h : ∀ (n : ℕ) (σ : Δ[n] ⟶ Y), RealizationEquiv
      (pullback.map (c ≫ r) σ r σ c (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp))) :
    RealizationEquiv c := by
  let C := cofree M
  let j : M ⟶ N ⊗ C := lift c (toCofree M)
  have hj : j ≫ fst N C = c := lift_fst _ _
  have : Mono j := by
    have : Mono (j ≫ snd N C) := by rw [lift_snd]; infer_instance
    exact mono_of_mono j (snd N C)
  have hjr : j ≫ fst N C ≫ r = c ≫ r := by rw [← Category.assoc, hj]
  have hG : hurewiczSing.llp (Subcomplex.range j).ι := by
    refine llp_of_equivOver (π := fst N C ≫ r) fun n σ => ?_
    let a : pullback (c ≫ r) σ ⟶ pullback (fst N C ≫ r) σ :=
      pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by rw [hjr, Category.comp_id]) (by simp)
    have sq : IsPullback a (pullback.fst (c ≫ r) σ) (pullback.fst (fst N C ≫ r) σ) j := by
      have h₁ := IsPullback.of_hasPullback (fst N C ≫ r) σ
      have h₂ : IsPullback (a ≫ pullback.snd (fst N C ≫ r) σ) (pullback.fst (c ≫ r) σ) σ
          (j ≫ fst N C ≫ r) := by
        rw [hjr, pullback.lift_snd, Category.comp_id]
        exact (IsPullback.of_hasPullback (c ≫ r) σ).flip
      exact IsPullback.of_right h₂ (pullback.lift_fst _ _ _) h₁.flip
    have : Mono a := by
      have := (MorphismProperty.monomorphisms SSet.{u}).of_isPullback sq.flip
        (MorphismProperty.monomorphisms.infer_property j)
      exact this
    have ha : hurewiczSing.llp a := by
      refine ((realizationEquiv_partsFst r M σ).of_comp_right ?_).llp
      convert h n σ using 1
      apply pullback.hom_ext <;> simp [a, hj, C]
    have hr := range_eq_preimage sq
    change hurewiczSing.llp ((Subcomplex.range j).preimage (pullback.fst (fst N C ≫ r) σ)).ι
    rw [← hr]
    refine (hurewiczSing.llp.arrow_mk_iso_iff (Arrow.isoMk
      (asIso (Subcomplex.toRange a)).symm (Iso.refl _) ?_)).mpr ha
    change (asIso (Subcomplex.toRange a)).inv ≫ a = _ ≫ 𝟙 _
    rw [Iso.inv_comp_eq, Category.comp_id]
    rfl
  have hj' : RealizationEquiv j := by
    have : j = Subcomplex.toRange j ≫ (Subcomplex.range j).ι := rfl
    rw [this]
    exact (RealizationEquiv.of_isIso _).comp (.of_llp hG)
  rw [← hj]
  exact hj'.comp (realizationEquiv_fst_cofree N M)

end SSet
