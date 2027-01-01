/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Gluing
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Deformation

/-!
# Maps with contractible parts over the simplices of the base

A map of simplicial sets whose pullbacks to all simplices of the target have contractible
realizations realizes to a homotopy equivalence.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

open BasePullback

/-- The simplicial set whose `k`-simplices are the families, indexed by the simplicial operators
from `[l]` to `[k]` for all `l`, of simplices of `M` of dimension `l` or of an added point. -/
def cofree (M : SSet.{u}) : SSet.{u} where
  obj k := ∀ l : ℕ, (⦋l⦌ ⟶ k.unop) → Option (M _⦋l⦌)
  map θ := ↾fun f l α => f l (α ≫ θ.unop)
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    funext l α
    exact congrArg (f l) (Category.comp_id α)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    funext l α
    exact congrArg (f l) (Category.assoc α _ _).symm

/-- The embedding of `M` in `cofree M`, sending a simplex to the family of its images under the
simplicial operators. -/
def toCofree (M : SSet.{u}) : M ⟶ cofree M where
  app k := ↾fun x l α => some (M.map α.op x)
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext l α
    exact congrArg some (Functor.map_comp_apply M θ α.op x).symm

/-- The map `toCofree M` is a monomorphism. -/
instance mono_toCofree (M : SSet.{u}) : Mono (toCofree M) := by
  have : ∀ k, Mono ((toCofree M).app k) := by
    rintro ⟨⟨k⟩⟩
    rw [mono_iff_injective]
    intro x y h
    have := congrFun (congrFun h k) (𝟙 _)
    change some (M.map (𝟙 _) x) = some (M.map (𝟙 _) y) at this
    rwa [Functor.map_id_apply, Functor.map_id_apply, Option.some_inj] at this
  exact NatTrans.mono_of_mono_app _

/-- The section of the projection from the product of `N` with `cofree M` to `N` given by the added
point. -/
def cofreeSection (N M : SSet.{u}) : N ⟶ N ⊗ cofree M :=
  lift (𝟙 N) { app := fun k => ↾fun _ l _ => none }

/-- The contraction of the product with the cofree simplicial set. -/
private def cofreeContraction (N M : SSet.{u}) : (N ⊗ cofree M) ⊗ Δ[1] ⟶ N ⊗ cofree M :=
  lift (fst _ _ ≫ fst _ _)
    { app := fun k => ↾fun x l α =>
        if (stdSimplex.objEquiv x.2).toOrderHom (α.toOrderHom 0) = 1 then x.1.2 l α else none }

/-- The map `cofreeSection N M` is an anodyne extension. -/
lemma anodyne_cofreeSection (N M : SSet.{u}) : anodyneExtensions (cofreeSection N M) := by
  refine anodyne_of_deformation _ (fst _ _) (cofreeContraction N M) (lift_fst _ _) ?_ 1 0 ?_ ?_
  · refine hom_ext_deg fun k x => ?_
    refine Prod.ext rfl (funext fun l => funext fun α => ?_)
    exact ite_self _
  · refine hom_ext_deg fun k x => ?_
    refine Prod.ext rfl (funext fun l => funext fun α => ?_)
    change (if (1 : Fin 2) = 1 then x.2 l α else none) = x.2 l α
    exact ite_eq_left rfl
  · refine hom_ext_deg fun k x => ?_
    refine Prod.ext rfl (funext fun l => funext fun α => ?_)
    change (if (0 : Fin 2) = 1 then x.2 l α else none) = none
    exact ite_eq_right zero_ne_one

/-- The projection from the product of `N` with `cofree M` to `N` realizes to a homotopy
equivalence. -/
lemma realizationEquiv_fst_cofree (N M : SSet.{u}) :
    RealizationEquiv (fst N (cofree M)) := by
  refine (RealizationEquiv.of_llp (llp_of_anodyne (anodyne_cofreeSection N M))).of_comp_left ?_
  rw [cofreeSection, lift_fst]
  exact .of_isIso _

private lemma isPullback_whiskerRight_fst {A N : SSet.{u}} (σ : A ⟶ N) (C : SSet.{u}) :
    IsPullback (σ ▷ C) (fst A C) (fst N C) σ :=
  .of_isLimit (PullbackCone.IsLimit.mk (whiskerRight_fst σ C)
    (fun s => lift s.snd (s.fst ≫ snd _ _))
    (fun s => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition]
      · rw [Category.assoc, whiskerRight_snd, lift_snd])
    (fun s => lift_fst _ _)
    (fun s m h₁ h₂ => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, h₂]
      · rw [lift_snd, ← h₁, Category.assoc, whiskerRight_snd]))

/-- Let `f : X ⟶ Y` be a map which realizes to a homotopy equivalence. If the realization of `Y` is
contractible, then so is the realization of `X`. This is a corollary of
`ContinuousMap.HomotopyEquiv.contractibleSpace`. -/
lemma RealizationEquiv.contractibleSpace {X Y : SSet.{u}} {f : X ⟶ Y} (h : RealizationEquiv f)
    [ContractibleSpace (toTop.obj Y)] : ContractibleSpace (toTop.obj X) := by
  obtain ⟨e, -⟩ := h
  exact e.contractibleSpace

/-- Let `f : X ⟶ Y` be a map which realizes to a homotopy equivalence. If the realization of `X` is
contractible, then so is the realization of `Y`. This is a corollary of
`ContinuousMap.HomotopyEquiv.contractibleSpace`. -/
lemma RealizationEquiv.contractibleSpace' {X Y : SSet.{u}} {f : X ⟶ Y} (h : RealizationEquiv f)
    [ContractibleSpace (toTop.obj X)] : ContractibleSpace (toTop.obj Y) := by
  obtain ⟨e, -⟩ := h
  exact e.symm.contractibleSpace

/-- **Maps with contractible parts over the simplices.** Let `ρ : M ⟶ N` be a map of simplicial sets
such that, for every simplex `σ` of `N`, the pullback of `ρ` along `σ` has contractible realization.
Then `ρ` realizes to a homotopy equivalence. -/
theorem realizationEquiv_of_contractible_parts {M N : SSet.{u}} (ρ : M ⟶ N)
    (h : ∀ (n : ℕ) (σ : Δ[n] ⟶ N), ContractibleSpace (toTop.obj (pullback ρ σ))) :
    RealizationEquiv ρ := by
  let C := cofree M
  let j : M ⟶ N ⊗ C := lift ρ (toCofree M)
  have hj : j ≫ fst N C = ρ := lift_fst _ _
  have : Mono j := by
    have : Mono (j ≫ snd N C) := by rw [lift_snd]; infer_instance
    exact mono_of_mono j (snd N C)
  have hG : hurewiczSing.llp (Subcomplex.range j).ι := by
    refine llp_of_equivOver (π := fst N C) fun n σ => ?_
    let a : pullback ρ σ ⟶ pullback (fst N C) σ :=
      pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by rw [hj, Category.comp_id]) (by simp)
    have sq : IsPullback a (pullback.fst ρ σ) (pullback.fst (fst N C) σ) j := by
      have h₁ := IsPullback.of_hasPullback (fst N C) σ
      have h₂ : IsPullback (a ≫ pullback.snd (fst N C) σ) (pullback.fst ρ σ) σ
          (j ≫ fst N C) := by
        rw [hj, pullback.lift_snd, Category.comp_id]
        exact (IsPullback.of_hasPullback ρ σ).flip
      exact IsPullback.of_right h₂ (pullback.lift_fst _ _ _) h₁.flip
    have : Mono a := by
      have := (MorphismProperty.monomorphisms SSet.{u}).of_isPullback sq.flip
        (MorphismProperty.monomorphisms.infer_property j)
      exact this
    have e := (isPullback_whiskerRight_fst σ C).isoPullback
    have : ContractibleSpace (toTop.obj (Δ[n] ⊗ C)) :=
      (realizationEquiv_fst_cofree Δ[n] M).contractibleSpace
    have : ContractibleSpace (toTop.obj (pullback (fst N C) σ)) :=
      (RealizationEquiv.of_isIso e.hom).contractibleSpace'
    have := h n σ
    have ha : hurewiczSing.llp a := (RealizationEquiv.of_contractible a).llp
    have hr := range_eq_preimage sq
    change hurewiczSing.llp ((Subcomplex.range j).preimage (pullback.fst (fst N C) σ)).ι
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

/-- Let `p : E ⟶ Y` and `b : A ⟶ Y` be maps of simplicial sets. The projection from the pullback
along `b` of the product of `E` with `cofree M` to the pullback of `E` along `b` realizes to a
homotopy equivalence. -/
lemma realizationEquiv_partsFst {E Y A : SSet.{u}} (p : E ⟶ Y) (M : SSet.{u}) (b : A ⟶ Y) :
    RealizationEquiv (pullback.map (fst E (cofree M) ≫ p) b p b (fst _ _) (𝟙 _) (𝟙 _)
      (by simp) (by simp)) := by
  let c := pullback.map (fst E (cofree M) ≫ p) b p b (fst _ _) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have sq : IsPullback c (pullback.fst (fst E (cofree M) ≫ p) b) (pullback.fst p b)
      (fst E (cofree M)) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p b) (h₂₂ := p) (v₁₃ := b) ?_ (by simp [c])
      (IsPullback.of_hasPullback p b).flip
    simpa [c] using (IsPullback.of_hasPullback (fst E (cofree M) ≫ p) b).flip
  have sq' := isPullback_whiskerRight_fst (pullback.fst p b) (cofree M)
  have h : c = (sq.flip.isoIsPullback _ _ sq').hom ≫ fst _ _ :=
    (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm
  change RealizationEquiv c
  rw [h]
  exact (RealizationEquiv.of_isIso _).comp (realizationEquiv_fst_cofree _ _)

/-- The composite of the projection from the product of `E` with `cofree M` and a realization
fibration `p : E ⟶ Y` is a realization fibration. -/
lemma IsRealizationFibration.fst_comp {E Y : SSet.{u}} {p : E ⟶ Y} (hp : IsRealizationFibration p)
    (M : SSet.{u}) : IsRealizationFibration (fst E (cofree M) ≫ p) := by
  intro n σ i
  refine (realizationEquiv_partsFst p M σ).of_comp_right ?_
  have e : over (fst E (cofree M) ≫ p) i σ ≫ pullback.map (fst E (cofree M) ≫ p) σ p σ (fst _ _)
      (𝟙 _) (𝟙 _) (by simp) (by simp) = pullback.map (fst E (cofree M) ≫ p) (i ≫ σ) p (i ≫ σ)
        (fst _ _) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ over p i σ := by
    apply pullback.hom_ext <;> simp
  rw [e]
  exact (realizationEquiv_partsFst p M (i ≫ σ)).comp (hp n σ i)

end SSet
