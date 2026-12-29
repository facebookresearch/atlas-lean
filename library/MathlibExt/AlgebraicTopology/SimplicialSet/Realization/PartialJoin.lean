/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.NerveCofiltered
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Connection

/-!
# Partial joins of simplicial sets

For `b : B ⟶ Δ[1]` and a simplicial set `E`, a simplex of the partial join is a simplex of `B` with
a simplex of `E` on its vertices over one. If `E` has contractible realization, then the projection
from the partial join to `B` realizes to a homotopy equivalence.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

open BasePullback Connection

section

variable {B : SSet.{u}} (b : B ⟶ Δ[1]) (E : SSet.{u})

/-- For a map `b : B ⟶ Δ[1]`, a simplex `β` of `B` and a simplicial operator `α` into it: all
vertices of `β` in the image of `α` lie over one. -/
def Back {k : SimplexCategoryᵒᵖ} (β : B.obj k) {l : ℕ} (α : k ⟶ op ⦋l⦌) : Prop :=
  ∀ i, vert b (B.map α β) i = 1

/-- A simplex of the partial join of a map `b : B ⟶ Δ[1]` and a simplicial set `E`: a simplex of `B`
with a compatible family of simplices of `E`, one for every simplicial operator into its vertices
over one. -/
structure PartialJoinSimplex (k : SimplexCategoryᵒᵖ) where
  /-- The simplex of the base. -/
  base : B.obj k
  /-- The simplex over the part over one. -/
  over : ∀ {l : ℕ} (α : k ⟶ op ⦋l⦌), Back b base α → E _⦋l⦌
  /-- The simplices over the part over one are compatible with the simplicial operators. -/
  over_map : ∀ {l m : ℕ} (α : k ⟶ op ⦋l⦌) (h : Back b base α) (θ : ⦋m⦌ ⟶ ⦋l⦌)
    (h' : Back b base (α ≫ θ.op)), over (α ≫ θ.op) h' = E.map θ.op (over α h)

variable {b E}

/-- Two simplices of the partial join are equal if they have the same simplex of `B` and the same
simplices of `E`. -/
lemma PartialJoinSimplex.ext {k : SimplexCategoryᵒᵖ} {s t : PartialJoinSimplex b E k}
    (h : s.base = t.base) (h' : ∀ {l : ℕ} (α : k ⟶ op ⦋l⦌) (h₁) (h₂), s.over α h₁ = t.over α h₂) :
    s = t := by
  obtain ⟨β, e, he⟩ := s
  obtain ⟨β', e', he'⟩ := t
  subst h
  congr 1
  funext l α hα
  exact h' α hα hα

/-- The simplices of `E` given by a simplex of the partial join at equal operators are equal. -/
lemma PartialJoinSimplex.over_congr {k : SimplexCategoryᵒᵖ} (s : PartialJoinSimplex b E k) {l : ℕ}
    {α α' : k ⟶ op ⦋l⦌} (h : α = α') (h₁) (h₂) : s.over α h₁ = s.over α' h₂ := by
  subst h; rfl

private lemma PartialJoinSimplex.over_eq {k : SimplexCategoryᵒᵖ} {s t : PartialJoinSimplex b E k}
    (h : s = t) {l : ℕ} (α : k ⟶ op ⦋l⦌) (h₁) (h₂) : s.over α h₁ = t.over α h₂ := by
  subst h; rfl

/-- If the vertices of `B.map γ β` in the image of `α` lie over one, then so do the vertices of `β`
in the image of `γ ≫ α`. -/
lemma back_map {k l : SimplexCategoryᵒᵖ} {β : B.obj k} (γ : k ⟶ l) {m : ℕ} {α : l ⟶ op ⦋m⦌}
    (h : Back b (B.map γ β) α) : Back b β (γ ≫ α) := by
  intro i
  rw [Functor.map_comp_apply]
  exact h i

private lemma back_app {A : SSet.{u}} (a : A ⟶ B) {k : SimplexCategoryᵒᵖ} {β : A.obj k}
    {β' : B.obj k}
    (h : β' = a.app _ β) {l : ℕ} {α : k ⟶ op ⦋l⦌} (hα : Back (a ≫ b) β α) : Back b β' α := by
  intro i
  have := hα i
  rw [h, ← NatTrans.naturality_apply]
  exact this

/-- Let `a : A ⟶ B` be a map of simplicial sets. If the vertices of `a β` in the image of `α` lie
over one for `b`, then the vertices of `β` in the image of `α` lie over one for `a ≫ b`. -/
lemma back_of_app {A : SSet.{u}} (a : A ⟶ B) {k : SimplexCategoryᵒᵖ} {β : A.obj k} {l : ℕ}
    {α : k ⟶ op ⦋l⦌} (hα : Back b (a.app _ β) α) : Back (a ≫ b) β α := by
  intro i
  have := hα i
  rw [← NatTrans.naturality_apply] at this
  exact this

/-- If the vertices of `β` in the image of `α` lie over one, then so do those in the image of the
operator obtained by restricting `α` along `θ`. -/
lemma back_comp {k : SimplexCategoryᵒᵖ} {β : B.obj k} {l m : ℕ} {α : k ⟶ op ⦋l⦌}
    (h : Back b β α) (θ : ⦋m⦌ ⟶ ⦋l⦌) : Back b β (α ≫ θ.op) := by
  intro i
  rw [Functor.map_comp_apply, vert_map]
  exact h _

/-- The image of a simplex of the partial join under a simplicial operator. -/
def PartialJoinSimplex.res {k l : SimplexCategoryᵒᵖ} (s : PartialJoinSimplex b E k) (γ : k ⟶ l) :
    PartialJoinSimplex b E l where
  base := B.map γ s.base
  over α h := s.over (γ ≫ α) (back_map γ h)
  over_map α h θ h' := by
    rw [← s.over_map (γ ≫ α) (back_map γ h) θ (back_comp (back_map γ h) θ)]
    exact s.over_congr (Category.assoc _ _ _).symm _ _

variable (b E)

/-- The partial join of a map `b : B ⟶ Δ[1]` and a simplicial set `E`: the simplicial set of the
simplices of `B` with a simplex of `E` on their vertices over one. -/
def partialJoin : SSet.{u} where
  obj k := PartialJoinSimplex b E k
  map γ := ↾fun s => s.res γ
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact PartialJoinSimplex.ext (B.map_id_apply _ _) fun α h₁ h₂ =>
      s.over_congr (Category.id_comp _) _ _
  map_comp γ γ' := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact PartialJoinSimplex.ext (Functor.map_comp_apply _ _ _ _) fun α h₁ h₂ =>
      s.over_congr (Category.assoc _ _ _) _ _

/-- The projection from the partial join of `b : B ⟶ Δ[1]` and `E` to `B`. -/
def partialJoinProj : partialJoin b E ⟶ B where
  app _ := ↾fun s => s.base
  naturality _ _ _ := rfl

/-- The map from the partial join of `a ≫ b` and `E` to the partial join of `b` and `E` induced by a
map `a : A ⟶ B`. -/
def partialJoinMap {A : SSet.{u}} (a : A ⟶ B) : partialJoin (a ≫ b) E ⟶ partialJoin b E where
  app k := ↾fun s =>
    { base := a.app _ s.base
      over := fun α h => s.over α (back_of_app a h)
      over_map := fun α h θ h' => s.over_map α _ θ _ }
  naturality _ _ γ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact PartialJoinSimplex.ext (by exact NatTrans.naturality_apply a γ s.base) fun α h₁ h₂ => rfl

variable {b E} in
/-- Change the base simplex along an equality. -/
private def PartialJoinSimplex.cast {A : SSet.{u}} (a : A ⟶ B) {k : SimplexCategoryᵒᵖ}
    (s : PartialJoinSimplex b E k) (β : A.obj k) (h : s.base = a.app _ β) :
    PartialJoinSimplex (a ≫ b) E k where
  base := β
  over α hα := s.over α (back_app a h hα)
  over_map α _ θ _ := s.over_map α _ θ _

/-- The partial join of a composite `a ≫ b` with `E` is the pullback along `a` of the partial join
of `b` with `E`. -/
lemma isPullback_partialJoin {A : SSet.{u}} (a : A ⟶ B) :
    IsPullback (partialJoinMap b E a) (partialJoinProj (a ≫ b) E) (partialJoinProj b E) a := by
  have w {P : SSet.{u}} {f : P ⟶ partialJoin b E} {g : P ⟶ A}
      (h : f ≫ partialJoinProj b E = g ≫ a) {k : SimplexCategoryᵒᵖ} (x : P.obj k) :
      PartialJoinSimplex.base (f.app k x) = a.app k (g.app k x) :=
    congr($h |>.app k x)
  have w₀ : partialJoinMap b E a ≫ partialJoinProj b E = partialJoinProj (a ≫ b) E ≫ a := rfl
  refine .of_isLimit (PullbackCone.IsLimit.mk w₀
    (fun s =>
      { app := fun k => ↾fun x => (show PartialJoinSimplex b E k from s.fst.app k x).cast a
          (s.snd.app k x) (w s.condition x)
        naturality := fun k l γ => by
          refine ConcreteCategory.hom_ext _ _ fun x => ?_
          have h : s.fst.app l (s.pt.map γ x) = (partialJoin b E).map γ (s.fst.app k x) :=
            NatTrans.naturality_apply s.fst γ x
          refine PartialJoinSimplex.ext (by exact NatTrans.naturality_apply s.snd γ x) ?_
          intro m α h₁ h₂
          exact PartialJoinSimplex.over_eq h α _ (back_app a ((congrArg (B.map γ)
            (w s.condition x)).trans (NatTrans.naturality_apply a γ _).symm) h₂) })
    (fun s => by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
      exact PartialJoinSimplex.ext (w s.condition x).symm fun α h₁ h₂ => rfl)
    (fun s => rfl)
    (fun s m h₁ h₂ => by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
      refine PartialJoinSimplex.ext congr($h₂ |>.app k x) fun α h h' => ?_
      have e : (partialJoinMap b E a).app k (m.app k x) = s.fst.app k x :=
        congr($h₁ |>.app k x)
      exact PartialJoinSimplex.over_eq e α (back_app a rfl h) (back_app a (w s.condition x) h')))

end

/-- Pushing the vertices of a simplex to its first vertex. -/
private def pushZero (r : ℕ) : (Δ[r] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[r] :=
  toSimplex (fun x j => if x.2 j = 0 then 0 else x.1 j) (by
      intro k x i j hij
      have h0 : x.2 i ≤ x.2 j := stdSimplex.monotone_apply x.2 hij
      change (if x.2 i = 0 then _ else _) ≤ if x.2 j = 0 then _ else _
      split_ifs with h2 h3 h3
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (Fin.le_zero_iff.mp (h3 ▸ h0)) h2
      · exact stdSimplex.monotone_apply x.1 hij)
    (fun _ _ _ => rfl)

private lemma anodyne_first (r : ℕ) (E : SSet.{u}) :
    anodyneExtensions (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 E) : E ⟶ Δ[r] ⊗ E) := by
  refine anodyne_of_deformation _ (snd _ _)
    (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ pushZero r) (fst _ _ ≫ snd _ _))
    (lift_snd _ _) ?_ 1 0 ?_ ?_
  · refine hom_ext_deg fun k x => ?_
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) rfl
    exact ite_self _
  · exact hom_ext_deg fun k x => Prod.ext (stdSimplex.ext _ _ fun j => rfl) rfl
  · exact hom_ext_deg fun k x => Prod.ext (stdSimplex.ext _ _ fun j => rfl) rfl

private lemma contractibleSpace_simplex_prod (r : ℕ) (E : SSet.{u})
    [ContractibleSpace (toTop.obj E)] :
    ContractibleSpace (toTop.obj (Δ[r] ⊗ E)) :=
  (RealizationEquiv.of_llp (llp_of_anodyne (anodyne_first r E))).contractibleSpace'

variable (E : SSet.{u})

/-- A partial join over a simplex whose first vertex lies over zero is contractible. -/
private lemma contractibleSpace_partialJoin_of_zero {r : ℕ} (c : ⦋r⦌ ⟶ ⦋1⦌) (hc : c 0 = 0) :
    ContractibleSpace (toTop.obj (partialJoin (SSet.stdSimplex.{u}.map c) E)) := by
  let P := partialJoin (SSet.stdSimplex.{u}.map c) E
  have h01 : ¬ c 0 = 1 := by rw [hc]; decide
  let H : P ⊗ Δ[1] ⟶ P :=
    { app := fun k => ↾fun x =>
        { base := (pushZero r).app k (x.1.base, x.2)
          over := fun {l} α h => x.1.over α fun i => by
            have h' : c (if stdSimplex.objEquiv x.2 (α.unop i) = 0 then 0
                else stdSimplex.objEquiv x.1.base (α.unop i)) = 1 := h i
            split_ifs at h' with h''
            · exact absurd h' h01
            · exact h'
          over_map := fun α h θ h' => x.1.over_map α _ θ _ }
      naturality := fun k l γ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have h := NatTrans.naturality_apply (pushZero.{u} r) γ
          (show (Δ[r] ⊗ Δ[1] : SSet.{u}).obj k from (x.1.base, x.2))
        exact PartialJoinSimplex.ext (by exact h) fun α h₁ h₂ => rfl }
  let y : P _⦋0⦌ :=
    { base := stdSimplex.obj₀Equiv.symm 0
      over := fun α h => absurd (h 0) h01
      over_map := fun α h => absurd (h 0) h01 }
  have h0 : ι₀ ≫ H = SSet.const y := by
    refine hom_ext_deg fun k x => ?_
    refine PartialJoinSimplex.ext (stdSimplex.ext _ _ fun j => rfl) fun α h₁ h₂ => ?_
    exact absurd (h₂ 0) h01
  have h1 : ι₁ ≫ H = 𝟙 P := by
    refine hom_ext_deg fun k x => ?_
    exact PartialJoinSimplex.ext (stdSimplex.ext _ _ fun j => rfl) fun α h₁ h₂ => rfl
  rw [contractible_iff_id_nullhomotopic]
  have h2 := nullhomotopic_of_homotopy H y h0
  rwa [h1, CategoryTheory.Functor.map_id] at h2

/-- A partial join over a simplex over one is a product. -/
private lemma contractibleSpace_partialJoin_of_one {r : ℕ} (c : ⦋r⦌ ⟶ ⦋1⦌) (hc : ∀ i, c i = 1)
    [ContractibleSpace (toTop.obj E)] :
    ContractibleSpace (toTop.obj (partialJoin (SSet.stdSimplex.{u}.map c) E)) := by
  let f : Δ[r] ⊗ E ⟶ partialJoin (SSet.stdSimplex.{u}.map c) E :=
    { app := fun k => ↾fun x =>
        { base := x.1
          over := fun α _ => E.map α x.2
          over_map := fun α _ θ _ => Functor.map_comp_apply _ _ _ _ }
      naturality := fun k l γ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact PartialJoinSimplex.ext rfl fun α h₁ h₂ => (Functor.map_comp_apply E γ α x.2).symm }
  have : IsIso f := by
    have : ∀ k, IsIso (f.app k) := by
      rintro ⟨⟨k⟩⟩
      rw [isIso_iff_bijective]
      have hb (s : PartialJoinSimplex (SSet.stdSimplex.{u}.map c) E (op ⦋k⦌)) {l : ℕ}
        (α : op ⦋k⦌ ⟶ op ⦋l⦌) : Back (SSet.stdSimplex.{u}.map c) s.base α := fun i => hc _
      constructor
      · intro x y h
        refine Prod.ext congr(PartialJoinSimplex.base $h) ?_
        have h1 := PartialJoinSimplex.over_eq h (𝟙 _) (fun i => hc _) (fun i => hc _)
        change E.map (𝟙 _) x.2 = E.map (𝟙 _) y.2 at h1
        rwa [Functor.map_id_apply, Functor.map_id_apply] at h1
      · intro s
        refine ⟨(show (Δ[r] ⊗ E).obj _ from (s.base, s.over (𝟙 _) (hb s _))), ?_⟩
        refine PartialJoinSimplex.ext rfl fun {l} α h₁ h₂ => ?_
        have h1 := s.over_map (𝟙 _) (hb s _) α.unop (hb s _)
        refine h1.symm.trans (s.over_congr ?_ _ _)
        rw [Category.id_comp]; rfl
    exact NatIso.isIso_of_isIso_app f
  have := contractibleSpace_simplex_prod r E
  exact (RealizationEquiv.of_isIso f).contractibleSpace'

/-- **Partial joins with a contractible simplicial set.** Let `b : B ⟶ Δ[1]` be a map of simplicial
sets and `E` a simplicial set with contractible realization. The projection from the partial join of
`b` and `E` to `B` realizes to a homotopy equivalence. -/
theorem realizationEquiv_partialJoinProj {B : SSet.{u}} (b : B ⟶ Δ[1])
    [ContractibleSpace (toTop.obj E)] : RealizationEquiv (partialJoinProj b E) := by
  refine realizationEquiv_of_contractible_parts _ fun r σ => ?_
  have e := (isPullback_partialJoin b E σ).isoPullback
  suffices h : ContractibleSpace (toTop.obj (partialJoin (σ ≫ b) E)) from
    (RealizationEquiv.of_isIso e.hom).contractibleSpace'
  obtain ⟨c, hc⟩ : ∃ c : ⦋r⦌ ⟶ ⦋1⦌, σ ≫ b = SSet.stdSimplex.map c :=
    ⟨stdSimplex.objEquiv (yonedaEquiv (σ ≫ b)), by
      apply yonedaEquiv.injective
      rw [← Category.id_comp (SSet.stdSimplex.map _), yonedaEquiv_comp]
      exact stdSimplex.ext _ _ fun j => rfl⟩
  rw [hc]
  by_cases h0 : c 0 = 0
  · exact contractibleSpace_partialJoin_of_zero E c h0
  · refine contractibleSpace_partialJoin_of_one E c fun i => ?_
    have h1 : c 0 ≤ c i := c.toOrderHom.monotone (Fin.zero_le i)
    have h2 : ∀ a b : Fin 2, a ≠ 0 → a ≤ b → b = 1 := by decide
    exact h2 _ _ h0 h1

end SSet
