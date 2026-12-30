/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Gluing

/-!
# Replacing a simplicial set by one with levels

The levelled replacement of a simplicial set `Y` consists of the simplices of `Y` with a level for
every vertex which are degenerate along vertices of the same level. Its projection to `Y` realizes
to a homotopy equivalence, also after pulling back to a simplicial set over `Y`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MorphismProperty Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

open BasePullback

/-- Let `s : A ⟶ P` be a map of simplicial sets with a retraction `r`. If a map `m : P ⟶ P` is the
end of a simplicial homotopy starting at the identity of `P` and of one starting at `r ≫ s`, then
`s` realizes to a homotopy equivalence. -/
lemma realizationEquiv_of_zigzag {A P : SSet.{u}} (s : A ⟶ P) (r : P ⟶ A) (m : P ⟶ P)
    (hs : s ≫ r = 𝟙 A) (H₁ H₂ : P ⊗ Δ[1] ⟶ P) (h₁ : ι₀ ≫ H₁ = 𝟙 P) (h₁' : ι₁ ≫ H₁ = m)
    (h₂ : ι₀ ≫ H₂ = r ≫ s) (h₂' : ι₁ ≫ H₂ = m) : RealizationEquiv s := by
  have e₃ := (Realization.realizingHomotopic _ _ H₂ h₂ h₂').trans
    (Realization.realizingHomotopic _ _ H₁ h₁ h₁').symm
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at e₃
  refine ⟨⟨(toTop.map s).hom, (toTop.map r).hom, ?_, e₃⟩, rfl⟩
  rw [← TopCat.hom_comp, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
  exact .refl _

/-- The simplicial set whose `k`-simplices are the monotone sequences of `k + 1` natural numbers. -/
def levels : SSet.{u} where
  obj k := ULift.{u} (Fin (k.unop.len + 1) →o ℕ)
  map θ := ↾fun f => ⟨f.down.comp θ.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The level of a vertex of a simplex of `levels`: the corresponding term of the sequence. -/
def lev {k : ℕ} (f : levels.{u} _⦋k⦌) (j : Fin (k + 1)) : ℕ := f.down j

/-- The levels of the vertices of a simplex of `levels` form a monotone sequence. This is a
corollary of `OrderHom.monotone`. -/
lemma lev_mono {k : ℕ} (f : levels.{u} _⦋k⦌) : Monotone (lev f) := f.down.monotone

/-- The simplex of `levels` given by a monotone sequence of natural numbers. -/
def mkLev {k : ℕ} (f : Fin (k + 1) → ℕ) (hf : Monotone f) : levels.{u} _⦋k⦌ := ⟨⟨f, hf⟩⟩

/-- Two simplices of `levels` are equal if their vertices have the same levels. -/
lemma lev_ext {k : ℕ} {f g : levels.{u} _⦋k⦌} (h : ∀ j, lev f j = lev g j) : f = g :=
  ULift.down_injective (OrderHom.ext _ _ (funext h))

/-- The simplicial operator from `[k]` to itself sending the vertices from `a` to `b` to `a` and
fixing the other vertices. -/
def collapse {k : ℕ} (a b : Fin (k + 1)) (_ : a ≤ b) : ⦋k⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom
    { toFun := fun j => if a ≤ j ∧ j ≤ b then a else j
      monotone' := by
        intro i j hij
        change (if a ≤ i ∧ i ≤ b then a else i) ≤ if a ≤ j ∧ j ≤ b then a else j
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact h1.1.trans hij
        · by_contra! h3
          exact h1 ⟨h3.le, hij.trans h2.2⟩
        · exact hij }

/-- The operator `collapse a b h` sends the vertices from `a` to `b` to `a` and fixes the other
vertices. -/
lemma collapse_apply {k : ℕ} (a b : Fin (k + 1)) (h : a ≤ b) (j : Fin (k + 1)) :
    collapse a b h j = if a ≤ j ∧ j ≤ b then a else j := rfl

/-- The simplex `σ` is degenerate along the vertices from `a` to `b`: the operator collapsing these
vertices to `a` sends `σ` to itself. -/
def ConstOn {Y : SSet.{u}} {k : ℕ} (σ : Y _⦋k⦌) (a b : Fin (k + 1)) : Prop :=
  ∀ h : a ≤ b, Y.map (collapse a b h).op σ = σ

/-- If a simplex `σ` is degenerate along the vertices from `θ a` to `θ b`, then its image under the
simplicial operator `θ` is degenerate along the vertices from `a` to `b`. -/
lemma ConstOn.map {Y : SSet.{u}} {k l : ℕ} {σ : Y _⦋k⦌} (θ : ⦋l⦌ ⟶ ⦋k⦌) {a b : Fin (l + 1)}
    (h : ConstOn σ (θ a) (θ b)) : ConstOn (Y.map θ.op σ) a b := by
  intro hab
  have hθ : θ a ≤ θ b := θ.toOrderHom.monotone hab
  have e : collapse a b hab ≫ θ ≫ collapse (θ a) (θ b) hθ = θ ≫ collapse (θ a) (θ b) hθ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change collapse (θ a) (θ b) hθ (θ (collapse a b hab j)) = collapse (θ a) (θ b) hθ (θ j)
    rw [collapse_apply a b hab j]
    split_ifs with hj
    · rw [collapse_apply, collapse_apply, ite_eq_left ⟨le_rfl, hθ⟩,
        ite_eq_left ⟨θ.toOrderHom.monotone hj.1, θ.toOrderHom.monotone hj.2⟩]
    · rfl
  have h' := h hθ
  rw [← Functor.map_comp_apply, ← op_comp]
  conv_lhs => rw [← h']
  rw [← Functor.map_comp_apply, ← op_comp, Category.assoc, e, op_comp, Functor.map_comp_apply, h']

/-- If a simplicial operator `θ` has the same value at `a` and at `b`, then the image of every
simplex under `θ` is degenerate along the vertices from `a` to `b`. -/
lemma constOn_map_of_eq {Y : SSet.{u}} {k l : ℕ} (σ : Y _⦋k⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌) {a b : Fin (l + 1)}
    (h : θ a = θ b) : ConstOn (Y.map θ.op σ) a b := by
  intro hab
  have e : collapse a b hab ≫ θ = θ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change θ (collapse a b hab j) = θ j
    rw [collapse_apply]
    split_ifs with hj
    · exact le_antisymm (θ.toOrderHom.monotone hj.1)
        ((θ.toOrderHom.monotone hj.2).trans_eq h.symm)
    · rfl
  rw [← Functor.map_comp_apply, ← op_comp, e]

/-- A map to the simplicial set of levels. -/
private def toLevels {X : SSet.{u}} (φ : ∀ {k : ℕ}, X _⦋k⦌ → Fin (k + 1) → ℕ)
    (hφ : ∀ {k : ℕ} (x : X _⦋k⦌), Monotone (φ x))
    (nat : ∀ {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (x : X _⦋k⦌) (j), φ (X.map θ.op x) j = φ x (θ j)) :
    X ⟶ levels where
  app k := ↾fun x => mkLev (k := k.unop.len) (φ (k := k.unop.len) x) (hφ (k := k.unop.len) x)
  naturality k l θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact lev_ext fun j => nat θ.unop x j

/-- The levelled replacement of a simplicial set `Y`: the simplicial set of the simplices of `Y`
with a level for every vertex, which are degenerate along vertices of the same level. -/
def levelled (Y : SSet.{u}) : (Y ⊗ levels).Subcomplex where
  obj k := {z | ∀ a b : Fin (k.unop.len + 1), lev (k := k.unop.len) z.2 a = lev z.2 b →
    ConstOn (k := k.unop.len) z.1 a b}
  map {k l} θ := by
    rintro ⟨y, f⟩ hz a b hab
    exact ConstOn.map (k := k.unop.len) (l := l.unop.len) θ.unop (hz (θ.unop a) (θ.unop b) hab)

/-- The projection from a product with the levels is an equivalence. -/
private lemma realizationEquiv_fst_levels (F : SSet.{u}) : RealizationEquiv (fst F levels) := by
  let z : F ⟶ levels := toLevels (fun _ _ => 0) (fun _ _ _ _ => le_rfl) (fun _ _ _ => rfl)
  let s : F ⟶ F ⊗ levels := lift (𝟙 F) z
  let L : (F ⊗ levels) ⊗ Δ[1] ⟶ levels :=
    toLevels (fun x j => if x.2 j = 0 then 0 else lev x.1.2 j) (by
      intro k x i j hij
      have h1 : x.2 i ≤ x.2 j := stdSimplex.monotone_apply x.2 hij
      change (if x.2 i = 0 then 0 else lev x.1.2 i) ≤ if x.2 j = 0 then 0 else lev x.1.2 j
      split_ifs with h2 h3 h3
      · exact le_rfl
      · exact Nat.zero_le _
      · exact absurd (Fin.le_zero_iff.mp (h3 ▸ h1)) h2
      · exact lev_mono _ hij) (fun _ _ _ => rfl)
  let H : (F ⊗ levels) ⊗ Δ[1] ⟶ F ⊗ levels := lift (fst _ _ ≫ fst _ _) L
  have hs : anodyneExtensions s := by
    refine anodyne_of_deformation s (fst F levels) H rfl ?_ 1 0 rfl rfl
    apply hom_ext_deg
    intro k x
    refine Prod.ext rfl (lev_ext fun j => ?_)
    change (if x.2 j = 0 then 0 else 0) = 0
    split_ifs <;> rfl
  refine (RealizationEquiv.of_llp (llp_of_anodyne hs)).of_comp_left ?_
  have : s ≫ fst F levels = 𝟙 F := rfl
  rw [this]
  exact .of_isIso _

/-- The part of the levelled replacement over a simplex. -/
private lemma llp_levelled_simplex {n : ℕ} {F Y : SSet.{u}} (π : F ⟶ Y) (σ : Δ[n] ⟶ F) :
    hurewiczSing.llp (((levelled Y).preimage (π ▷ levels)).preimage (σ ▷ levels)).ι := by
  let T : SSet.{u} := Δ[n] ⊗ levels
  let G : T.Subcomplex := ((levelled Y).preimage (π ▷ levels)).preimage (σ ▷ levels)
  -- Simplices on which the levels or the vertices agree are constant.
  have hc {k : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋k⦌) {a b : Fin (k + 1)} (h : θ a = θ b) :
      ConstOn (π.app _ (σ.app _ θ)) a b := by
    have e : π.app _ (σ.app _ θ) =
        Y.map (stdSimplex.objEquiv θ).op (π.app _ (yonedaEquiv σ)) := by
      rw [← NatTrans.naturality_apply]
      congr 1
      conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ]
      rw [yonedaEquiv_symm_app]
    rw [e]
    exact constOn_map_of_eq _ _ h
  have hG {k : ℕ} (x : T _⦋k⦌) : x ∈ G.obj _ ↔ ∀ a b, lev x.2 a = lev x.2 b →
      ConstOn (π.app _ (σ.app _ x.1)) a b := Iff.rfl
  have mk {X : SSet.{u}} (g : X ⟶ T) (h : ∀ {k : ℕ} (x : X _⦋k⦌) (a b : Fin (k + 1)), a ≤ b →
      lev (g.app _ x).2 a = lev (g.app _ x).2 b →
        (g.app _ x).1 a = (g.app _ x).1 b ∨ ConstOn (π.app _ (σ.app _ (g.app _ x).1)) a b) :
      Subcomplex.range g ≤ G := by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
    refine (hG _).mpr fun a b hab hle => ?_
    rcases h x a b hle hab with h' | h'
    · exact hc _ h' hle
    · exact h' hle
  let vl : Δ[n] ⟶ levels := toLevels (fun θ j => (θ j : ℕ))
    (fun θ _ _ hij => Fin.le_def.mp (stdSimplex.monotone_apply θ hij)) (fun _ _ _ => rfl)
  let s' : Δ[n] ⟶ T := lift (𝟙 _) vl
  let s : Δ[n] ⟶ G := Subcomplex.lift s' (mk _ fun x a b _ h => .inl (Fin.ext h))
  let r : (G : SSet.{u}) ⟶ Δ[n] := G.ι ≫ fst _ _
  -- The levels bounded below by the vertices.
  let μ : T ⟶ levels := toLevels (fun x j => max (lev x.2 j) (x.1 j : ℕ))
    (fun x _ _ hij => max_le_max (lev_mono _ hij)
      (Fin.le_def.mp (stdSimplex.monotone_apply x.1 hij)))
    (fun _ _ _ => rfl)
  have hμ {k : ℕ} (x : T _⦋k⦌) (hx : x ∈ G.obj _) {a b : Fin (k + 1)} (hab : a ≤ b)
      (h : max (lev x.2 a) (x.1 a : ℕ) = max (lev x.2 b) (x.1 b : ℕ)) :
      x.1 a = x.1 b ∨ ConstOn (π.app _ (σ.app _ x.1)) a b := by
    have h1 : lev x.2 a ≤ lev x.2 b := lev_mono _ hab
    have h2 : (x.1 a : ℕ) ≤ x.1 b := Fin.le_def.mp (stdSimplex.monotone_apply x.1 hab)
    by_cases h3 : lev x.2 a = lev x.2 b
    · exact .inr ((hG x).mp hx a b h3)
    · exact .inl (Fin.ext (by omega))
  let m : (G : SSet.{u}) ⟶ G := Subcomplex.lift (lift r (G.ι ≫ μ))
    (mk _ fun x a b hab h => hμ x.1 x.2 hab h)
  let L₁ : (G : SSet.{u}) ⊗ Δ[1] ⟶ levels := toLevels
    (fun x j => if x.2 j = 0 then lev x.1.1.2 j else max (lev x.1.1.2 j) (x.1.1.1 j : ℕ)) (by
      intro k x i j hij
      have h0 : x.2 i ≤ x.2 j := stdSimplex.monotone_apply x.2 hij
      have h1 : lev x.1.1.2 i ≤ lev x.1.1.2 j := lev_mono _ hij
      have h2 : (x.1.1.1 i : ℕ) ≤ x.1.1.1 j :=
        Fin.le_def.mp (stdSimplex.monotone_apply x.1.1.1 hij)
      change (if x.2 i = 0 then _ else _) ≤ if x.2 j = 0 then _ else _
      split_ifs with h3 h4 h4
      · exact h1
      · exact h1.trans (le_max_left _ _)
      · exact absurd (Fin.le_zero_iff.mp (h4 ▸ h0)) h3
      · exact max_le_max h1 h2) (fun _ _ _ => rfl)
  let L₂ : (G : SSet.{u}) ⊗ Δ[1] ⟶ levels := toLevels
    (fun x j => if x.2 j = 0 then (x.1.1.1 j : ℕ) else max (lev x.1.1.2 j) (x.1.1.1 j : ℕ)) (by
      intro k x i j hij
      have h0 : x.2 i ≤ x.2 j := stdSimplex.monotone_apply x.2 hij
      have h1 : lev x.1.1.2 i ≤ lev x.1.1.2 j := lev_mono _ hij
      have h2 : (x.1.1.1 i : ℕ) ≤ x.1.1.1 j :=
        Fin.le_def.mp (stdSimplex.monotone_apply x.1.1.1 hij)
      change (if x.2 i = 0 then _ else _) ≤ if x.2 j = 0 then _ else _
      split_ifs with h3 h4 h4
      · exact h2
      · exact h2.trans (le_max_right _ _)
      · exact absurd (Fin.le_zero_iff.mp (h4 ▸ h0)) h3
      · exact max_le_max h1 h2) (fun _ _ _ => rfl)
  let H₁ : (G : SSet.{u}) ⊗ Δ[1] ⟶ G := Subcomplex.lift (lift (fst _ _ ≫ r) L₁) (by
    refine mk _ fun {k} x a b hab h => ?_
    have h0 : x.2 a ≤ x.2 b := stdSimplex.monotone_apply x.2 hab
    have h1 : lev x.1.1.2 a ≤ lev x.1.1.2 b := lev_mono _ hab
    have h' : (if x.2 a = 0 then lev x.1.1.2 a else max (lev x.1.1.2 a) (x.1.1.1 a : ℕ)) =
      if x.2 b = 0 then lev x.1.1.2 b else max (lev x.1.1.2 b) (x.1.1.1 b : ℕ) := h
    split_ifs at h' with h3 h4 h4
    · exact .inr ((hG x.1.1).mp x.1.2 a b h')
    · exact .inr ((hG x.1.1).mp x.1.2 a b (le_antisymm h1 ((le_max_left _ _).trans h'.ge)))
    · exact absurd (Fin.le_zero_iff.mp (h4 ▸ h0)) h3
    · exact hμ x.1.1 x.1.2 hab h')
  let H₂ : (G : SSet.{u}) ⊗ Δ[1] ⟶ G := Subcomplex.lift (lift (fst _ _ ≫ r) L₂) (by
    refine mk _ fun {k} x a b hab h => ?_
    have h0 : x.2 a ≤ x.2 b := stdSimplex.monotone_apply x.2 hab
    have h2 : (x.1.1.1 a : ℕ) ≤ x.1.1.1 b :=
      Fin.le_def.mp (stdSimplex.monotone_apply x.1.1.1 hab)
    have h' : (if x.2 a = 0 then (x.1.1.1 a : ℕ) else max (lev x.1.1.2 a) (x.1.1.1 a : ℕ)) =
      if x.2 b = 0 then (x.1.1.1 b : ℕ) else max (lev x.1.1.2 b) (x.1.1.1 b : ℕ) := h
    split_ifs at h' with h3 h4 h4
    · exact .inl (Fin.ext h')
    · exact .inl (Fin.ext (le_antisymm h2 ((le_max_right _ _).trans h'.ge)))
    · exact absurd (Fin.le_zero_iff.mp (h4 ▸ h0)) h3
    · exact hμ x.1.1 x.1.2 hab h')
  have hs : RealizationEquiv s :=
    realizationEquiv_of_zigzag s r m rfl H₁ H₂ rfl rfl rfl rfl
  have hs' : RealizationEquiv s' :=
    (realizationEquiv_fst_levels Δ[n]).of_comp_right
      (show RealizationEquiv (s' ≫ fst Δ[n] levels) from .of_isIso (𝟙 _))
  exact (hs.of_comp_left (show RealizationEquiv (s ≫ G.ι) from hs')).llp

private lemma llp_preimage_iso {R : MorphismProperty SSet.{u}} {P Q : SSet.{u}} (e : P ≅ Q)
    (A : Q.Subcomplex) (h : R.llp A.ι) : R.llp (A.preimage e.hom).ι := by
  let i : (A.preimage e.hom : SSet.{u}) ≅ A :=
    { hom := Subcomplex.lift ((A.preimage e.hom).ι ≫ e.hom) (by
        rintro k _ ⟨x, rfl⟩; exact x.2)
      inv := Subcomplex.lift (A.ι ≫ e.inv) (by
        rintro k _ ⟨x, rfl⟩
        change e.hom.app _ (e.inv.app _ x.1) ∈ A.obj _
        rw [← NatTrans.comp_app_apply, e.inv_hom_id]
        exact x.2)
      hom_inv_id := by
        rw [← cancel_mono (A.preimage e.hom).ι]
        change (A.preimage e.hom).ι ≫ e.hom ≫ e.inv = _
        rw [e.hom_inv_id]; rfl
      inv_hom_id := by
        rw [← cancel_mono A.ι]
        change A.ι ≫ e.inv ≫ e.hom = _
        rw [e.inv_hom_id]; rfl }
  exact (R.llp.arrow_mk_iso_iff (Arrow.isoMk i e rfl)).mpr h

variable {F Y : SSet.{u}} (π : F ⟶ Y)

/-- The levelled part of a product with the levels. -/
private lemma llp_levelled : hurewiczSing.llp ((levelled Y).preimage (π ▷ levels)).ι := by
  refine llp_of_equivOver (π := fst F levels) fun n σ => ?_
  let e : pullback (fst F levels) σ ≅ Δ[n] ⊗ levels :=
    { hom := lift (pullback.snd _ _) (pullback.fst _ _ ≫ snd _ _)
      inv := pullback.lift (σ ▷ levels) (fst _ _) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · simp [pullback.condition]
          · simp
        · simp
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext <;> simp }
  have he : pullback.fst (fst F levels) σ = e.hom ≫ σ ▷ levels := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e, pullback.condition]
    · simp [e]
  unfold EquivOver
  rw [he, Subcomplex.preimage_comp]
  exact llp_preimage_iso e _ (llp_levelled_simplex π σ)

/-- The projection from the levelled replacement of `Y` to `Y` forgetting the levels. -/
def levelledProj (Y : SSet.{u}) : (levelled Y : SSet.{u}) ⟶ Y := (levelled Y).ι ≫ fst Y levels

/-- **The levelled replacement.** For every map `π : F ⟶ Y` of simplicial sets, the projection to
`F` from the pullback of the levelled replacement of `Y` along `π` realizes to a homotopy
equivalence. -/
theorem realizationEquiv_levelledProj : RealizationEquiv (pullback.fst π (levelledProj Y)) := by
  let G := (levelled Y).preimage (π ▷ levels)
  have hc : pullback.fst π (levelledProj Y) ≫ π =
      pullback.snd π (levelledProj Y) ≫ (levelled Y).ι ≫ fst Y levels := pullback.condition
  let ψ : pullback π (levelledProj Y) ⟶ G := Subcomplex.lift
    (lift (pullback.fst _ _) (pullback.snd _ _ ≫ (levelled Y).ι ≫ snd Y levels)) (by
      rintro k _ ⟨x, rfl⟩
      have h : (lift (pullback.fst π (levelledProj Y))
          (pullback.snd _ _ ≫ (levelled Y).ι ≫ snd Y levels)) ≫ π ▷ levels =
          pullback.snd _ _ ≫ (levelled Y).ι := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc]; exact hc
        · simp
      change ((lift (pullback.fst π (levelledProj Y))
          (pullback.snd _ _ ≫ (levelled Y).ι ≫ snd Y levels)) ≫ π ▷ levels).app _ x ∈
        (levelled Y).obj _
      rw [h]
      exact ((pullback.snd π (levelledProj Y)).app _ x).2)
  let t : (G : SSet.{u}) ⟶ levelled Y := Subcomplex.lift (G.ι ≫ π ▷ levels) (by
    rintro k _ ⟨x, rfl⟩; exact x.2)
  let φ : (G : SSet.{u}) ⟶ pullback π (levelledProj Y) :=
    pullback.lift (G.ι ≫ fst F levels) t rfl
  have hφ₁ : φ ≫ pullback.fst π (levelledProj Y) = G.ι ≫ fst F levels := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd π (levelledProj Y) = t := pullback.lift_snd _ _ _
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφ₁]; rfl
    · rw [Category.assoc, hφ₂, ← cancel_mono (levelled Y).ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.id_comp]
        exact hc
      · rfl
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    rw [← cancel_mono G.ι]
    apply CartesianMonoidalCategory.hom_ext
    · change φ ≫ pullback.fst _ _ = _
      rw [hφ₁]; rfl
    · change φ ≫ pullback.snd _ _ ≫ (levelled Y).ι ≫ snd Y levels = _
      rw [reassoc_of% hφ₂]; rfl
  have : IsIso ψ := ⟨φ, hψφ, hφψ⟩
  have h : RealizationEquiv (ψ ≫ G.ι ≫ fst F levels) :=
    (RealizationEquiv.of_isIso ψ).comp ((RealizationEquiv.of_llp (llp_levelled π)).comp
      (realizationEquiv_fst_levels F))
  exact h

end SSet
