/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.ExtensionJoin

/-!
# The part of a simplicial set over the last vertex of an edge

Let `cut : K ⟶ Δ[1]` be a map of simplicial sets. If the extensions of every simplex over zero by
vertices over one form a simplicial set with contractible realization, then the part of `K` over one
includes in `K` by a homotopy equivalence after realization.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

open BasePullback Connection OrdinalSum ExtensionJoin

variable {K : SSet.{u}} (cut : K ⟶ Δ[1])

section Attach

variable (n : ℕ)

/-- Front simplices with strictly increasing levels. -/
@[ext] private structure FrontIndex : Type u where
  /-- The simplex. -/
  simplex : K _⦋n⦌
  /-- The levels of its vertices. -/
  lev : topLevels.{u} _⦋n⦌
  strict : StrictMono (tlev lev)
  finite : ∀ j, tlev lev j ≠ ⊤
  front : ∀ j, vert cut simplex j ≠ 1

variable {cut n}

/-- The levels of the vertices of a join. -/
private def upper (f : topLevels.{u} _⦋n⦌) : Fin (n + 1 + 1) → WithTop ℕ :=
  Fin.snoc (α := fun _ => WithTop ℕ) (tlev f) ⊤

private lemma upper_last (f : topLevels.{u} _⦋n⦌) : upper f (Fin.last (n + 1)) = ⊤ :=
  Fin.snoc_last (α := fun _ => WithTop ℕ) _ _

private lemma upper_castSucc (f : topLevels.{u} _⦋n⦌) (a : Fin (n + 1)) :
    upper f a.castSucc = tlev f a :=
  Fin.snoc_castSucc (α := fun _ => WithTop ℕ) _ _ _

private lemma upper_strictMono (i : FrontIndex cut n) : StrictMono (upper i.lev) := by
  intro a b hab
  induction b using Fin.lastCases with
  | last =>
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hab.ne
    rw [upper_last, upper_castSucc]
    exact lt_top_iff_ne_top.mpr (i.finite a)
  | cast b =>
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (hab.trans (Fin.castSucc_lt_last b)).ne
    rw [upper_castSucc, upper_castSucc]
    exact i.strict (Fin.castSucc_lt_castSucc_iff.mp hab)

private lemma upper_eq_top (i : FrontIndex cut n) (a : Fin (n + 1 + 1)) :
    upper i.lev a = ⊤ ↔ a = Fin.last (n + 1) := by
  exact ⟨fun h => (upper_strictMono i).injective (h.trans (upper_last _).symm),
    fun h => h ▸ upper_last _⟩

/-- The levels of a simplex of the join. -/
private def joinLevels (i : FrontIndex cut n) : Δ[n + 1] ⟶ topLevels :=
  toTopLevels (fun φ j => upper i.lev (φ j))
    (fun φ _ _ hij => (upper_strictMono i).monotone (stdSimplex.monotone_apply φ hij))
    (fun _ _ _ => rfl)

/-- The map from the join of a front simplex to the front-levelled replacement. -/
private def joinMap (i : FrontIndex cut n) : extJoin cut i.simplex ⟶ frontLevelled cut :=
  Subcomplex.lift (lift (realizeJoin cut i.simplex) (partialJoinProj _ _ ≫ joinLevels i)) (by
    rintro ⟨⟨k⟩⟩ _ ⟨s, rfl⟩
    have h := represents_realizeJoin cut i.simplex s
    refine ⟨fun a => ?_, fun a b hab ha => ?_⟩
    · exact (upper_eq_top i _).trans (h.vert_iff i.front a).symm
    · exact h.constOn ((upper_strictMono i).injective hab) ((upper_eq_top i _).not.mp ha))

/-- The finite levels of a simplex. -/
private def finiteLevels {k : ℕ} (f : topLevels.{u} _⦋k⦌) : Finset (WithTop ℕ) :=
  (Finset.univ.image (tlev f)).erase ⊤

private lemma mem_finiteLevels {k : ℕ} {f : topLevels.{u} _⦋k⦌} {a : WithTop ℕ} :
    a ∈ finiteLevels f ↔ a ≠ ⊤ ∧ ∃ j, tlev f j = a := by
  simp [finiteLevels]

private lemma finiteLevels_map {k l : ℕ} (f : topLevels.{u} _⦋k⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    finiteLevels (topLevels.map θ.op f) ⊆ finiteLevels f := by
  intro a ha
  obtain ⟨h, j, hj⟩ := mem_finiteLevels.mp ha
  exact mem_finiteLevels.mpr ⟨h, θ j, hj⟩

private lemma card_finiteLevels_le (i : FrontIndex cut n) {k : ℕ} (φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌) :
    (finiteLevels ((joinLevels i).app _ φ)).card ≤ n + 1 := by
  have h : finiteLevels ((joinLevels i).app _ φ) ⊆ Finset.univ.image (tlev i.lev) := by
    intro a ha
    obtain ⟨h, j, rfl⟩ := mem_finiteLevels.mp ha
    have h1 : φ j ≠ Fin.last (n + 1) := (upper_eq_top i _).not.mp h
    obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.mpr h1
    refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩
    rw [← upper_castSucc, hb]
    rfl
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

/-- A simplex of the join has fewer finite levels exactly if it misses a front vertex. -/
private lemma card_finiteLevels_iff (i : FrontIndex cut n) {k : ℕ}
    (φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌) :
    (finiteLevels ((joinLevels i).app _ φ)).card ≤ n ↔
      ∃ a : Fin (n + 1), ∀ j, φ j ≠ a.castSucc := by
  constructor
  · intro h
    by_contra! h'
    have h1 : Finset.univ.image (tlev i.lev) ⊆ finiteLevels ((joinLevels i).app _ φ) := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj⟩ := h' b
      refine mem_finiteLevels.mpr ⟨i.finite b, j, ?_⟩
      change upper i.lev (φ j) = _
      rw [hj, upper_castSucc]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ i.strict.injective, Finset.card_univ,
      Fintype.card_fin] at h2
    omega
  · rintro ⟨a, ha⟩
    have h : finiteLevels ((joinLevels i).app _ φ) ⊆ (Finset.univ.erase a).image (tlev i.lev) := by
      intro c hc
      obtain ⟨h, j, rfl⟩ := mem_finiteLevels.mp hc
      have h1 : φ j ≠ Fin.last (n + 1) := (upper_eq_top i _).not.mp h
      obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.mpr h1
      refine Finset.mem_image.mpr
        ⟨b, Finset.mem_erase.mpr ⟨fun h2 => ha j ?_, Finset.mem_univ _⟩, ?_⟩
      · rw [← hb, h2]
      · rw [← upper_castSucc, hb]
        rfl
    exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

/-- A section of a simplex hitting all front vertices. -/
private lemma exists_section {k : ℕ} (φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌)
    (h : ¬ ∃ a : Fin (n + 1), ∀ j, φ j ≠ a.castSucc) :
    ∃ ι : ⦋n⦌ ⟶ ⦋k⦌, ∀ a : Fin (n + 1), φ (ι a) = a.castSucc := by
  push Not at h
  choose ι hι using h
  refine ⟨SimplexCategory.mkHom ⟨ι, fun a b hab => ?_⟩, hι⟩
  by_contra! hlt
  have h1 : φ (ι b) ≤ φ (ι a) := stdSimplex.monotone_apply φ hlt.le
  rw [hι, hι, Fin.castSucc_le_castSucc_iff] at h1
  obtain rfl := le_antisymm hab h1
  exact lt_irrefl _ hlt

private lemma section_front {k : ℕ} {φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌} {ι : ⦋n⦌ ⟶ ⦋k⦌}
    (hι : ∀ a : Fin (n + 1), φ (ι a) = a.castSucc) : ι ≫ front φ = 𝟙 _ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => Fin.ext ?_))
  refine (front_val φ (ι a) ?_).trans ?_
  · rw [hι]; exact (Fin.castSucc_lt_last _).ne
  · rw [hι]; rfl

variable {x : K _⦋n⦌}

private lemma ExtensionJoin.Represents.simplex_eq {k : ℕ}
    {s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1))) (extensions cut x) (op ⦋k⦌)}
    {y : K _⦋k⦌} (h : Represents s y) {ι : ⦋n⦌ ⟶ ⦋k⦌}
    (hι : ∀ a : Fin (n + 1), stdSimplex.objEquiv s.base (ι a) = a.castSucc) :
    K.map ι.op y = x := by
  rw [h.front ι fun a => by rw [hι]; exact (Fin.castSucc_lt_last _).ne, section_front hι, op_id,
    Functor.map_id_apply]

private lemma ExtensionJoin.Represents.over_eq {k : ℕ}
    {s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1))) (extensions cut x) (op ⦋k⦌)}
    {y : K _⦋k⦌} (h : Represents s y) {ι : ⦋n⦌ ⟶ ⦋k⦌}
    (hι : ∀ a : Fin (n + 1), stdSimplex.objEquiv s.base (ι a) = a.castSucc) {l : ℕ}
    (α : ⦋l⦌ ⟶ ⦋k⦌) (hα : Back (SSet.stdSimplex.{u}.map (lastMap (n + 1))) s.base α.op)
    (hle : ∀ i j, ι i ≤ α j) : (s.over α.op hα).1 = K.map (glue ι α hle).op y := by
  rw [h.back (glue ι α hle) α hα (𝟙 _) ?_, op_id, Functor.map_id_apply]
  intro i
  rcases sum_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · refine .inr ⟨?_, ?_⟩
    · rw [glue_inl, hι]; exact (Fin.castSucc_lt_last _).ne
    · rw [glue_inl]
      exact congrArg (inl n l) congr($(section_front hι) a).symm
  · exact .inl ⟨b, rfl, (glue_inr _ _ _ _).symm⟩

private lemma section_le_back {k l : ℕ} {φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌} {ι : ⦋n⦌ ⟶ ⦋k⦌}
    (hι : ∀ a : Fin (n + 1), φ (ι a) = a.castSucc) {α : ⦋l⦌ ⟶ ⦋k⦌}
    (hα : ∀ i, φ (α i) = Fin.last (n + 1)) (i) (j) : ι i ≤ α j := by
  by_contra! hlt
  have h1 : φ (α j) ≤ φ (ι i) := stdSimplex.monotone_apply φ hlt.le
  rw [hι, hα] at h1
  exact absurd h1 (not_le.mpr (Fin.castSucc_lt_last _))

/-- **Joins are embedded away from simplices missing a front vertex.** -/
private lemma joinMap_injective {i i' : FrontIndex cut n} {k : ℕ} (s : (extJoin cut i.simplex) _⦋k⦌)
    (s' : (extJoin cut i'.simplex) _⦋k⦌)
    (h : (joinMap i).app _ s = (joinMap i').app _ s')
    (hs : ¬ (finiteLevels ((joinLevels i).app _ (PartialJoinSimplex.base s))).card ≤ n) :
    (⟨i, s⟩ : Σ i : FrontIndex cut n, (extJoin cut i.simplex) _⦋k⦌) = ⟨i', s'⟩ := by
  have hy : (realizeJoin cut i.simplex).app _ s = (realizeJoin cut i'.simplex).app _ s' :=
    congrArg (fun z => z.1.1) h
  have hl : (joinLevels i).app _ (PartialJoinSimplex.base s) =
      (joinLevels i').app _ (PartialJoinSimplex.base s') := congrArg (fun z => z.1.2) h
  have hs' := hs
  rw [hl] at hs'
  have key {i : FrontIndex cut n} {φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌}
      (hs : ¬ (finiteLevels ((joinLevels i).app _ φ)).card ≤ n) :
      Set.range (tlev i.lev) = finiteLevels ((joinLevels i).app _ φ) := by
    rw [card_finiteLevels_iff] at hs
    push Not at hs
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨j, hj⟩ := hs b
      refine mem_finiteLevels.mpr ⟨i.finite b, j, ?_⟩
      change upper i.lev (φ j) = _
      rw [hj, upper_castSucc]
    · intro ha
      obtain ⟨h, j, rfl⟩ := mem_finiteLevels.mp ha
      have h1 : φ j ≠ Fin.last (n + 1) := (upper_eq_top i _).not.mp h
      obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.mpr h1
      refine ⟨b, ?_⟩
      rw [← upper_castSucc, hb]
      rfl
  have hlev : i.lev = i'.lev := by
    refine tlev_ext fun j => ?_
    have h1 : Set.range (tlev i.lev) = Set.range (tlev i'.lev) := by rw [key hs, key hs', hl]
    exact congrFun ((i.strict.range_inj_of_wellFoundedLT i'.strict).mp h1) j
  have hbase : PartialJoinSimplex.base s = PartialJoinSimplex.base s' := by
    refine stdSimplex.ext _ _ fun j => (upper_strictMono i).injective ?_
    have h1 := congrArg (fun f => tlev f j) hl
    change upper i.lev _ = upper i'.lev _ at h1
    rw [h1, hlev]
  obtain ⟨ι, hι⟩ := exists_section _ ((card_finiteLevels_iff i _).not.mp hs)
  have r := represents_realizeJoin cut i.simplex s
  have r' := represents_realizeJoin cut i'.simplex s'
  have hι' : ∀ a : Fin (n + 1), stdSimplex.objEquiv (PartialJoinSimplex.base s') (ι a) =
      a.castSucc := by rw [← hbase]; exact hι
  have hx : i.simplex = i'.simplex := by rw [← r.simplex_eq hι, hy, r'.simplex_eq hι']
  obtain rfl : i = i' := FrontIndex.ext hx hlev
  congr 1
  refine PartialJoinSimplex.ext hbase fun {l} α h₁ h₂ => Subtype.ext ?_
  have hle := section_le_back (α := α.unop) hι (back_iff.mp h₁)
  exact (r.over_eq hι α.unop h₁ hle).trans ((congrArg _ hy).trans
    (r'.over_eq hι' α.unop h₂ hle).symm)

/-- Operators with the same levels have the same effect. -/
private lemma map_eq_of_tlev {k l : ℕ} {y : K _⦋k⦌} {f : topLevels.{u} _⦋k⦌}
    (hz : (show (K ⊗ topLevels) _⦋k⦌ from (y, f)) ∈ (frontLevelled cut).obj _)
    (γ γ' : ⦋l⦌ ⟶ ⦋k⦌)
    (h : ∀ i, γ i = γ' i ∨ (tlev f (γ i) = tlev f (γ' i) ∧ tlev f (γ i) ≠ ⊤)) :
    K.map γ.op y = K.map γ'.op y := by
  refine map_eq_of_constOn y γ γ' fun i => (h i).imp id fun ⟨h₁, h₂⟩ => ?_
  rcases le_total (γ i) (γ' i) with h3 | h3
  · rw [min_eq_left h3, max_eq_right h3]
    exact hz.2 _ _ h₁ h₂
  · rw [min_eq_right h3, max_eq_left h3]
    exact hz.2 _ _ h₁.symm (h₁ ▸ h₂)

/-- **Joins cover the simplices with one more level.** -/
private lemma exists_joinMap {k : ℕ} (z : (frontLevelled cut : SSet.{u}) _⦋k⦌)
    (hz : (finiteLevels z.1.2).card = n + 1) :
    ∃ (i : FrontIndex cut n) (s : (extJoin cut i.simplex) _⦋k⦌), (joinMap i).app _ s = z := by
  obtain ⟨⟨y, f⟩, hy⟩ := z
  let S := finiteLevels f
  let lam : Fin (n + 1) ↪o WithTop ℕ := S.orderEmbOfFin hz
  have hS (a) : lam a ∈ S := S.orderEmbOfFin_mem hz a
  have hfin (a) : lam a ≠ ⊤ := (mem_finiteLevels.mp (hS a)).1
  choose ι₀ hι₀ using fun a => (mem_finiteLevels.mp (hS a)).2
  let ι : ⦋n⦌ ⟶ ⦋k⦌ := SimplexCategory.mkHom ⟨ι₀, fun a b hab => by
    by_contra! hlt
    have h1 : tlev f (ι₀ b) ≤ tlev f (ι₀ a) := tlev_mono f hlt.le
    rw [hι₀, hι₀] at h1
    rw [le_antisymm hab (lam.le_iff_le.mp h1)] at hlt
    exact lt_irrefl _ hlt⟩
  have hι (a) : tlev f (ι a) = lam a := hι₀ a
  let i : FrontIndex cut n :=
    { simplex := K.map ι.op y
      lev := ⟨⟨lam, lam.monotone⟩⟩
      strict := lam.strictMono
      finite := hfin
      front := fun a => by
        rw [vert_map]
        exact (hy.1 (ι a)).not.mp (by rw [hι]; exact hfin a) }
  have hlev (a) : tlev i.lev a = lam a := rfl
  -- The simplex of the base.
  have hφ₀ (j : Fin (k + 1)) : ∃ a : Fin (n + 1 + 1), upper i.lev a = tlev f j := by
    by_cases h : tlev f j = ⊤
    · exact ⟨Fin.last _, by rw [h, upper_last]⟩
    · have h1 : tlev f j ∈ S := mem_finiteLevels.mpr ⟨h, j, rfl⟩
      have h2 : tlev f j ∈ Set.range lam := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      obtain ⟨a, ha⟩ := h2
      exact ⟨a.castSucc, by rw [upper_castSucc, hlev, ha]⟩
  choose φ₀ hφ₀ using hφ₀
  let φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌ := stdSimplex.objMk (n := ⦋n + 1⦌) (m := op ⦋k⦌)
    ⟨φ₀, fun a b hab => (upper_strictMono i).le_iff_le.mp (by
      rw [hφ₀, hφ₀]; exact tlev_mono f hab)⟩
  have hφ (j : Fin (k + 1)) : upper i.lev (φ j) = tlev f j := hφ₀ j
  have hφl (j : Fin (k + 1)) : φ j = Fin.last (n + 1) ↔ tlev f j = ⊤ := by
    rw [← hφ, upper_eq_top]
  have hφι (a : Fin (n + 1)) : φ (ι a) = a.castSucc := by
    refine (upper_strictMono i).injective ?_
    rw [hφ, hι, upper_castSucc, hlev]
  have hfr (j : Fin (k + 1)) (h : φ j ≠ Fin.last (n + 1)) :
      tlev f (ι (front φ j)) = tlev f j := by
    rw [hι, ← hlev, ← upper_castSucc, ← hφ j]
    exact congrArg _ (Fin.ext (front_val φ j h))
  have hle {l : ℕ} {α : op ⦋k⦌ ⟶ op ⦋l⦌}
      (h : Back (SSet.stdSimplex.{u}.map (lastMap (n + 1))) φ α) : ∀ a b, ι a ≤ α.unop b :=
    section_le_back hφι (back_iff.mp h)
  let s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1))) (extensions cut i.simplex)
      (op ⦋k⦌) :=
    { base := φ
      over := fun {l} α h => ⟨K.map (glue ι α.unop (hle h)).op y, by
        rw [← Functor.map_comp_apply, ← op_comp, inl_glue], fun j => by
        rw [vert_map, glue_inr]
        exact (hy.1 _).mp ((hφl _).mp (back_iff.mp h j))⟩
      over_map := fun {l m} α h θ h' => Subtype.ext (by
        change K.map (glue ι (θ ≫ α.unop) _).op y = K.map (shift n θ).op (K.map _ y)
        rw [← Functor.map_comp_apply, ← op_comp, shift_glue]) }
  have hs : Represents s y := by
    refine ⟨fun {l l'} γ α hα ν hν => ?_, fun {l} γ hγ => ?_⟩
    · change _ = K.map ν.op (K.map (glue ι α _).op y)
      rw [← Functor.map_comp_apply, ← op_comp]
      refine map_eq_of_tlev hy _ _ fun j => ?_
      rcases hν j with ⟨b, h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have h3 : (ν ≫ glue ι α (hle hα)) j = α b :=
          (congrArg (glue ι α (hle hα)) h₁).trans (glue_inr ι α (hle hα) b)
        exact .inl (h₂.symm.trans h3.symm)
      · have h3 : (ν ≫ glue ι α (hle hα)) j = ι (front φ (γ j)) :=
          (congrArg (glue ι α (hle hα)) h₂).trans (glue_inl ι α (hle hα) _)
        rw [h3, hfr _ h₁]
        exact .inr ⟨rfl, (hφl _).not.mp h₁⟩
    · change _ = K.map (γ ≫ front φ).op (K.map ι.op y)
      rw [← Functor.map_comp_apply, ← op_comp]
      refine map_eq_of_tlev hy _ _ fun j => .inr ⟨(hfr _ (hγ j)).symm, (hφl _).not.mp (hγ j)⟩
  refine ⟨i, s, Subtype.ext (Prod.ext ?_ (tlev_ext fun j => hφ j))⟩
  exact (represents_realizeJoin cut i.simplex s).eq hs

end Attach

/-- Simplices with a bounded number of finite levels. -/
private def levelFiltration (n : ℕ) : (frontLevelled cut : SSet.{u}).Subcomplex where
  obj k := {z | (finiteLevels (k := k.unop.len) z.1.2).card ≤ n}
  map {k l} θ z hz := (Finset.card_le_card
    (finiteLevels_map (k := k.unop.len) (l := l.unop.len) z.1.2 θ.unop)).trans hz

private lemma levelFiltration_le (n : ℕ) : levelFiltration cut n ≤ levelFiltration cut (n + 1) :=
  fun _ _ hz => Nat.le_succ_of_le hz

private lemma horn_preimage_eq {n : ℕ} (i : FrontIndex cut n) :
    (Λ[n + 1, Fin.last (n + 1)]).preimage
      (partialJoinProj (SSet.stdSimplex.{u}.map (lastMap (n + 1))) (extensions cut i.simplex)) =
    (levelFiltration cut n).preimage (joinMap i) := by
  ext ⟨⟨k⟩⟩ s
  refine Iff.trans ?_ (card_finiteLevels_iff i (PartialJoinSimplex.base s)).symm
  refine (mem_horn_iff_notMem_range (PartialJoinSimplex.base s) (Fin.last (n + 1))).trans ?_
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    exact ⟨a, fun b hb => h ⟨b, hb⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨a.castSucc, (Fin.castSucc_lt_last a).ne, fun ⟨b, hb⟩ => ha b hb⟩

/-- The part of a join missing a front vertex is an equivalent subcomplex. -/
private lemma llp_joinPart {n : ℕ} (i : FrontIndex cut n)
    [ContractibleSpace (toTop.obj (extensions cut i.simplex))] :
    hurewiczSing.llp ((levelFiltration cut n).preimage (joinMap i)).ι := by
  rw [← horn_preimage_eq]
  let b := SSet.stdSimplex.{u}.map (lastMap (n + 1))
  let E := extensions cut i.simplex
  let j := Λ[n + 1, Fin.last (n + 1)].ι
  have sq := isPullback_partialJoin b E j
  have : Mono (partialJoinMap b E j) :=
    (MorphismProperty.monomorphisms SSet.{u}).of_isPullback sq.flip
      (MorphismProperty.monomorphisms.infer_property j)
  have hr : Subcomplex.range (partialJoinMap b E j) =
      (Λ[n + 1, Fin.last (n + 1)]).preimage (partialJoinProj b E) := by
    rw [range_eq_preimage sq, show Subcomplex.range j = Λ[n + 1, Fin.last (n + 1)] from
      range_iso_ι (Iso.refl _)]
  have h1 : ContractibleSpace (toTop.obj (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})) :=
    (RealizationEquiv.of_llp (llp_of_anodyne
      (anodyneExtensions.horn_ι _))).contractibleSpace
  have h2 : ContractibleSpace (toTop.obj (partialJoin (j ≫ b) E)) :=
    (realizationEquiv_partialJoinProj E (j ≫ b)).contractibleSpace
  have h3 : ContractibleSpace (toTop.obj (partialJoin b E)) :=
    (realizationEquiv_partialJoinProj E b).contractibleSpace
  rw [← hr]
  have h4 : ContractibleSpace (toTop.obj (Subcomplex.range (partialJoinMap b E j) : SSet.{u})) :=
    (RealizationEquiv.of_isIso (Subcomplex.toRange (partialJoinMap b E j))).contractibleSpace'
  exact (RealizationEquiv.of_contractible _).llp

variable (h : ∀ (n : ℕ) (x : K _⦋n⦌), (∀ j, vert cut x j ≠ 1) →
  ContractibleSpace (toTop.obj (extensions cut x)))

include h in
/-- **Attaching the simplices with one more level.** -/
private lemma llp_levelFiltration (n : ℕ) :
    hurewiczSing.llp (Subcomplex.homOfLE (levelFiltration_le cut n)) := by
  let P : FrontIndex cut n → SSet.{u} := fun i => extJoin cut i.simplex
  let β : sigmaObj P ⟶ frontLevelled cut := sigmaDesc P joinMap
  let β' : sigmaObj P ⟶ levelFiltration cut (n + 1) := Subcomplex.lift β (by
    rintro ⟨⟨k⟩⟩ _ ⟨⟨i, s⟩, rfl⟩
    exact card_finiteLevels_le i _)
  let W₀ : (sigmaObj P).Subcomplex := (levelFiltration cut n).preimage β
  let t : (W₀ : SSet.{u}) ⟶ levelFiltration cut n := Subcomplex.lift (W₀.ι ≫ β) (by
    rintro k _ ⟨w, rfl⟩; exact w.2)
  refine llp_of_attach (t := t) (l := W₀.ι) (b := β') rfl ?_ ?_ ?_ ?_
  · intro k x y hxy
    have h1 : β.app _ y = x.1 := (congrArg Subtype.val hxy).symm
    have h2 : β.app _ y ∈ (levelFiltration cut n).obj _ := by rw [h1]; exact x.2
    exact ⟨⟨y, h2⟩, rfl⟩
  · rintro k ⟨z, hz⟩
    by_cases hn : (finiteLevels z.1.2).card ≤ n
    · exact .inl ⟨⟨z, hn⟩, rfl⟩
    · have h1 : (finiteLevels z.1.2).card = n + 1 := le_antisymm hz (not_le.mp hn)
      obtain ⟨i, s, hs⟩ := exists_joinMap z h1
      exact .inr ⟨⟨i, s⟩, Subtype.ext hs⟩
  · rintro k ⟨i, s⟩ ⟨i', s'⟩ hxy
    have h1 : (joinMap i).app _ s = (joinMap i').app _ s' := congrArg Subtype.val hxy
    by_cases hn : (finiteLevels ((joinLevels i).app _ (PartialJoinSimplex.base s))).card ≤ n
    · exact .inl ⟨⟨⟨i, s⟩, hn⟩, rfl⟩
    · exact .inr (joinMap_injective s s' h1 hn)
  · refine llp_sigma P W₀ fun i => ?_
    have := h n i.simplex i.front
    exact llp_joinPart cut i

/-- For a map `cut : K ⟶ Δ[1]`, the subcomplex of the simplices of `K` all of whose vertices lie
over one. -/
def lastPart : K.Subcomplex where
  obj k := {x | ∀ j, vert cut (k := k.unop.len) x j = 1}
  map {k l} θ x hx j := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    exact (vert_map cut θ.unop x j).trans (hx _)

include h in
/-- **The part over the last vertex.** Let `cut : K ⟶ Δ[1]` be a map of simplicial sets. Suppose
that, for every simplex of `K` with no vertex over one, the simplicial set of its extensions by
vertices over one has contractible realization. Then the inclusion in `K` of the part over one
realizes to a homotopy equivalence. -/
theorem realizationEquiv_lastPart : RealizationEquiv (lastPart cut).ι := by
  have h0 : hurewiczSing.llp (levelFiltration cut 0).ι := by
    refine llp_of_sequence (levelFiltration cut) (levelFiltration_le cut)
      (llp_levelFiltration cut h) fun k z => ⟨k + 1, ?_⟩
    exact ((Finset.card_erase_le).trans Finset.card_image_le).trans (by simp)
  let c : (lastPart cut : SSet.{u}) ⟶ levelFiltration cut 0 := Subcomplex.lift
    (Subcomplex.lift (lift (lastPart cut).ι (toTopLevels (fun _ _ => ⊤) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ => rfl))) (by
        rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
        exact ⟨fun a => iff_of_true rfl (x.2 a), fun a b _ ha => absurd rfl ha⟩)) (by
      rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
      refine (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun a ha => ?_)).le
      obtain ⟨h1, j, h2⟩ := mem_finiteLevels.mp ha
      exact h1 h2.symm)
  have : IsIso c := by
    have : ∀ k, IsIso (c.app k) := by
      rintro ⟨⟨k⟩⟩
      rw [isIso_iff_bijective]
      constructor
      · intro x y hxy
        exact Subtype.ext (congrArg (fun z => z.1.1.1) hxy)
      · rintro ⟨⟨⟨y, f⟩, hy⟩, hz⟩
        have hf (j : Fin (k + 1)) : tlev f j = ⊤ := by
          by_contra hj
          have h1 : tlev f j ∈ finiteLevels f := mem_finiteLevels.mpr ⟨hj, j, rfl⟩
          rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hz)] at h1
          exact absurd h1 (Finset.notMem_empty _)
        refine ⟨⟨y, fun j => (hy.1 j).mp (hf j)⟩, Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
        exact tlev_ext fun j => (hf j).symm
    exact NatIso.isIso_of_isIso_app c
  have e : (lastPart cut).ι = c ≫ (levelFiltration cut 0).ι ≫ frontProj cut := rfl
  rw [e]
  exact (RealizationEquiv.of_isIso c).comp
    ((RealizationEquiv.of_llp h0).comp (realizationEquiv_frontProj cut))

end SSet
