/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PartialJoin
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.LevelledCylinder

/-!
# Levels on the front part of a simplicial set over an edge

Let `cut : K ⟶ Δ[1]` be a map of simplicial sets. Adding levels to the vertices over zero of the
simplices of `K`, such that simplices are degenerate along vertices of the same level, does not
change the homotopy type of the realization.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

open BasePullback Connection

variable {K : SSet.{u}} (cut : K ⟶ Δ[1])

/-- For a map `cut : K ⟶ Δ[1]`, the simplicial set of the simplices of `K` with a level, a natural
number or infinity, for every vertex, which is infinite exactly at the vertices over one, such that
the simplex is degenerate along vertices of the same finite level. -/
def frontLevelled : (K ⊗ topLevels).Subcomplex where
  obj k := {z | (∀ a : Fin (k.unop.len + 1), tlev (k := k.unop.len) z.2 a = ⊤ ↔
      vert cut (k := k.unop.len) z.1 a = 1) ∧
    ∀ a b : Fin (k.unop.len + 1), tlev (k := k.unop.len) z.2 a = tlev z.2 b →
      tlev (k := k.unop.len) z.2 a ≠ ⊤ → ConstOn (k := k.unop.len) z.1 a b}
  map {k l} θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    rintro ⟨y, f⟩ ⟨h₁, h₂⟩
    refine ⟨fun a => ?_, fun a b hab ha => ?_⟩
    · refine (h₁ (θ.unop a)).trans ?_
      exact iff_of_eq (congrArg (· = 1) (vert_map cut θ.unop y a).symm)
    · exact ConstOn.map θ.unop (h₂ (θ.unop a) (θ.unop b) hab ha)

/-- The projection from `frontLevelled cut` to `K` forgetting the levels. -/
def frontProj : (frontLevelled cut : SSet.{u}) ⟶ K := (frontLevelled cut).ι ≫ fst K topLevels

/-- The homotopy between two sequences of levels, the first below the second. -/
private def mixLevels {X : SSet.{u}} (φ ψ : ∀ {k : ℕ}, X _⦋k⦌ → Fin (k + 1) → WithTop ℕ)
    (hφ : ∀ {k : ℕ} (x : X _⦋k⦌), Monotone (φ x)) (hψ : ∀ {k : ℕ} (x : X _⦋k⦌), Monotone (ψ x))
    (hφψ : ∀ {k : ℕ} (x : X _⦋k⦌) (j), φ x j ≤ ψ x j)
    (natφ : ∀ {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (x : X _⦋k⦌) (j), φ (X.map θ.op x) j = φ x (θ j))
    (natψ : ∀ {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (x : X _⦋k⦌) (j), ψ (X.map θ.op x) j = ψ x (θ j)) :
    X ⊗ Δ[1] ⟶ topLevels :=
  toTopLevels (fun x j => if x.2 j = 0 then φ x.1 j else ψ x.1 j) (by
      intro k x i j hij
      have h0 : x.2 i ≤ x.2 j := stdSimplex.monotone_apply x.2 hij
      change (if x.2 i = 0 then _ else _) ≤ if x.2 j = 0 then _ else _
      split_ifs with h3 h4 h4
      · exact hφ x.1 hij
      · exact (hφ x.1 hij).trans (hφψ x.1 j)
      · exact absurd (Fin.le_zero_iff.mp (h4 ▸ h0)) h3
      · exact hψ x.1 hij)
    (by
      intro k l θ x j
      change (if x.2 (θ j) = 0 then φ (X.map θ.op x.1) j else ψ (X.map θ.op x.1) j) = _
      rw [natφ, natψ])

/-- The part of the front-levelled replacement over a simplex is contractible. -/
private lemma contractibleSpace_frontLevelled_simplex {n : ℕ} (σ : Δ[n] ⟶ K) :
    ContractibleSpace (toTop.obj
      ((frontLevelled cut).preimage (σ ▷ topLevels) : SSet.{u})) := by
  let T : SSet.{u} := Δ[n] ⊗ topLevels
  let G : T.Subcomplex := (frontLevelled cut).preimage (σ ▷ topLevels)
  let c : Δ[n] ⟶ Δ[1] := σ ≫ cut
  -- Simplices on which the vertices agree are constant.
  have hc {k : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋k⦌) {a b : Fin (k + 1)} (h : θ a = θ b) :
      ConstOn (σ.app _ θ) a b := by
    have e : σ.app _ θ = K.map (stdSimplex.objEquiv θ).op (yonedaEquiv σ) := by
      conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ]
      rw [yonedaEquiv_symm_app]
    rw [e]
    exact constOn_map_of_eq _ _ h
  have hG {k : ℕ} (x : T _⦋k⦌) : x ∈ G.obj _ ↔ (∀ a, tlev x.2 a = ⊤ ↔ vert c x.1 a = 1) ∧
      ∀ a b, tlev x.2 a = tlev x.2 b → tlev x.2 a ≠ ⊤ → ConstOn (σ.app _ x.1) a b := Iff.rfl
  have mk {X : SSet.{u}} (g : X ⟶ T)
      (h₀ : ∀ {k : ℕ} (x : X _⦋k⦌) (a : Fin (k + 1)),
        tlev (g.app _ x).2 a = ⊤ ↔ vert c (g.app _ x).1 a = 1)
      (h : ∀ {k : ℕ} (x : X _⦋k⦌) (a b : Fin (k + 1)), a ≤ b →
        tlev (g.app _ x).2 a = tlev (g.app _ x).2 b → tlev (g.app _ x).2 a ≠ ⊤ →
        (g.app _ x).1 a = (g.app _ x).1 b ∨ ConstOn (σ.app _ (g.app _ x).1) a b) :
      Subcomplex.range g ≤ G := by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
    refine (hG _).mpr ⟨h₀ x, fun a b hab ha hle => ?_⟩
    rcases h x a b hle hab ha with h' | h'
    · exact hc _ h' hle
    · exact h' hle
  -- The levels given by the vertices.
  let w {k : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋k⦌) (j : Fin (k + 1)) : WithTop ℕ :=
    if vert c θ j = 1 then ⊤ else WithTop.some (θ j : ℕ)
  have hwt {k : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋k⦌) (j : Fin (k + 1)) :
      w θ j = ⊤ ↔ vert c θ j = 1 := by
    change (if vert c θ j = 1 then ⊤ else WithTop.some (θ j : ℕ)) = ⊤ ↔ _
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (WithTop.coe_ne_top) h
  have hwf {k : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋k⦌) (j : Fin (k + 1)) (h : w θ j ≠ ⊤) :
      w θ j = WithTop.some (θ j : ℕ) := ite_eq_right fun h' => h ((hwt θ j).mpr h')
  have hwm {k : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋k⦌) : Monotone (w θ) := by
    intro i j hij
    by_cases h : w θ j = ⊤
    · rw [h]; exact le_top
    · have h1 : w θ i ≠ ⊤ := fun h' => h ((hwt θ j).mpr (by
        have h2 := vert_mono c θ hij
        rw [(hwt θ i).mp h'] at h2
        exact le_antisymm (Fin.le_last _) h2))
      rw [hwf θ i h1, hwf θ j h]
      exact WithTop.coe_le_coe.mpr (Fin.le_def.mp (stdSimplex.monotone_apply θ hij))
  have hwn {k l : ℕ} (α : ⦋l⦌ ⟶ ⦋k⦌) (θ : (Δ[n] : SSet.{u}) _⦋k⦌) (j : Fin (l + 1)) :
      w ((Δ[n] : SSet.{u}).map α.op θ) j = w θ (α j) := by
    change (if vert c _ j = 1 then _ else _) = if vert c θ (α j) = 1 then _ else _
    rw [vert_map]
    rfl
  have hwi {k : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋k⦌) {a b : Fin (k + 1)} (h : w θ a = w θ b)
      (ha : w θ a ≠ ⊤) : θ a = θ b := by
    refine Fin.ext (WithTop.coe_injective ?_)
    rw [← hwf θ a ha, h, hwf θ b (h ▸ ha)]
  let vl : Δ[n] ⟶ topLevels := toTopLevels w hwm hwn
  let s : Δ[n] ⟶ G := Subcomplex.lift (lift (𝟙 _) vl) (mk _ (fun x a => hwt x a)
    fun x a b _ h ha => .inl (hwi x h ha))
  let r : (G : SSet.{u}) ⟶ Δ[n] := G.ι ≫ fst _ _
  -- The levels bounded below by the vertices.
  let μ {k : ℕ} (x : (G : SSet.{u}) _⦋k⦌) (j : Fin (k + 1)) : WithTop ℕ :=
    max (tlev x.1.2 j) (w x.1.1 j)
  have hμt {k : ℕ} (x : (G : SSet.{u}) _⦋k⦌) (j : Fin (k + 1)) :
      μ x j = ⊤ ↔ vert c x.1.1 j = 1 := by
    have h1 := ((hG x.1).mp x.2).1 j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases max_eq_top.mp h with h' | h'
      exacts [h1.mp h', (hwt _ _).mp h']
    · exact max_eq_top.mpr (.inl (h1.mpr h))
  have hμm {k : ℕ} (x : (G : SSet.{u}) _⦋k⦌) : Monotone (μ x) :=
    fun _ _ hij => max_le_max (tlev_mono _ hij) (hwm _ hij)
  have hμn {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (x : (G : SSet.{u}) _⦋k⦌) (j : Fin (l + 1)) :
      μ ((G : SSet.{u}).map θ.op x) j = μ x (θ j) := congrArg (max _) (hwn θ x.1.1 j)
  have hμ {k : ℕ} (x : (G : SSet.{u}) _⦋k⦌) {a b : Fin (k + 1)} (hab : a ≤ b)
      (h : μ x a = μ x b) (ha : μ x a ≠ ⊤) :
      x.1.1 a = x.1.1 b ∨ ConstOn (σ.app _ x.1.1) a b := by
    have h1 : tlev x.1.2 a ≤ tlev x.1.2 b := tlev_mono _ hab
    have h2 : w x.1.1 a ≤ w x.1.1 b := hwm _ hab
    have ha' := max_eq_top.not.mp ha
    have hb' := max_eq_top.not.mp (h ▸ ha)
    push Not at ha' hb'
    by_cases h3 : tlev x.1.2 a = tlev x.1.2 b
    · exact .inr (((hG x.1).mp x.2).2 a b h3 ha'.1)
    · refine .inl (hwi _ ?_ ha'.2)
      have h4 : tlev x.1.2 a < tlev x.1.2 b := lt_of_le_of_ne h1 h3
      have h5 : max (tlev x.1.2 a) (w x.1.1 a) = max (tlev x.1.2 b) (w x.1.1 b) := h
      rcases le_total (tlev x.1.2 a) (w x.1.1 a) with h6 | h6
      · rw [max_eq_right h6] at h5
        exact le_antisymm h2 (h5 ▸ le_max_right _ _)
      · rw [max_eq_left h6] at h5
        exact absurd (h5 ▸ le_max_left _ _) (not_le.mpr h4)
  let m : (G : SSet.{u}) ⟶ G := Subcomplex.lift (lift r (toTopLevels μ hμm hμn))
    (mk _ (fun x a => hμt x a) fun x a b hab h ha => hμ x hab h ha)
  let L₁ : (G : SSet.{u}) ⊗ Δ[1] ⟶ topLevels := mixLevels (fun x => tlev x.1.2) μ
    (fun x => tlev_mono _) hμm (fun x j => le_max_left _ _) (fun _ _ _ => rfl) hμn
  let L₂ : (G : SSet.{u}) ⊗ Δ[1] ⟶ topLevels := mixLevels (fun x => w x.1.1) μ
    (fun x => hwm _) hμm (fun x j => le_max_right _ _) (fun θ x j => hwn θ x.1.1 j) hμn
  let H₁ : (G : SSet.{u}) ⊗ Δ[1] ⟶ G := Subcomplex.lift (lift (fst _ _ ≫ r) L₁) (by
    refine mk _ (fun {k} x a => ?_) fun {k} x a b hab h ha => ?_
    · change (if x.2 a = 0 then tlev x.1.1.2 a else μ x.1 a) = ⊤ ↔ _
      split_ifs
      exacts [((hG x.1.1).mp x.1.2).1 a, hμt x.1 a]
    · have h0 : x.2 a ≤ x.2 b := stdSimplex.monotone_apply x.2 hab
      have h1 : tlev x.1.1.2 a ≤ tlev x.1.1.2 b := tlev_mono _ hab
      have h' : (if x.2 a = 0 then tlev x.1.1.2 a else μ x.1 a) =
        if x.2 b = 0 then tlev x.1.1.2 b else μ x.1 b := h
      have ha' : (if x.2 a = 0 then tlev x.1.1.2 a else μ x.1 a) ≠ ⊤ := ha
      split_ifs at h' ha' with h3 h4 h4
      · exact .inr (((hG x.1.1).mp x.1.2).2 a b h' ha')
      · exact .inr (((hG x.1.1).mp x.1.2).2 a b
          (le_antisymm h1 ((le_max_left _ _).trans h'.ge)) ha')
      · exact absurd (Fin.le_zero_iff.mp (h4 ▸ h0)) h3
      · exact hμ x.1 hab h' ha')
  let H₂ : (G : SSet.{u}) ⊗ Δ[1] ⟶ G := Subcomplex.lift (lift (fst _ _ ≫ r) L₂) (by
    refine mk _ (fun {k} x a => ?_) fun {k} x a b hab h ha => ?_
    · change (if x.2 a = 0 then w x.1.1.1 a else μ x.1 a) = ⊤ ↔ _
      split_ifs
      exacts [hwt _ a, hμt x.1 a]
    · have h0 : x.2 a ≤ x.2 b := stdSimplex.monotone_apply x.2 hab
      have h2 : w x.1.1.1 a ≤ w x.1.1.1 b := hwm _ hab
      have h' : (if x.2 a = 0 then w x.1.1.1 a else μ x.1 a) =
        if x.2 b = 0 then w x.1.1.1 b else μ x.1 b := h
      have ha' : (if x.2 a = 0 then w x.1.1.1 a else μ x.1 a) ≠ ⊤ := ha
      split_ifs at h' ha' with h3 h4 h4
      · exact .inl (hwi _ h' ha')
      · exact .inl (hwi _ (le_antisymm h2 ((le_max_right _ _).trans h'.ge)) ha')
      · exact absurd (Fin.le_zero_iff.mp (h4 ▸ h0)) h3
      · exact hμ x.1 hab h' ha')
  have hs : RealizationEquiv s :=
    realizationEquiv_of_zigzag s r m rfl H₁ H₂ rfl rfl rfl rfl
  exact hs.contractibleSpace'

private lemma isPullback_frontProj {n : ℕ} (σ : Δ[n] ⟶ K) :
    IsPullback (Subcomplex.lift (((frontLevelled cut).preimage (σ ▷ topLevels)).ι ≫
        (σ ▷ topLevels)) (by rintro k _ ⟨x, rfl⟩; exact x.2))
      (((frontLevelled cut).preimage (σ ▷ topLevels)).ι ≫ fst _ _) (frontProj cut) σ := by
  refine .of_isLimit (PullbackCone.IsLimit.mk (by rfl)
    (fun s => Subcomplex.lift (lift s.snd (s.fst ≫ (frontLevelled cut).ι ≫ snd _ _)) ?_)
    (fun s => ?_) (fun s => rfl) (fun s m h₁ h₂ => ?_))
  · rintro k _ ⟨x, rfl⟩
    have h : (s.fst.app k x).1.1 = σ.app k (s.snd.app k x) := congr($s.condition |>.app k x)
    change (σ.app k (s.snd.app k x), (s.fst.app k x).1.2) ∈ (frontLevelled cut).obj k
    rw [← h]
    exact (s.fst.app k x).2
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Subtype.ext (Prod.ext congr($s.condition.symm |>.app k x) rfl)
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Subtype.ext (Prod.ext congr($h₂ |>.app k x) ?_)
    exact congrArg (fun z => z.1.2) congr($h₁ |>.app k x)

/-- **Levels on the front part.** The projection from `frontLevelled cut` to `K` realizes to a
homotopy equivalence. -/
theorem realizationEquiv_frontProj : RealizationEquiv (frontProj cut) := by
  refine realizationEquiv_of_contractible_parts _ fun n σ => ?_
  have e := (isPullback_frontProj cut σ).isoPullback
  have := contractibleSpace_frontLevelled_simplex cut σ
  exact (RealizationEquiv.of_isIso e.hom).contractibleSpace'

end SSet
