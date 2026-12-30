/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.Quasicategory.SpecialOuterHorn
public import MathlibExt.AlgebraicTopology.SimplicialSet.PairingExtension
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import MathlibExt.AlgebraicTopology.FullEnhancedSubcategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

/-!
# Equivalences between functors to a quasicategory

Let `S` be a simplicial set and `C` a quasicategory. An edge of the functor quasicategory
`(ihom S).obj C` is an equivalence as soon as its image under the evaluation at every vertex of `S`
is an equivalence of `C` (`SSet.isEquivalenceEdge_of_pointwise`).

The file also relates the fillers of horns along a pairing to equivalences: a horn attached by a
pairing can be filled if it is an inner horn (`SSet.cellLift_of_inner`), or if it is the outer horn
missing the face `0` and its first edge is sent to an equivalence (`SSet.cellLift_of_special`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open MathlibExt.AlgebraicTopology.QuasicategoricalModels

universe u

namespace SSet

section cells
variable {X : SSet.{u}} {A : X.Subcomplex} {U V : SSet.{u}} {p : U ⟶ V}
  {f : (A : SSet.{u}) ⟶ U} {g : X ⟶ V}

lemma cellLift_of_inner [InnerFibration p] {d : ℕ} (i : Fin (d + 2)) (h0 : 0 < i)
    (h1 : i < Fin.last _) (y : X _⦋d + 1⦌) : Subcomplex.CellLift p f g d i y := by
  intro w hw _
  have : HasLiftingProperty (Λ[d + 1, i].ι : _ ⟶ Δ[d + 1]) p :=
    InnerFibration.mem _ (horn_ι_mem_innerHornInclusions h0 h1)
  have sq : CommSq w Λ[d + 1, i].ι p (yonedaEquiv.symm y ≫ g) := ⟨hw⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

lemma cellLift_of_special [InnerFibration p] [Quasicategory V] {d : ℕ} (y : X _⦋d + 2⦌)
    (hA : X.map (firstEdge (d + 1)).op y ∈ A.obj _)
    (he : IsEquivalenceEdge U (f.app _ ⟨_, hA⟩)) : Subcomplex.CellLift p f g (d + 1) 0 y := by
  intro w hw hwf
  refine exists_horn_lift_of_faces (exists_outerHorn_lift d p
    (fun j hj => yonedaEquiv (horn.ι 0 j hj ≫ w)) _
    ((hornCompat_iff _).mpr (horn.IsCompatible.of_hom w)) (app_yonedaEquiv_ι_comp hw) ?_)
  have e : U.map (firstEdge d).op (yonedaEquiv (horn.ι 0 (Fin.last _) Fin.last_pos.ne' ≫ w)) =
      w.app _ ((Λ[d + 2, 0] : SSet.{u}).map (firstEdge d).op
        (yonedaEquiv (horn.ι 0 (Fin.last _) Fin.last_pos.ne'))) := by
    rw [yonedaEquiv_comp]; exact (NatTrans.naturality_apply w _ _).symm
  rw [e]
  have key : (yonedaEquiv.symm y).app _ ((Λ[d + 2, 0] : SSet.{u}).map (firstEdge d).op
      (yonedaEquiv (horn.ι 0 (Fin.last _) Fin.last_pos.ne'))).1 =
        X.map (firstEdge (d + 1)).op y := by
    rw [horn.yonedaEquiv_ι]
    change (yonedaEquiv.symm y).app _
      (stdSimplex.objEquiv.symm (firstEdge d ≫ SimplexCategory.δ (Fin.last _))) = _
    rw [firstEdge_comp_δ _ _ (by simp)]; rfl
  rw [hwf _ _ (by rw [key]; exact hA)]
  convert he

end cells

section prism

/- The first edge of the horn `Λ[2, 0]`. -/
private def hornEdge : (Λ[2, 0] : SSet.{u}) _⦋1⦌ := horn.face 0 2 (by decide)

private lemma hornEdge_val : (hornEdge.{u}).1 = stdSimplex.objEquiv.symm (firstEdge 1) := by
  change yonedaEquiv (stdSimplex.δ 2) = _
  rw [← firstEdge_comp_δ 0 2 (by decide), firstEdge_zero, Category.id_comp]
  rfl

private lemma quasicategory_tensorUnit : Quasicategory (𝟙_ SSet.{u}) :=
  (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).mpr
    ⟨innerFibrations.id_mem _⟩

variable {C : SSet.{u}} [Quasicategory C]

open prodStdSimplex prodStdSimplex.pairingCore in
private lemma exists_prism_extension (n : ℕ) (φ : (Subcomplex.unionProd.{u} Λ[2, 0] ∂Δ[n] :
    SSet.{u}) ⟶ C) (h : IsEquivalenceEdge C (φ.app _ ((Subcomplex.unionProd.ι₂ _ _).app _
      ((hornEdge, stdSimplex.const n 0 _) : ((Λ[2, 0] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌)))) :
    ∃ ψ : Δ[2] ⊗ Δ[n] ⟶ C, (Subcomplex.unionProd Λ[2, 0] ∂Δ[n]).ι ≫ ψ = φ := by
  obtain ⟨F, hF, -⟩ := (pairingCore.{u} (0 : Fin 2) n).exists_lift
    (p := CartesianMonoidalCategory.toUnit C) (f := φ) (g := CartesianMonoidalCategory.toUnit _)
    (CartesianMonoidalCategory.toUnit_unique _ _) (by
      have hC : InnerFibration (CartesianMonoidalCategory.toUnit C) :=
        (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp
          inferInstance
      have hV : Quasicategory (𝟙_ SSet.{u}) := quasicategory_tensorUnit
      rintro ⟨x, d, hd, l, hl⟩
      change Subcomplex.CellLift _ _ _ d l.castSucc (x.cast hd).simplex
      by_cases h0 : l = 0
      · subst h0
        obtain ⟨i₂, hi₂⟩ := mem_range_left x hd 2 (by decide)
        obtain ⟨i₀, hi₀⟩ := mem_range_right x hd 0
        obtain _ | d := d
        · exfalso
          have h1 := hl.simplex_fst_castSucc
          have h2 := hl.simplex_fst_succ
          fin_cases i₂
          · rw [show ((fun i => i) ⟨0, _⟩ : Fin 2) = Fin.castSucc 0 from rfl] at hi₂
            simp_all
          · simp_all
        · have ht : (x.cast hd).simplex.2 0 = 0 := by
            have := stdSimplex.monotone_apply (x.cast hd).simplex.2 (Fin.zero_le i₀)
            exact le_antisymm (this.trans_eq hi₀) (Fin.zero_le _)
          have key : (Δ[2] ⊗ Δ[n]).map (firstEdge (d + 1)).op (x.cast hd).simplex =
              (Subcomplex.unionProd Λ[2, 0] ∂Δ[n]).ι.app _ ((Subcomplex.unionProd.ι₂ _ _).app _
                ((hornEdge, stdSimplex.const n 0 _) : ((Λ[2, 0] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌)) := by
            refine Prod.ext ?_ ?_
            · change (Δ[2] : SSet.{u}).map (firstEdge (d + 1)).op (x.cast hd).simplex.1 =
                (hornEdge.{u}).1
              rw [hornEdge_val]
              refine stdSimplex.ext _ _ fun i => ?_
              fin_cases i
              · exact hl.simplex_fst_castSucc
              · exact hl.simplex_fst_succ
            · refine stdSimplex.ext _ _ fun i => ?_
              fin_cases i
              · exact ht
              · exact hl.simplex_snd_succ.trans ht
          refine cellLift_of_special _ (by rw [key]; exact Subtype.property _) ?_
          convert h using 2
          exact Subtype.ext key
      · refine cellLift_of_inner _ ?_ (Fin.castSucc_lt_last l) _
        rw [← Fin.castSucc_zero, Fin.castSucc_lt_castSucc_iff]
        exact Fin.pos_of_ne_zero h0)
  exact ⟨F, hF⟩

private lemma exists_horn_extension (S : SSet.{u}) (φ : (Λ[2, 0] : SSet.{u}) ⊗ S ⟶ C)
    (h : ∀ s : S _⦋0⦌, IsEquivalenceEdge C (φ.app _ ((hornEdge, S.σ 0 s) :
      ((Λ[2, 0] : SSet.{u}) ⊗ S) _⦋1⦌))) :
    ∃ ψ : Δ[2] ⊗ S ⟶ C, Λ[2, 0].ι ▷ S ≫ ψ = φ := by
  let K := (ihom (Λ[2, 0] : SSet.{u})).obj C
  let r : (ihom Δ[2]).obj C ⟶ K := (MonoidalClosed.pre Λ[2, 0].ι).app C
  let P : K _⦋0⦌ → Prop := fun v => IsEquivalenceEdge C
    ((MonoidalClosed.uncurry (yonedaEquiv.symm v)).app (op ⦋1⦌)
      ((hornEdge, stdSimplex.const 0 0 _) : ((Λ[2, 0] : SSet.{u}) ⊗ Δ[0]) _⦋1⦌))
  have hP {T : SSet.{u}} (b : T ⟶ K) (t : T _⦋0⦌) : P (b.app _ t) ↔ IsEquivalenceEdge C
      ((MonoidalClosed.uncurry b).app (op ⦋1⦌) ((hornEdge, T.σ 0 t) :
        ((Λ[2, 0] : SSet.{u}) ⊗ T) _⦋1⦌)) := by
    have : yonedaEquiv.symm (b.app _ t) = yonedaEquiv.symm t ≫ b := (yonedaEquiv_symm_comp _ _).symm
    simp only [P]
    rw [this, MonoidalClosed.uncurry_natural_left]
    have e : (yonedaEquiv.symm t).app (op ⦋1⦌) (stdSimplex.const 0 0 _) = T.σ 0 t :=
      congrArg (fun f => T.map (Quiver.Hom.op f) t) (Subsingleton.elim _ _)
    rw [← e]
    exact Iff.rfl
  let K' := fullEnhancedSubcategory (X := K) P
  let L' := K'.preimage r
  let q : (L' : SSet.{u}) ⟶ K' := K'.fromPreimage r
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq => ?_⟩
    have w : t ≫ L'.ι ≫ r = ∂Δ[n].ι ≫ b ≫ K'.ι := by
      exact congrArg (fun a => a ≫ K'.ι) sq.w
    have hw : Λ[2, 0].ι ▷ (∂Δ[n] : SSet.{u}) ≫ MonoidalClosed.uncurry (t ≫ L'.ι) =
        (Λ[2, 0] : SSet.{u}) ◁ ∂Δ[n].ι ≫ MonoidalClosed.uncurry (b ≫ K'.ι) := by
      rw [← MonoidalClosed.uncurry_pre_app, ← MonoidalClosed.uncurry_natural_left, ← w,
        Category.assoc]
    let φ' := (Subcomplex.unionProd.isPushout Λ[2, 0] ∂Δ[n]).desc _ _ hw
    have h₁ := (Subcomplex.unionProd.isPushout Λ[2, 0] ∂Δ[n]).inl_desc _ _ hw
    have h₂ := (Subcomplex.unionProd.isPushout Λ[2, 0] ∂Δ[n]).inr_desc _ _ hw
    obtain ⟨ψ, hψ⟩ := exists_prism_extension n φ' (by
      have h3 := (hP (b ≫ K'.ι) (stdSimplex.const n 0 _)).mp
        ((mem_fullEnhancedSubcategory_obj_zero_iff P _).mp (b.app _ (stdSimplex.const n 0 _)).2)
      have h4 := congrArg (fun a : _ ⟶ C => a.app (op ⦋1⦌) ((hornEdge, stdSimplex.const n 0 _) :
        ((Λ[2, 0] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌)) h₂
      exact (congrArg (IsEquivalenceEdge C) h4).mpr h3)
    have hr : MonoidalClosed.curry ψ ≫ r = b ≫ K'.ι := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, ← h₂]
      change _ = _ ≫ φ'
      rw [← hψ, Subcomplex.unionProd.ι₂_ι_assoc]
    refine ⟨⟨⟨Subcomplex.lift (MonoidalClosed.curry ψ) ?_, ?_, ?_⟩⟩⟩
    · rintro m _ ⟨x, rfl⟩
      have := congrArg (fun a => a.app m x) hr
      change r.app m ((MonoidalClosed.curry ψ).app m x) ∈ K'.obj m
      exact (congrArg (· ∈ K'.obj m) this).mpr (b.app m x).2
    · rw [← cancel_mono L'.ι, Category.assoc, Subcomplex.lift_ι]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← h₁]
      change _ = _ ≫ φ'
      rw [← hψ, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [← cancel_mono K'.ι]
      exact hr
  have hS : Subcomplex.range (MonoidalClosed.curry φ) ≤ K' := by
    rw [range_le_fullEnhancedSubcategory_iff]
    intro s
    rw [hP, MonoidalClosed.uncurry_curry]
    exact h s
  have := hq (initial.to S) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to S) q (Subcomplex.lift (MonoidalClosed.curry φ) hS) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨l, hl⟩ : ∃ l : S ⟶ (L' : SSet.{u}), l ≫ L'.ι ≫ r = MonoidalClosed.curry φ :=
    ⟨sq.lift, congrArg (fun a => a ≫ K'.ι) sq.fac_right⟩
  refine ⟨MonoidalClosed.uncurry (l ≫ L'.ι), ?_⟩
  rw [← MonoidalClosed.uncurry_pre_app, Category.assoc]
  exact (congrArg MonoidalClosed.uncurry hl).trans (MonoidalClosed.uncurry_curry φ)

end prism

section equivalences
variable {C : SSet.{u}}

private lemma isEquivalenceEdge_iff_invStruct {x₀ x₁ : C _⦋0⦌} (e : Edge x₀ x₁) :
    IsEquivalenceEdge C e.edge ↔ Nonempty e.InvStruct := by
  constructor
  · rintro ⟨g, a, b, ha₂, ha₀, ha₁, hb₂, hb₀, hb₁⟩
    have h0 : C.δ 0 g = x₀ := by
      rw [← ha₀, ← δ_zero_δ_one, ha₁, e.src_eq]; exact δ_comp_σ_self_apply (S := C) (0 : Fin 1) _
    have h1 : C.δ 1 g = x₁ := by
      rw [← hb₂, δ_one_δ_two, hb₁, e.tgt_eq]; exact δ_comp_σ_succ_apply (S := C) (0 : Fin 1) _
    exact ⟨⟨.mk g h1 h0, .mk a ha₂ ha₀ (by rw [ha₁, e.src_eq]; rfl),
      .mk b hb₂ hb₀ (by rw [hb₁, e.tgt_eq]; rfl)⟩⟩
  · rintro ⟨I⟩
    exact ⟨I.inv.edge, I.homInvId.simplex, I.invHomId.simplex, I.homInvId.d₂, I.homInvId.d₀,
      by rw [I.homInvId.d₁, e.src_eq]; rfl, I.invHomId.d₂, I.invHomId.d₀,
      by rw [I.invHomId.d₁, e.tgt_eq]; rfl⟩

variable [Quasicategory C]

private lemma Edge.CompStruct.of_homotopyR {x₀ x₁ x₂ : C _⦋0⦌} {e e' : Edge x₀ x₁} {g : Edge x₁ x₂}
    {k : Edge x₀ x₂} (A : Edge.CompStruct e g k) (H : Edge.HomotopyR e' e) :
    Nonempty (Edge.CompStruct e' g k) := by
  have K : Edge.HomotopyR (e'.comp g) k := Edge.assoc' H (e'.compStruct g) A
  exact ⟨(e'.compStruct g).unique' K.homotopyL⟩

private lemma isEquivalenceEdge_of_leftInverses {x₀ x₁ : C _⦋0⦌} {e : Edge x₀ x₁} {g : Edge x₁ x₀}
    {e' : Edge x₀ x₁} (A : Edge.CompStruct e g (.id x₀)) (B : Edge.CompStruct g e' (.id x₁)) :
    IsEquivalenceEdge C e.edge := by
  have H : Edge.HomotopyR e' e := Edge.assoc A B (.compId e)
  rw [isEquivalenceEdge_iff_invStruct]
  exact ⟨⟨g, A, Edge.assoc' B H.homotopyL (.idCompId x₁)⟩⟩

private lemma isEquivalenceEdge_of_leftInverse {x₀ x₁ : C _⦋0⦌} {e : Edge x₀ x₁} {g : Edge x₁ x₀}
    (A : Edge.CompStruct e g (.id x₀)) (h : IsEquivalenceEdge C e.edge) :
    IsEquivalenceEdge C g.edge := by
  obtain ⟨I⟩ := (isEquivalenceEdge_iff_invStruct e).mp h
  have H : Edge.HomotopyR g I.inv := Edge.assoc I.invHomId A (.compId I.inv)
  obtain ⟨B⟩ := I.invHomId.of_homotopyR H
  exact (isEquivalenceEdge_iff_invStruct g).mpr ⟨⟨e, B, A⟩⟩

end equivalences

section pointwise
variable (S C : SSet.{u})

/- The map `(ihom S).obj C ⟶ C` which evaluates functors at the vertex `s` of `S`. -/
noncomputable def evalAt (s : S _⦋0⦌) : (ihom S).obj C ⟶ C :=
  CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _) ≫ (ihom.ev S).app C

variable {S C}

private lemma const_app_one {T : SSet.{u}} (s : S _⦋0⦌) (x : T _⦋1⦌) :
    (SSet.const s : T ⟶ S).app (op ⦋1⦌) x = S.σ 0 s :=
  congrArg (fun f => S.map (Quiver.Hom.op f) s) (Subsingleton.elim _ _)

lemma evalAt_app {T : SSet.{u}} (b : T ⟶ (ihom S).obj C) (s : S _⦋0⦌) (x : T _⦋1⦌) :
    (evalAt S C s).app _ (b.app _ x) = (MonoidalClosed.uncurry b).app _
    ((S.σ 0 s, x) : (S ⊗ T) _⦋1⦌) := by
  rw [MonoidalClosed.uncurry_eq]
  exact congrArg (fun t : S _⦋1⦌ => ((ihom.ev S).app C).app (op ⦋1⦌)
    ((t, b.app _ x) : (S ⊗ (ihom S).obj C) _⦋1⦌)) (const_app_one s (b.app _ x))

private lemma exists_horn_retraction :
    ∃ ρ : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1], horn.ι 0 1 (by decide) ≫ ρ = stdSimplex.σ 0 ≫ stdSimplex.δ
    1 ∧ horn.ι 0 2 (by decide) ≫ ρ = 𝟙 _ := by
  let F : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ Δ[1]) := fun j _ =>
    if j = 1 then stdSimplex.σ 0 ≫ stdSimplex.δ 1 else 𝟙 _
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ := (by decide : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → j < k → j = 1 ∧ k = 2) j k hj
      hk hjk
    change stdSimplex.δ 1 ≫ (stdSimplex.σ 0 ≫ stdSimplex.δ 1) = stdSimplex.δ 1 ≫ 𝟙 _
    have : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
      stdSimplex.{u}.δ_comp_σ_succ (i := (0 : Fin 1))
    rw [← Category.assoc, this, Category.id_comp, Category.comp_id]
  exact ⟨hF.desc, hF.ι_desc 1 (by decide), hF.ι_desc 2 (by decide)⟩

variable [Quasicategory C]

private lemma exists_leftInverse_of_pointwise (e : ((ihom S).obj C) _⦋1⦌)
    (h : ∀ s : S _⦋0⦌, IsEquivalenceEdge C ((evalAt S C s).app _ e)) :
    ∃ a : ((ihom S).obj C) _⦋2⦌, ((ihom S).obj C).δ 2 a = e ∧
      ((ihom S).obj C).δ 1 a = ((ihom S).obj C).σ 0 (((ihom S).obj C).δ 1 e) := by
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_horn_retraction.{u}
  let e' : Δ[1] ⊗ S ⟶ C := (β_ _ _).hom ≫ MonoidalClosed.uncurry (yonedaEquiv.symm e)
  obtain ⟨ψ, hψ⟩ := exists_horn_extension S (ρ ▷ S ≫ e') (by
    intro s
    have h1 : ρ.app _ hornEdge = stdSimplex.objEquiv.symm (𝟙 _) := by
      have := congrArg yonedaEquiv hρ₂
      rw [yonedaEquiv_comp, horn.yonedaEquiv_ι] at this
      exact this
    have h2 := evalAt_app (yonedaEquiv.symm e) s (stdSimplex.objEquiv.symm (𝟙 _))
    have h3 : (yonedaEquiv.symm e).app _ (stdSimplex.objEquiv.symm (𝟙 _)) = e :=
      yonedaEquiv.apply_symm_apply e
    rw [h3] at h2
    have h4 := h s
    rw [h2, ← h1] at h4
    exact h4)
  let a : Δ[2] ⟶ (ihom S).obj C := MonoidalClosed.curry ((β_ _ _).hom ≫ ψ)
  have key (j : Fin 3) (hj : j ≠ 0) :
      stdSimplex.δ j ≫ a = (horn.ι 0 j hj ≫ ρ) ≫ yonedaEquiv.symm e := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      ← horn.ι_ι 0 j hj, comp_whiskerRight_assoc, hψ]
    rfl
  refine ⟨yonedaEquiv a, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, key 2 (by decide), hρ₂, Category.id_comp,
      Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, key 1 (by decide), hρ₁]
    rfl

/- Let `C` be a quasicategory. An edge `e` of the functor quasicategory `(ihom S).obj C` is an
equivalence if its image under the evaluation at every vertex of `S` is an equivalence of `C`. -/
theorem isEquivalenceEdge_of_pointwise (e : ((ihom S).obj C) _⦋1⦌)
    (h : ∀ s : S _⦋0⦌, IsEquivalenceEdge C ((evalAt S C s).app _ e)) :
    IsEquivalenceEdge ((ihom S).obj C) e := by
  let F := (ihom S).obj C
  obtain ⟨a, ha₂, ha₁⟩ := exists_leftInverse_of_pointwise e h
  let g := F.δ 0 a
  have hg0 : F.δ 0 g = F.δ 1 e := by
    rw [← δ_zero_δ_one, ha₁]; exact δ_comp_σ_self_apply (S := F) (0 : Fin 1) _
  have hg1 : F.δ 1 g = F.δ 0 e := by rw [← ha₂, δ_zero_δ_two]
  let E : Edge (X := F) (F.δ 1 e) (F.δ 0 e) := .mk e
  let G : Edge (X := F) (F.δ 0 e) (F.δ 1 e) := .mk g hg1 hg0
  let A : Edge.CompStruct E G (.id _) := .mk a ha₂ rfl ha₁
  obtain ⟨b, hb₂, hb₁⟩ := exists_leftInverse_of_pointwise g (fun s => by
    have := isEquivalenceEdge_of_leftInverse ((A.map (evalAt S C s)).ofEq (f₀₂ := .id _) rfl rfl
      (Edge.ext_iff.mp (Edge.map_id _ _))) (h s)
    exact this)
  let e' := F.δ 0 b
  have he0 : F.δ 0 e' = F.δ 0 e := by
    rw [← δ_zero_δ_one, hb₁, hg1]; exact δ_comp_σ_self_apply (S := F) (0 : Fin 1) _
  have he1 : F.δ 1 e' = F.δ 1 e := by rw [← hg0, ← hb₂, δ_zero_δ_two]
  let E' : Edge (X := F) (F.δ 1 e) (F.δ 0 e) := .mk e' he1 he0
  let B : Edge.CompStruct G E' (.id _) := .mk b hb₂ rfl (by rw [hb₁, hg1]; rfl)
  exact isEquivalenceEdge_of_leftInverses A B

end pointwise

end SSet
