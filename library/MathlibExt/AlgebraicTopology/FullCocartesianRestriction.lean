/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
public import MathlibExt.AlgebraicTopology.FullEnhancedSubcategory
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct

/-!
# Cocartesian transport on full subcategories

The first outer horns in dimensions two and three give factorization and
cancellation in the homotopy category over an ordinary base. Restricting
the original horn fillers to a full subcategory only requires closure of
its vertices under transport.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicTopology.FullCocartesianRestriction

open _root_.CategoryTheory SSet _root_.Opposite
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open scoped Simplicial
open SSet.HomotopyCategory

universe u v w

section

variable {X B : SSet.{u}} [Quasicategory X] {p : X ⟶ B}

private def toTwo (X : SSet.{u}) [Quasicategory X] : X.HomotopyCategory ⥤
    Truncated.HomotopyCategory₂ ((truncation 2).obj X) :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    Truncated.HomotopyCategory₂.homMk (fun _ => rfl) (fun h => h.homotopyCategory₂_fac)

private lemma triangle {x y z : X _⦋0⦌} {f : X.Edge x y} {g : X.Edge y z} {k : X.Edge x z}
    (h : homMk f ≫ homMk g = homMk k) : Nonempty (f.CompStruct g k) := by
  have e := congrArg (toTwo X).map h
  rw [(toTwo X).map_comp] at e
  have ht {x y : X _⦋0⦌} (a : X.Edge x y) :
      (toTwo X).map (homMk a) = Truncated.HomotopyCategory₂.homMk a.toTruncated := by
    unfold toTwo homMk
    rw [Truncated.HomotopyCategory.lift_map_homMk]
    exact fun h => h.homotopyCategory₂_fac
  rw [ht, ht, ht] at e
  exact ⟨Edge.CompStruct.ofTruncated (.ofHomotopyCategory₂Fac e)⟩

private lemma edge_surj {x y : X _⦋0⦌} (a : mk x ⟶ mk y) : ∃ e : X.Edge x y, homMk e = a := by
  suffices ∀ {x y : X.HomotopyCategory} (a : x ⟶ y),
      ∃ e : X.Edge (objEquiv x) (objEquiv y), homMk e = a from this a
  intro x y a
  induction a using SSet.HomotopyCategory.hom_rec with
  | homMk f => exact ⟨f, rfl⟩
  | comp a b ha hb =>
    obtain ⟨f, hf⟩ := ha
    obtain ⟨g, hg⟩ := hb
    rw [← hf, ← hg]
    exact ⟨_, (homMk_comp_homMk (Edge.compStruct f g)).symm⟩

set_option maxHeartbeats 800000 in
-- Elaborating the face restrictions of the relative horn uses substantial definitional reduction.
omit [Quasicategory X] in
private lemma factor {x y z : X _⦋0⦌} (e : X.Edge x y) (d : X.Edge x z)
    (he : IsCocartesianEdge p e.edge) (h : p.app _ e.edge = p.app _ d.edge) :
    ∃ l : X.Edge y z, homMk e ≫ homMk l = homMk d ∧
      p.app _ l.edge = B.σ 0 (p.app _ y) := by
  obtain ⟨a, ha, hd⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm e.edge)
    (SSet.yonedaEquiv.symm d.edge) (by simp)
  let b := B.σ 1 (p.app _ e.edge)
  have h₂ : B.δ 2 b = p.app _ e.edge :=
    B.δ_comp_σ_succ'_apply (i := 1) (j := 2) rfl (p.app _ e.edge)
  have h₁ : B.δ 1 b = p.app _ d.edge :=
    (B.δ_comp_σ_self'_apply (i := 1) (j := 1) rfl (p.app _ e.edge)).trans h
  have h₀ : B.δ 0 b = B.σ 0 (p.app _ y) := by
    rw [← e.tgt_eq, SSet.δ_naturality_apply]
    exact B.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _
  have sq : a ≫ p = Λ[2, 0].ι ≫ SSet.yonedaEquiv.symm b := by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, ha, ← Category.assoc, horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, h₂, SSet.yonedaEquiv_symm_comp]
    · rw [← Category.assoc, hd, ← Category.assoc, horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, h₁, SSet.yonedaEquiv_symm_comp]
  obtain ⟨t, ht, hp⟩ := he 0 a _ horn₂₀.ι₀₁ (by
    rw [horn.ι_ι]
    apply congrArg stdSimplex.map
    ext i
    fin_cases i <;> rfl) ha sq
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
  have hs₂ : X.δ 2 s = e.edge := SSet.yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← ha, ← ht, ← Category.assoc, horn.ι_ι])
  have hs₁ : X.δ 1 s = d.edge := SSet.yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hd, ← ht, ← Category.assoc, horn.ι_ι])
  have hsy : X.δ 1 (X.δ 0 s) = y := by
    have H := X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) s
    exact H.symm.trans ((congrArg (X.δ 0) hs₂).trans e.tgt_eq)
  have hsz : X.δ 0 (X.δ 0 s) = z := by
    have H := X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) s
    exact H.symm.trans ((congrArg (X.δ 0) hs₁).trans d.tgt_eq)
  refine ⟨⟨X.δ 0 s, hsy, hsz⟩, homMk_comp_homMk ⟨s, hs₂, rfl, hs₁⟩, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp] at hp
  change p.app _ (X.δ 0 s) = _
  rw [SSet.δ_naturality_apply, SSet.yonedaEquiv.symm.injective hp, h₀]

set_option maxHeartbeats 800000 in
-- Elaborating the face restrictions of the relative horn uses substantial definitional reduction.
omit [Quasicategory X] in
private lemma cancel_triangle {x y : X _⦋0⦌} (e : X.Edge x y) (v : X.Edge y y)
    (he : IsCocartesianEdge p e.edge) (a : e.CompStruct v e)
    (hb : p.app _ a.simplex = B.σ 1 (p.app _ e.edge)) :
    homMk v = 𝟙 (mk y) := by
  -- Two degenerate triangles and the triangle exhibiting `e ≫ v = e` form an
  -- outer horn. Its missing face witnesses that `v` represents the identity.
  let d := Edge.CompStruct.compId e
  let f (j : Fin 4) (_ : j ≠ 0) : Δ[2] ⟶ X :=
    SSet.yonedaEquiv.symm (if j = 3 then a.simplex else d.simplex)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · change stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm d.simplex =
        stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm d.simplex
      rfl
    · change stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm d.simplex =
        stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm a.simplex
      simp
    · change stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm d.simplex =
        stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm a.simplex
      simp
  let b := B.σ 2 (B.σ 1 (p.app _ e.edge))
  have hb' (j : Fin 4) (hj : j ≠ 0) : B.δ j b = B.σ 1 (p.app _ e.edge) := by
    fin_cases j
    · contradiction
    · have h := B.δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) (B.σ 1 (p.app _ e.edge))
      exact h.trans (congrArg (B.σ 1) (B.δ_comp_σ_self'_apply (i := 1) (j := 1) rfl _))
    · exact B.δ_comp_σ_self'_apply (i := 2) (j := 2) rfl _
    · exact B.δ_comp_σ_succ'_apply (i := 2) (j := 3) rfl _
  have sq : hf.desc ≫ p = Λ[3, 0].ι ≫ SSet.yonedaEquiv.symm b := by
    apply horn.hom_ext'
    intro j hj
    rw [hf.ι_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hb' j hj]
    unfold f
    split
    · rw [SSet.yonedaEquiv_symm_comp, hb]
    · rw [SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.σ_naturality_apply p 1 e.edge)
  let j : Δ[1] ⟶ (Λ[3, 0] : SSet.{u}) := stdSimplex.δ 2 ≫ horn.ι 0 3 (by decide)
  have hj : j ≫ Λ[3, 0].ι = firstEdge 1 := by
    unfold j
    rw [Category.assoc, horn.ι_ι]
    unfold firstEdge
    erw [← stdSimplex.map_comp]
    apply congrArg stdSimplex.map
    ext i; fin_cases i <;> rfl
  have hj' : j ≫ hf.desc = SSet.yonedaEquiv.symm e.edge := by
    unfold j
    rw [Category.assoc, hf.ι_desc]
    change stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm a.simplex = _
    simp
  obtain ⟨t, ht, _⟩ := he 1 _ _ j hj hj' sq
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
  have ht' (j : Fin 4) (hj : j ≠ 0) : X.δ j t = if j = 3 then a.simplex else d.simplex := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← horn.ι_ι 0 j hj, Category.assoc, ht, hf.ι_desc]
  have h₁ : X.δ 1 t = d.simplex := ht' 1 (by decide)
  have h₂ : X.δ 2 t = d.simplex := ht' 2 (by decide)
  have h₃ : X.δ 3 t = a.simplex := ht' 3 (by decide)
  have w : v.CompStruct (.id y) (.id y) :=
    ⟨X.δ 0 t,
      (X.δ_comp_δ_apply (i := 0) (j := 2) (by decide) t).symm.trans
        ((congrArg (X.δ 0) h₃).trans a.d₀),
      (X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) t).symm.trans
        ((congrArg (X.δ 0) h₁).trans d.d₀),
      (X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm.trans
        ((congrArg (X.δ 0) h₂).trans d.d₀)⟩
  simpa using homMk_comp_homMk w

end

section

variable {B : Type u} [Category.{v} B]
/-- The nerve of a base category, lifted degreewise to the universe of the total space. -/
public abbrev lifted (B : Type u) [Category.{v} B] := SSet.uliftFunctor.{w, max u v}.obj (nerve B)

variable {E : SSet.{max w u v}} (p : E ⟶ lifted.{u, v, w} B)

/-- The image of an edge in the original, unlifted nerve. -/
@[expose] public def down {x y : E _⦋0⦌} (e : E.Edge x y) :
    (nerve B).Edge (p.app _ x).down (p.app _ y).down :=
  ⟨(p.app _ e.edge).down, congrArg ULift.down (e.map p).src_eq,
    congrArg ULift.down (e.map p).tgt_eq⟩

/-- For a simplicial map `p` into the lifted nerve of `B`, `down p` sends the identity edge
at `x` to the identity edge at the unlifted image of `x`. -/
public lemma down_id (x : E _⦋0⦌) : down p (.id x) = .id (p.app _ x).down :=
  Edge.ext (congrArg ULift.down (SSet.σ_naturality_apply p 0 x))

/-- If a 2-simplex exhibits `c` as a composite of `a` followed by `b`, the arrows of `B`
represented by `down p a` and `down p b` compose to the arrow represented by `down p c`. -/
public lemma down_comp {x y z : E _⦋0⦌} {a : E.Edge x y} {b : E.Edge y z} {c : E.Edge x z}
    (t : a.CompStruct b c) :
    nerve.homEquiv (down p a) ≫ nerve.homEquiv (down p b) = nerve.homEquiv (down p c) :=
  nerve.homEquiv_comp ⟨(p.app _ t.simplex).down,
    congrArg ULift.down (t.map p).d₂, congrArg ULift.down (t.map p).d₀,
    congrArg ULift.down (t.map p).d₁⟩

/-- The functor on the homotopy category induced by projection to a lifted nerve. -/
@[expose] public def project : E.HomotopyCategory ⥤ B :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj E)
    (fun x => nerveEquiv (p.app _ x).down)
    (fun a => nerve.homEquiv (down p (.ofTruncated a)))
    (fun x => by
      change nerve.homEquiv (down p (.id (X := E) x)) = _
      rw [down_id, nerve.homEquiv_id]
      rfl)
    (fun h => down_comp p (Edge.CompStruct.ofTruncated h))

/-- For `p` into the lifted nerve of `B`, the 1-simplex of the nerve of `B` corresponding to
`(project p).map (homMk e)` is the image of the edge `e` under `p` with the lift removed. -/
public lemma project_mk {x y : E _⦋0⦌} (e : E.Edge x y) :
    ComposableArrows.mk₁ ((project p).map (homMk e)) = (p.app _ e.edge).down := by
  have h : (project p).map (homMk e) = nerve.homEquiv (down p e) := by
    unfold project homMk
    rw [Truncated.HomotopyCategory.lift_map_homMk]
    · rfl
    · exact fun h => down_comp p (Edge.CompStruct.ofTruncated h)
  rw [h, nerve.mk₁_homEquiv_apply, ComposableArrows.mk₁_hom]
  rfl

private lemma nerve_two_ext (a b : (nerve B) _⦋2⦌) (h₂ : (nerve B).δ 2 a = (nerve B).δ 2 b)
    (h₀ : (nerve B).δ 0 a = (nerve B).δ 0 b) : a = b := by
  apply ((Nerve.strictSegal B).spineEquiv 2).injective
  change (nerve B).spine 2 a = (nerve B).spine 2 b
  ext i
  rw [spine_arrow, spine_arrow]
  fin_cases i
  · change (nerve B).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op a =
      (nerve B).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op b
    rw [SimplexCategory.mkOfSucc_zero_eq_δ]
    exact h₂
  · change (nerve B).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op a =
      (nerve B).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op b
    rw [SimplexCategory.mkOfSucc_one_eq_δ]
    exact h₀

variable [Quasicategory E]

/-- Over a lifted nerve, a vertical endomorphism fixing a cocartesian edge in the
homotopy category of the total quasicategory is the identity. -/
public lemma cancel {x y : E _⦋0⦌} (e : E.Edge x y) (he : IsCocartesianEdge p e.edge)
    (v : mk y ⟶ mk y) (hv : (project p).map v = 𝟙 _) (h : homMk e ≫ v = homMk e) :
    v = 𝟙 (mk y) := by
  obtain ⟨v, rfl⟩ := edge_surj v
  obtain ⟨a⟩ := triangle h
  apply cancel_triangle e v he a
  have h₀ : p.app _ v.edge = (lifted B).σ 0 (p.app _ y) := by
    apply ULift.ext
    rw [← project_mk, hv]
    change ComposableArrows.mk₁ (𝟙 (nerveEquiv (p.app _ y).down)) =
      (nerve B).σ 0 (p.app _ y).down
    rw [← nerve.σ_zero_nerveEquiv_symm, Equiv.symm_apply_apply]
  have hb₂ := (a.map p).d₂.trans (Edge.CompStruct.compId (e.map p)).d₂.symm
  have hb₀ := (a.map p).d₀.trans (h₀.trans (Edge.CompStruct.compId (e.map p)).d₀.symm)
  apply ULift.ext
  exact nerve_two_ext _ _ (congrArg ULift.down hb₂) (congrArg ULift.down hb₀)

omit [Quasicategory E] in
/-- Over a lifted nerve, an edge over the same base arrow as a cocartesian edge factors
through it by a vertical arrow in the homotopy category. -/
public lemma factor_over {x y z : E _⦋0⦌} (e : E.Edge x y) (d : E.Edge x z)
    (he : IsCocartesianEdge p e.edge)
    (h : ComposableArrows.mk₁ ((project p).map (homMk e)) =
      ComposableArrows.mk₁ ((project p).map (homMk d))) :
    ∃ l : mk y ⟶ mk z, homMk e ≫ l = homMk d ∧
      ComposableArrows.mk₁ ((project p).map l) =
        ComposableArrows.mk₁ ((project p).map (𝟙 (mk y))) := by
  rw [project_mk, project_mk] at h
  obtain ⟨l, hl, hv⟩ := factor e d he (ULift.ext h)
  refine ⟨homMk l, hl, ?_⟩
  rw [← homMk_id, project_mk, project_mk, hv, Edge.id_edge, SSet.σ_naturality_apply]

end

variable {X B : SSet.{u}} {p : X ⟶ B} (P : X _⦋0⦌ → Prop)

private lemma restrictEdge (e : (X.fullEnhancedSubcategory P : SSet) _⦋1⦌)
    (h : IsCocartesianEdge p e.val) :
    IsCocartesianEdge ((X.fullEnhancedSubcategory P).ι ≫ p) e := by
  intro n a b j hj hja sq
  let i := (X.fullEnhancedSubcategory P).ι
  obtain ⟨c, hc, hc'⟩ := h n (a ≫ i) b j hj (by
    rw [← Category.assoc, hja, SSet.yonedaEquiv_symm_comp]; rfl) (by rwa [Category.assoc])
  have : HasLiftingProperty Λ[n + 2, 0].ι i :=
    hasLiftingProperty_fullEnhancedSubcategory_ι P _ (fun x => ⟨⟨x, by simp⟩, rfl⟩)
  have s : CommSq a Λ[n + 2, 0].ι i c := ⟨hc.symm⟩
  exact ⟨s.lift, s.fac_left, by rw [← Category.assoc, s.fac_right, hc']⟩

/-- A full subcategory closed under cocartesian transport inherits the cocartesian fibration. -/
public lemma restrictFibration (h : CocartesianFibration p)
    (hp : ∀ e : X _⦋1⦌, IsCocartesianEdge p e → P (X.δ 1 e) → P (X.δ 0 e)) :
    CocartesianFibration ((X.fullEnhancedSubcategory P).ι ≫ p) := by
  have := h.inner
  refine ⟨⟨innerFibrations.comp_mem _ _ (mem_innerFibrations _) h.inner.mem⟩, ?_⟩
  intro b x hx
  obtain ⟨e, he, hb, hc⟩ := h.lift b x.val hx
  have h₁ : P (X.δ 1 e) := he.symm ▸ (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp x.property
  have hm : e ∈ (X.fullEnhancedSubcategory P).obj (op ⦋1⦌) := by
    rw [mem_fullEnhancedSubcategory_obj_iff_forall_fin]
    intro i
    fin_cases i
    · erw [show ⦋0⦌.const ⦋1⦌ 0 = SimplexCategory.δ 1 by ext j; fin_cases j; rfl]
      exact h₁
    · erw [show ⦋0⦌.const ⦋1⦌ 1 = SimplexCategory.δ 0 by ext j; fin_cases j; rfl]
      exact hp e hc h₁
  exact ⟨⟨e, hm⟩, Subtype.ext he, hb, restrictEdge P _ hc⟩
end MathlibExt.AlgebraicTopology.FullCocartesianRestriction
