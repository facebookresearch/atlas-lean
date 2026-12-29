/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.CylinderHomotopy
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.RealizationFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.Analysis.Convex.Contractible
public import MathlibExt.Analysis.Convex.StdSimplexHull

/-!
# Simplicial deformations, anodyne extensions and Kan fibrations

Inclusions of strong deformation retracts of simplicial sets are anodyne, anodyne extensions have
the left lifting property against the singular simplicial maps of Hurewicz fibrations, and Kan
fibrations are realization fibrations.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra MorphismProperty

namespace SSet

open BasePullback modelCategoryQuillen

/-- A map between simplicial sets with contractible realizations realizes to a homotopy
equivalence. -/
lemma RealizationEquiv.of_contractible {X Y : SSet.{u}} (f : X ⟶ Y)
    [ContractibleSpace (toTop.obj X)] [ContractibleSpace (toTop.obj Y)] : RealizationEquiv f := by
  obtain ⟨x⟩ : Nonempty (toTop.obj X) := inferInstance
  have h {Z : Type u} [TopologicalSpace Z] [ContractibleSpace Z] (g h : C(Z, Z)) :
      g.Homotopic h := by
    obtain ⟨z, hz⟩ := id_nullhomotopic Z
    have h1 : g.Homotopic (.const Z z) := by
      simpa using ContinuousMap.Homotopic.comp hz (.refl g)
    have h2 : h.Homotopic (.const Z z) := by
      simpa using ContinuousMap.Homotopic.comp hz (.refl h)
    exact h1.trans h2.symm
  exact ⟨⟨(toTop.map f).hom, .const _ x, h _ _, h _ _⟩, rfl⟩

/-- The realization of a standard simplex is contractible. -/
instance contractibleSpace_toTop_stdSimplex (n : ℕ) :
    ContractibleSpace (toTop.obj (Δ[n] : SSet.{u})) := by
  have : ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) := by
    have := MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights (ι := Fin (n + 1))
      |>.contractibleSpace (Set.range_nonempty _)
    exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).toHomeomorph.contractibleSpace
  exact ⦋n⦌.toTopHomeo.contractibleSpace

/-- An anodyne extension has the left lifting property against the singular simplicial map of every
Hurewicz fibration. This is a corollary of `SSet.Realization.anodyneLift`, by adjunction. -/
theorem llp_of_anodyne {A B : SSet.{u}} {i : A ⟶ B} (hi : anodyneExtensions i) :
    hurewiczSing.llp i :=
  (llp_hurewiczSing_iff i).mpr fun q hq => Realization.anodyneLift hi q hq

/-- The inclusion `ι₀` or `ι₁` of `X` in the cylinder `X ⊗ Δ[1]` at the end `c` is given by the
identity of `X` and the constant map to the vertex `c` of `Δ[1]`. -/
lemma ends_eq (X : SSet.{u}) (c : Fin 2) : (![ι₀, ι₁] c : X ⟶ X ⊗ Δ[1]) =
    lift (𝟙 X) (const (stdSimplex.obj₀Equiv.{u}.symm c)) :=
  match c with
  | 0 => rfl
  | 1 => rfl

/-- The inclusions of the ends of the cylinder are natural. -/
lemma comp_ends {X Y : SSet.{u}} (f : X ⟶ Y) (c : Fin 2) :
    f ≫ ![ι₀, ι₁] c = ![ι₀, ι₁] c ≫ f ▷ Δ[1] := by
  rw [ends_eq, ends_eq]; rfl

/-- The inclusions of the ends of the cylinder are sections of its projection. -/
lemma ends_fst (X : SSet.{u}) (c : Fin 2) : ![ι₀, ι₁] c ≫ fst X Δ[1] = 𝟙 X := by
  rw [ends_eq]; rfl

/-- **Homotopy extension and lifting.** Homotopies extend along monomorphisms and lift along
fibrations. -/
private theorem exists_homotopy_lift {A P S T : SSet.{u}} (j : A ⟶ P) [Mono j] (g : S ⟶ T)
    [Fibration g]
    (b : Fin 2) (x : P ⟶ S) (h : A ⊗ Δ[1] ⟶ S) (y : P ⊗ Δ[1] ⟶ T)
    (h₁ : ![ι₀, ι₁] b ≫ h = j ≫ x) (h₂ : ![ι₀, ι₁] b ≫ y = x ≫ g) (h₃ : j ▷ Δ[1] ≫ y = h ≫ g) :
    ∃ L : P ⊗ Δ[1] ⟶ S, ![ι₀, ι₁] b ≫ L = x ∧ j ▷ Δ[1] ≫ L = h ∧ L ≫ g = y := by
  let A' := Subcomplex.range j
  let e : A ≅ A' := asIso (Subcomplex.toRange j)
  have he : e.inv ≫ j = A'.ι := by
    rw [Iso.inv_comp_eq]; exact (Subcomplex.toRange_ι j).symm
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, b]
  have hΛ : Λ.ι = const (stdSimplex.obj₀Equiv.{u}.symm b) := by
    apply hom_ext_deg
    intro k t
    refine stdSimplex.ext _ _ fun l => ?_
    have ht := (mem_horn_iff b t.1).mp t.2
    by_contra h
    refine ht (Set.eq_univ_of_forall fun z => ?_)
    by_cases hz : z = b
    · exact .inr hz
    · refine .inl ⟨l, ?_⟩
      have key : ∀ z b w : Fin 2, z ≠ b → w ≠ b → w = z := by decide
      exact key z b _ hz h
  have hc (Z : SSet.{u}) : Z ◁ Λ.ι = fst _ _ ≫ ![ι₀, ι₁] b := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ends_fst]
    · rw [whiskerLeft_snd, hΛ, Category.assoc, ends_eq, lift_snd]; rfl
  have sq := Subcomplex.unionProd.isPushout A' Λ
  let f₁ : P ⊗ (Λ : SSet.{u}) ⟶ S := fst _ _ ≫ x
  let f₂ : (A' : SSet.{u}) ⊗ Δ[1] ⟶ S := e.inv ▷ Δ[1] ≫ h
  have hf : A'.ι ▷ (Λ : SSet.{u}) ≫ f₁ = (A' : SSet.{u}) ◁ Λ.ι ≫ f₂ := by
    simp only [f₁, f₂, whiskerRight_fst_assoc]
    rw [hc, Category.assoc, ← he, Category.assoc, ← h₁, ← Category.assoc (![ι₀, ι₁] b),
      ← comp_ends, Category.assoc]
  let U := A'.unionProd Λ
  let t : (U : SSet.{u}) ⟶ S := sq.desc f₁ f₂ hf
  have sq₂ : CommSq t U.ι g y := by
    constructor
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, hc]
      simp only [f₁, Category.assoc]
      rw [h₂]
    · rw [sq.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      simp only [f₂, Category.assoc]
      rw [← h₃, ← he, comp_whiskerRight, Category.assoc]
  have := anodyneExtensions_unionProd_ι A' Λ (anodyneExtensions.horn_ι b) g
    ((HomotopicalAlgebra.fibration_iff g).mp inferInstance)
  refine ⟨sq₂.lift, ?_, ?_, sq₂.fac_right⟩
  · have h4 : Subcomplex.unionProd.ι₁ A' Λ ≫ U.ι ≫ sq₂.lift = fst _ _ ≫ x := by
      rw [sq₂.fac_left, sq.inl_desc]
    rw [Subcomplex.unionProd.ι₁_ι_assoc, hc, Category.assoc] at h4
    let z : P ⟶ P ⊗ (Λ : SSet.{u}) := lift (𝟙 P) (const ⟨stdSimplex.obj₀Equiv.{u}.symm b, by
      refine (mem_horn_iff b _).mpr fun h => ?_
      obtain ⟨w, hw⟩ := exists_ne b
      rcases (h ▸ Set.mem_univ w : w ∈ _) with ⟨l, hl⟩ | hl
      · exact hw (hl.symm.trans rfl)
      · exact hw hl⟩)
    have h5 : z ≫ fst _ _ = 𝟙 P := rfl
    have := congrArg (z ≫ ·) h4
    simpa [reassoc_of% h5] using this
  · have h4 : j ▷ Δ[1] = e.hom ▷ Δ[1] ≫ Subcomplex.unionProd.ι₂ A' Λ ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight]
      congr 1
    rw [h4, Category.assoc, Category.assoc, sq₂.fac_left, sq.inr_desc]
    simp only [f₂]
    rw [← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- **Deformation inclusions are anodyne.** Let `j : A ⟶ P` be a map of simplicial sets with a
retraction `r`, and suppose that there is a homotopy which is constant on `A`, whose value at the
end `a` is the identity of `P` and whose value at the end `b` is `r ≫ j`. Then `j` is an anodyne
extension. -/
theorem anodyne_of_deformation {A P : SSet.{u}} (j : A ⟶ P) (r : P ⟶ A) (H : P ⊗ Δ[1] ⟶ P)
    (hr : j ≫ r = 𝟙 A) (hj : j ▷ Δ[1] ≫ H = fst A Δ[1] ≫ j) (a b : Fin 2)
    (ha : ![ι₀, ι₁] a ≫ H = 𝟙 P) (hb : ![ι₀, ι₁] b ≫ H = r ≫ j) : anodyneExtensions j := by
  intro S T g hg
  constructor
  intro x y sq
  have : Mono j := mono_of_mono_fac hr
  have : Fibration g := ⟨hg⟩
  obtain ⟨L, h1, h2, h3⟩ := exists_homotopy_lift j g b (r ≫ x) (fst _ _ ≫ x) (H ≫ y)
    (by rw [← Category.assoc, ends_fst, Category.id_comp, reassoc_of% hr])
    (by rw [← Category.assoc, hb, Category.assoc, Category.assoc, sq.w])
    (by rw [reassoc_of% hj, Category.assoc, sq.w])
  refine ⟨⟨⟨![ι₀, ι₁] a ≫ L, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, comp_ends, Category.assoc, h2, ← Category.assoc, ends_fst,
      Category.id_comp]
  · rw [Category.assoc, h3, ← Category.assoc, ha, Category.id_comp]

/-- **Pulling back a deformation along a fibration.** -/
private theorem anodyne_pullback_of_deformation {A B G : SSet.{u}} (π : G ⟶ B) [Fibration π]
    (i : A ⟶ B)
    (ρ : B ⟶ A) (m : B ⊗ Δ[1] ⟶ B) (hρ : i ≫ ρ = 𝟙 A) (hi : i ▷ Δ[1] ≫ m = fst A Δ[1] ≫ i)
    (a b : Fin 2) (ha : ![ι₀, ι₁] a ≫ m = 𝟙 B) (hb : ![ι₀, ι₁] b ≫ m = ρ ≫ i)
    {G' : SSet.{u}} (j : G' ⟶ G) (π' : G' ⟶ A) (sq : IsPullback j π' π i) :
    anodyneExtensions j := by
  have : Mono i := mono_of_mono_fac hρ
  have : Mono j := of_isPullback (P := monomorphisms _) sq.flip ‹Mono i›
  obtain ⟨H, h1, h2, h3⟩ := exists_homotopy_lift j π a (𝟙 G) (fst _ _ ≫ j) (π ▷ Δ[1] ≫ m)
    (by rw [← Category.assoc, ends_fst, Category.id_comp, Category.comp_id])
    (by rw [← Category.assoc, ← comp_ends, Category.assoc, ha, Category.comp_id, Category.id_comp])
    (by rw [← Category.assoc, ← comp_whiskerRight, sq.w, comp_whiskerRight, Category.assoc, hi,
      whiskerRight_fst_assoc, Category.assoc, sq.w])
  have h4 : (![ι₀, ι₁] b ≫ H) ≫ π = (π ≫ ρ) ≫ i := by
    rw [Category.assoc, h3, ← Category.assoc, ← comp_ends, Category.assoc, hb, Category.assoc]
  refine anodyne_of_deformation j (sq.lift _ _ h4) H ?_ h2 a b h1 (sq.lift_fst _ _ _).symm
  apply sq.hom_ext
  · rw [Category.assoc, sq.lift_fst, Category.id_comp, ← Category.assoc, comp_ends,
      Category.assoc, h2, ← Category.assoc, ends_fst, Category.id_comp]
  · rw [Category.assoc, sq.lift_snd, reassoc_of% sq.w, hρ, Category.comp_id, Category.id_comp]

/-- The map from `Δ[n] ⊗ Δ[k]` to `Δ[N]` given by a monotone map from the product of the vertex
sets. -/
def mapOrder {n k N : ℕ} (φ : Fin (n + 1) × Fin (k + 1) →o Fin (N + 1)) :
    (Δ[n] ⊗ Δ[k] : SSet.{u}) ⟶ Δ[N] where
  app m := ↾fun σ => stdSimplex.objMk (n := ⦋N⦌) (m := m)
    (φ.comp (prodStdSimplex.objEquiv (n := m.unop.len) σ))
  naturality m m' f := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    obtain ⟨⟨m⟩⟩ := m
    obtain ⟨⟨m'⟩⟩ := m'
    rfl

/-- The vertex of `Δ[n]` which is the value of a map from `Δ[0]`. -/
def vtx {n : ℕ} (i : (Δ[0] : SSet.{u}) ⟶ Δ[n]) : Fin (n + 1) :=
  (show (Δ[n] : SSet.{u}) _⦋0⦌ from yonedaEquiv i) 0

/-- All vertices of the image of a simplex of `Δ[0]` under a map `i : Δ[0] ⟶ Δ[n]` are equal to
`vtx i`. -/
lemma app_vtx {n : ℕ} (i : (Δ[0] : SSet.{u}) ⟶ Δ[n]) {k : ℕ} (x : (Δ[0] : SSet.{u}) _⦋k⦌)
    (l : Fin (k + 1)) : (show (Δ[n] : SSet.{u}) _⦋k⦌ from i.app _ x) l = vtx i := by
  let θ : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const ⦋0⦌ ⦋k⦌ l
  have h1 : (Δ[0] : SSet.{u}).map θ.op x = yonedaEquiv (𝟙 _) :=
    stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have h2 : i.app _ ((Δ[0] : SSet.{u}).map θ.op x) = (Δ[n] : SSet.{u}).map θ.op (i.app _ x) :=
    NatTrans.naturality_apply i θ.op x
  have h3 : yonedaEquiv i = i.app _ (yonedaEquiv (𝟙 _)) := by
    rw [← yonedaEquiv_comp, Category.id_comp]
  unfold vtx
  rw [h3, ← h1, h2]
  rfl

private lemma vertex_ext {n : ℕ} {i j : (Δ[0] : SSet.{u}) ⟶ Δ[n]} (h : vtx i = vtx j) : i = j := by
  apply hom_ext_deg
  intro k x
  exact stdSimplex.ext _ _ fun l => (app_vtx i x l).trans (h.trans (app_vtx j x l).symm)

/-- The class of Kan fibrations is stable under base change. -/
instance isStableUnderBaseChange_fibrations :
    (fibrations SSet.{u}).IsStableUnderBaseChange := by
  change (J.{u}.rlp).IsStableUnderBaseChange
  infer_instance

variable {F Y : SSet.{u}} (q : F ⟶ Y) [Fibration q]

/-- The part of a fibration over an end of a simplex. -/
private lemma realizationEquiv_over_end {n : ℕ} (σ : Δ[n] ⟶ Y) (i : Δ[0] ⟶ Δ[n])
    (φ : Fin (n + 1) × Fin 2 →o Fin (n + 1)) (a b : Fin 2)
    (h₁ : ∀ x, φ (x, a) = x) (h₂ : ∀ x, φ (x, b) = vtx i) (h₃ : ∀ t, φ (vtx i, t) = vtx i) :
    RealizationEquiv (over q i σ) := by
  refine .of_llp (llp_of_anodyne (anodyne_pullback_of_deformation (pullback.snd q σ) i
    (stdSimplex.isTerminalObj₀.from _) (mapOrder φ) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    ?_ a b ?_ ?_ _ _ (isPullback_over q i σ)))
  · apply hom_ext_deg
    intro k x
    refine stdSimplex.ext _ _ fun l => ?_
    have h4 := app_vtx i x.1 l
    have h5 : φ ((show (Δ[n] : SSet.{u}) _⦋k⦌ from i.app _ x.1) l, x.2 l) =
        (show (Δ[n] : SSet.{u}) _⦋k⦌ from i.app _ x.1) l := by rw [h4]; exact h₃ _
    exact h5
  · rw [ends_eq]
    apply hom_ext_deg
    intro k x
    exact stdSimplex.ext _ _ fun l => h₁ _
  · rw [ends_eq]
    apply hom_ext_deg
    intro k x
    exact stdSimplex.ext _ _ fun l => (h₂ _).trans (app_vtx i _ l).symm

private lemma realizationEquiv_over_last {n : ℕ} (σ : Δ[n] ⟶ Y) (i : Δ[0] ⟶ Δ[n])
    (hi : vtx i = Fin.last n) : RealizationEquiv (over q i σ) := by
  refine realizationEquiv_over_end q σ i ⟨fun p => if p.2 = 0 then p.1 else Fin.last n, ?_⟩ 0 1
    (fun x => rfl) (fun x => hi.symm) (fun t => ?_)
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    have h1 : x ≤ y := h.1
    have h2 : s ≤ t := h.2
    change (if s = 0 then x else _) ≤ if t = 0 then y else _
    split_ifs with hs ht ht
    · exact h1
    · exact Fin.le_last _
    · exact absurd (Fin.le_zero_iff.mp (ht ▸ h2)) hs
    · exact le_rfl
  · change (if t = 0 then vtx i else Fin.last n) = _
    split_ifs
    exacts [rfl, hi.symm]

private lemma realizationEquiv_over_first {n : ℕ} (σ : Δ[n] ⟶ Y) (i : Δ[0] ⟶ Δ[n])
    (hi : vtx i = 0) : RealizationEquiv (over q i σ) := by
  refine realizationEquiv_over_end q σ i ⟨fun p => if p.2 = 0 then 0 else p.1, ?_⟩ 1 0
    (fun x => rfl) (fun x => hi.symm) (fun t => ?_)
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    have h1 : x ≤ y := h.1
    have h2 : s ≤ t := h.2
    change (if s = 0 then 0 else x) ≤ if t = 0 then 0 else y
    split_ifs with hs ht ht
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (Fin.le_zero_iff.mp (ht ▸ h2)) hs
    · exact h1
  · change (if t = 0 then 0 else vtx i) = _
    split_ifs
    exacts [hi.symm, rfl]

omit [Fibration q] in
/-- Composition of base inclusions. -/
private lemma realizationEquiv_over_comp {A B C : SSet.{u}} (i : A ⟶ B) (e : B ⟶ C) (σ : C ⟶ Y)
    (h : RealizationEquiv (over q i (e ≫ σ))) :
    RealizationEquiv (over q (i ≫ e) σ) ↔ RealizationEquiv (over q e σ) := by
  rw [show over q (i ≫ e) σ = _ from over_comp q i e σ]
  have key : ∀ b (hb : b = i ≫ e ≫ σ), RealizationEquiv
      (pullback.map q b q (e ≫ σ) (𝟙 F) i (𝟙 Y) (by simp) (by simp [hb])) := by
    rintro _ rfl; exact h
  exact ⟨fun h' => (key _ (Category.assoc _ _ _)).of_comp_left h',
    fun h' => (key _ (Category.assoc _ _ _)).comp h'⟩

/-- **Kan fibrations are realization fibrations.** Let `q` be a Kan fibration. For every simplex `σ`
of the base and every vertex of `σ`, the inclusion of the part of the total space over the vertex in
the part over `σ` realizes to a homotopy equivalence. -/
theorem isRealizationFibration_of_fibration : IsRealizationFibration q := by
  intro n σ i
  let v := vtx i
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[n] := yonedaEquiv.symm (stdSimplex.edge n v (Fin.last n)
    (Fin.le_last _))
  let i₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)
  let i₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)
  have h₀ : vtx i₀ = 0 := by simp only [vtx, i₀, Equiv.apply_symm_apply]; rfl
  have h₁ : vtx i₁ = Fin.last 1 := by simp only [vtx, i₁, Equiv.apply_symm_apply]; rfl
  have hv (j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
      vtx (j ≫ e) = (![v, Fin.last n] : Fin 2 → Fin (n + 1)) (vtx j) := by
    unfold vtx
    rw [yonedaEquiv_comp, yonedaEquiv_symm_app]
    rfl
  have hi : i₀ ≫ e = i := vertex_ext ((hv i₀).trans (by rw [h₀]; rfl))
  have h2 : RealizationEquiv (over q e σ) :=
    (realizationEquiv_over_comp q i₁ e σ (realizationEquiv_over_last q _ i₁ h₁)).mp
      (realizationEquiv_over_last q σ _ ((hv i₁).trans (by rw [h₁]; rfl)))
  rw [← hi]
  exact (realizationEquiv_over_comp q i₀ e σ (realizationEquiv_over_first q _ i₀ h₀)).mpr h2

/-- Every map of simplicial sets is the composite of an anodyne extension and a Kan fibration. This
is a corollary of `CategoryTheory.MorphismProperty.factorizationData`. -/
lemma exists_factorization {A Y : SSet.{u}} (f : A ⟶ Y) :
    ∃ (Z : SSet.{u}) (i : A ⟶ Z) (q : Z ⟶ Y), anodyneExtensions i ∧ Fibration q ∧ i ≫ q = f := by
  let h := MorphismProperty.factorizationData (J.{u}.rlp.llp) (J.{u}.rlp) f
  exact ⟨h.Z, h.i, h.p, h.hi, (HomotopicalAlgebra.fibration_iff _).mpr h.hp, h.fac⟩

omit [Fibration q] in
/-- The pullback of an anodyne extension along a realization fibration has the left lifting property
against the singular simplicial map of every Hurewicz fibration. -/
lemma IsRealizationFibration.llp_of_isPullback (hq : IsRealizationFibration q) {A F' : SSet.{u}}
    {i : A ⟶ Y} (hi : anodyneExtensions i) {j : F' ⟶ F} {q' : F' ⟶ A} (sq : IsPullback j q' q i) :
    hurewiczSing.llp j := by
  have h := hq.of_anodyne hi (𝟙 Y)
  have sq₁ := IsPullback.of_hasPullback q (i ≫ 𝟙 Y)
  have sq' : IsPullback j q' q (i ≫ 𝟙 Y) := by rwa [Category.comp_id]
  let e₁ : F' ≅ pullback q (i ≫ 𝟙 Y) := sq'.isoIsPullback F A sq₁
  refine (hurewiczSing.llp.arrow_mk_iso_iff (Arrow.isoMk e₁ (asIso (pullback.fst q (𝟙 Y))).symm
    ?_)).mpr h
  change e₁.hom ≫ over q i (𝟙 Y) = j ≫ (asIso (pullback.fst q (𝟙 Y))).inv
  rw [Iso.eq_comp_inv]
  simp [e₁]

/-- **Fibres of a fibrant replacement.** Let `p` be a realization fibration which is the composite
of an anodyne extension `a` and a Kan fibration `q`. For every vertex of the base, the map from the
fibre of `p` to the fibre of `q` induced by `a` realizes to a homotopy equivalence. -/
theorem IsRealizationFibration.realizationEquiv_fiber {E : SSet.{u}} {p : E ⟶ Y}
    (hp : IsRealizationFibration p) {a : E ⟶ F} (ha : anodyneExtensions a) (h : a ≫ q = p)
    (y : Δ[0] ⟶ Y) :
    RealizationEquiv (pullback.map p y q y a (𝟙 _) (𝟙 _) (by simp [h]) (by simp)) := by
  obtain ⟨D, d, b, hd, hb, rfl⟩ := exists_factorization y
  have h₁ : RealizationEquiv (over p d b) := .of_llp (hp.of_anodyne hd b)
  have h₂ : RealizationEquiv (over q d b) :=
    .of_llp ((isRealizationFibration_of_fibration q).of_anodyne hd b)
  let c : pullback p b ⟶ pullback q b := pullback.map p b q b a (𝟙 _) (𝟙 _) (by simp [h]) (by simp)
  have sq : IsPullback c (pullback.fst p b) (pullback.fst q b) a := by
    refine IsPullback.of_right (h₁₂ := pullback.snd q b) (h₂₂ := q) (v₁₃ := b) ?_ (by simp [c])
      (IsPullback.of_hasPullback q b).flip
    simpa [c, h] using (IsPullback.of_hasPullback p b).flip
  have h₃ : RealizationEquiv c :=
    .of_llp ((isRealizationFibration_of_fibration (pullback.fst q b)).llp_of_isPullback _ ha sq)
  refine h₂.of_comp_right ?_
  have e : pullback.map p (d ≫ b) q (d ≫ b) a (𝟙 _) (𝟙 _) (by simp [h]) (by simp) ≫ over q d b =
      over p d b ≫ c := by
    apply pullback.hom_ext <;> simp [c]
  rw [e]
  exact h₁.comp h₃

end SSet
