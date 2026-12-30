/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.FunctionFieldSub
public import MathlibExt.AlgebraicGeometry.CoherentEuler.TwoChart

/-!
# Descent of finite generation of cohomology along two charts

Let `N₀` and `N₁` be subsheaves of `N₂` in the function field of an integral scheme, `P` a ring of
common multipliers, and `g` a nonzero element of the function field that multiplies `N₀` and `N₂`
into themselves and whose inverse multiplies `N₁` and `N₂` into themselves. `StepData` records this,
quasi-coherence, and that `N₂` is the localization of `N₀` at `g` and of `N₁` at `g⁻¹`.

* `RatSheaf.StepData.fg_inf'`: suppose that the scheme is quasi-compact and that intersections of
  its affine open subsets are affine. If `P` is Noetherian, `N₀` and `N₁` generate `N₂`, and the
  cohomology of `N₀` and of `N₁` is finitely generated over rings contained in `P[g]` and in
  `P[g⁻¹]`, then the cohomology of `N₀ ⊓ N₁` is finitely generated over `P`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open SectionExt

universe u

variable {X : Scheme.{u}} [IsIntegral X]

namespace RatSheaf

variable {N N' : RatSheaf X}

-- The module structure of the cohomology over a ring of multipliers.
@[instance_reducible]
def modOf (P : Subring X.functionField) (h : P ≤ N.stab) (U : X.Opens) (n : ℕ) :
    Module P (HOn U N.sheaf n) := Module.compHom _ (Subring.inclusion h)

-- Finite generation of the cohomology over a ring of multipliers.
def FG (P : Subring X.functionField) (N : RatSheaf X) (h : P ≤ N.stab) (n : ℕ) : Prop :=
  ∃ S : Finset (HOn (⊤ : X.Opens) N.sheaf n), ∀ G : AddSubgroup (HOn (⊤ : X.Opens) N.sheaf n),
    (S : Set (HOn (⊤ : X.Opens) N.sheaf n)) ⊆ G →
    (∀ (c) (hc : c ∈ P), ∀ x ∈ G, (⟨c, h hc⟩ : N.stab) • x ∈ G) → ∀ x, x ∈ G

private theorem fg_iff_finite {P : Subring X.functionField} {h : P ≤ N.stab} {n : ℕ} :
    FG P N h n ↔ @Module.Finite P (HOn (⊤ : X.Opens) N.sheaf n) _ _ (modOf P h ⊤ n) := by
  let _ := modOf P h ⊤ n
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨⟨S, top_le_iff.1 fun x _ ↦ hS (Submodule.span P (S : Set _)).toAddSubgroup
      Submodule.subset_span (fun c hc x hx ↦ Submodule.smul_mem _ (⟨c, hc⟩ : P) hx) x⟩⟩
  · rintro ⟨S, hS⟩
    refine ⟨S, fun G hG hG' x ↦ ?_⟩
    let G' : Submodule P (HOn (⊤ : X.Opens) N.sheaf n) :=
      { G with smul_mem' := fun c x hx ↦ hG' c.1 c.2 x hx }
    have : Submodule.span P (S : Set _) ≤ G' := Submodule.span_le.2 hG
    exact this (hS ▸ Submodule.mem_top)

-- Multiplication by a multiplier as a linear map.
private def mulEnd (P : Subring X.functionField) (h : P ≤ N.stab) (g : N.stab) (U : X.Opens)
    (n : ℕ) :
    letI := modOf P h U n
    Module.End P (HOn U N.sheaf n) :=
  letI := modOf P h U n
  { toFun := fun x ↦ g • x
    map_add' := smul_add g
    map_smul' := fun c x ↦ by
      change g • ((⟨c.1, h c.2⟩ : N.stab) • x) = (⟨c.1, h c.2⟩ : N.stab) • (g • x)
      exact smul_comm _ _ _ }

private theorem mulEnd_pow (P : Subring X.functionField) (h : P ≤ N.stab) (g : N.stab) (U : X.Opens)
    (n k : ℕ) (x : HOn U N.sheaf n) :
    letI := modOf P h U n
    (mulEnd P h g U n ^ k) x = g ^ k • x := by
  let _ := modOf P h U n
  induction k with
  | zero =>
    change x = g ^ 0 • x
    rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]; rfl

-- Finite generation over `P[g]` in terms of iterates of `g`.
private theorem FG.fgBy {P R : Subring X.functionField} (h : P ≤ N.stab) (hR : R ≤ N.stab)
    (g : N.stab) (hRg : R ≤ Subring.closure (P ∪ {g.1})) {n : ℕ} (hfg : FG R N hR n) :
    letI := modOf P h ⊤ n
    TwoChart.FGBy (P := P) (mulEnd P h g ⊤ n) := by
  let _ := modOf P h ⊤ n
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S, fun v ↦ ?_⟩
  set G := Submodule.span P {w | ∃ s ∈ S, ∃ k : ℕ, w = (mulEnd P h g ⊤ n ^ k) s} with hG
  have hg (x) (hx : x ∈ G) : g • x ∈ G := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, k, rfl⟩ := hx
      exact Submodule.subset_span ⟨s, hs, k + 1, by rw [mulEnd_pow, mulEnd_pow, pow_succ',
        mul_smul]⟩
    | zero => rw [smul_zero]; exact G.zero_mem
    | add a b _ _ ha hb => rw [smul_add]; exact G.add_mem ha hb
    | smul c a _ ha =>
      have : g • (c • a) = c • (g • a) := (mulEnd P h g ⊤ n).map_smul c a
      rw [this]
      exact G.smul_mem c ha
  have hc (c) (hc : c ∈ Subring.closure ((P : Set X.functionField) ∪ {g.1})) :
      ∃ hc' : c ∈ N.stab, ∀ x ∈ G, (⟨c, hc'⟩ : N.stab) • x ∈ G := by
    induction hc using Subring.closure_induction with
    | mem c hc =>
      rcases hc with hc | rfl
      · exact ⟨h hc, fun x hx ↦ G.smul_mem (⟨c, hc⟩ : P) hx⟩
      · exact ⟨g.2, hg⟩
    | zero => exact ⟨zero_mem _, fun x _ ↦ by
        rw [show (⟨0, zero_mem _⟩ : N.stab) = 0 from rfl, zero_smul]; exact G.zero_mem⟩
    | one => exact ⟨one_mem _, fun x hx ↦ by
        rwa [show (⟨1, one_mem _⟩ : N.stab) = 1 from rfl, one_smul]⟩
    | add a b _ _ ha hb =>
      obtain ⟨ha, ha'⟩ := ha
      obtain ⟨hb, hb'⟩ := hb
      refine ⟨add_mem ha hb, fun x hx ↦ ?_⟩
      rw [show (⟨a + b, add_mem ha hb⟩ : N.stab) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, add_smul]
      exact G.add_mem (ha' x hx) (hb' x hx)
    | neg a _ ha =>
      obtain ⟨ha, ha'⟩ := ha
      refine ⟨neg_mem ha, fun x hx ↦ ?_⟩
      rw [show (⟨-a, neg_mem ha⟩ : N.stab) = -⟨a, ha⟩ from rfl, neg_smul]
      exact G.neg_mem (ha' x hx)
    | mul a b _ _ ha hb =>
      obtain ⟨ha, ha'⟩ := ha
      obtain ⟨hb, hb'⟩ := hb
      refine ⟨mul_mem ha hb, fun x hx ↦ ?_⟩
      rw [show (⟨a * b, mul_mem ha hb⟩ : N.stab) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, mul_smul]
      exact ha' _ (hb' x hx)
  refine hS G.toAddSubgroup (fun s hs ↦ Submodule.subset_span ⟨s, hs, 0, rfl⟩) ?_ v
  intro c hcR x hx
  exact (hc c (hRg hcR)).2 x hx

/-! ### Linearity of the maps of the two-chart sequence -/

private theorem act_incl (h : N ≤ N') (c : X.functionField) (hc : c ∈ N.stab) (hc' : c ∈ N'.stab) :
    act (⟨c, hc⟩ : N.stab) ≫ incl h = incl h ≫ act (⟨c, hc'⟩ : N'.stab) :=
  hom_ext' fun U hU s ↦ by
    refine (val_incl h hU _).trans ?_
    refine Eq.trans ?_ (val_mulHom c hc' hU ((incl h).app U s)).symm
    rw [val_incl]
    rfl

private theorem post_incl_smul (h : N ≤ N') (c : X.functionField) (hc : c ∈ N.stab)
    (hc' : c ∈ N'.stab) {U : X.Opens} {n : ℕ} (x : HOn U N.sheaf n) :
    post (incl h) U n ((⟨c, hc⟩ : N.stab) • x) = (⟨c, hc'⟩ : N'.stab) • post (incl h) U n x := by
  rw [smul_def, smul_def, ← post_comp, ← post_comp, act_incl]

-- The inclusion on cohomology, as a linear map.
private def inclLin (P : Subring X.functionField) (h : N ≤ N') (hP : P ≤ N.stab) (hP' : P ≤ N'.stab)
    (U : X.Opens) (n : ℕ) :
    letI := modOf P hP U n
    letI := modOf P hP' U n
    HOn U N.sheaf n →ₗ[P] HOn U N'.sheaf n :=
  letI := modOf P hP U n
  letI := modOf P hP' U n
  { toFun := post (incl h) U n
    map_add' := map_add _
    map_smul' := fun c x ↦ post_incl_smul h c.1 (hP c.2) (hP' c.2) x }

-- Localization at `g` on sections gives localization on cohomology.
theorem locAt_incl (hX : AffInf X) [CompactSpace X] (h : N ≤ N') (hN : N.QC) (hN' : N'.QC)
    (g : X.functionField) (hg : g ∈ N.stab) (hg' : g ∈ N'.stab)
    (hloc : ∀ U : X.Opens, IsAffineOpen U → ∀ s ∈ N'.sec U, ∃ k : ℕ, g ^ k * s ∈ N.sec U)
    (n : ℕ) : LocAt (act (⟨g, hg⟩ : N.stab)) (act (⟨g, hg'⟩ : N'.stab)) (incl h) ⊤ n := by
  refine locAt_top (act_incl h g hg hg') hX hN.isQC hN'.isQC (fun U _ s hs ↦ ⟨0, ?_⟩)
    (fun U hU s ↦ ?_) n
  · have : s = 0 := injective_app_of_mono (incl h) U (hs.trans (map_zero _).symm)
    rw [this, map_zero]
  · by_cases hη : genericPoint X ∈ U
    · obtain ⟨k, hk⟩ := hloc U hU (N'.val hη s) fun x hx ↦ N'.val_mem hη s hx
      refine ⟨k, N.mk' _ hk, N'.val_injective hη ?_⟩
      rw [val_incl, val_mk', it_act]
      exact (val_mulHom _ _ hη s).symm
    · have := N'.subsingleton_of_notMem hη
      exact ⟨0, 0, Subsingleton.elim _ _⟩

/-! ### The two-chart step -/

section Step

variable {N₀ N₁ N₂ : RatSheaf X} (h₀ : N₀ ≤ N₂) (h₁ : N₁ ≤ N₂)

theorem stab_inf' {P : Subring X.functionField} (hP₀ : P ≤ N₀.stab) (hP₁ : P ≤ N₁.stab) :
    P ≤ (N₀.inf' N₁).stab := fun _ hc x s hs ↦ ⟨hP₀ hc x s hs.1, hP₁ hc x s hs.2⟩

private theorem post_eq_zero_of_seqF {n : ℕ} (x : HOn (⊤ : X.Opens) (N₀.inf' N₁).sheaf n)
    (h₀ : post (incl inf'_le_left) ⊤ n x = 0) (h₁ : post (incl inf'_le_right) ⊤ n x = 0) :
    post (seqF N₀ N₁) ⊤ n x = 0 := by
  have h : seqF N₀ N₁ = seqF N₀ N₁ ≫ biprod.fst ≫ biprod.inl +
      seqF N₀ N₁ ≫ biprod.snd ≫ biprod.inr := by
    rw [← Preadditive.comp_add, biprod.total, Category.comp_id]
  have e₀ : seqF N₀ N₁ ≫ biprod.fst = incl inf'_le_left := biprod.lift_fst _ _
  have e₁ : seqF N₀ N₁ ≫ biprod.snd = incl inf'_le_right := biprod.lift_snd _ _
  rw [h, post_apply, Ext.mk₀_add, Ext.comp_add, ← post_apply, ← post_apply, ← Category.assoc,
    ← Category.assoc, e₀, e₁, post_comp, post_comp, h₀, h₁, map_zero, map_zero, add_zero]

private theorem post_seqG_inl {n : ℕ} (a : HOn (⊤ : X.Opens) N₀.sheaf n) :
    post (seqG h₀ h₁) ⊤ n (post biprod.inl ⊤ n a) = post (incl h₀) ⊤ n a := by
  rw [← post_comp, seqG, biprod.inl_desc]

private theorem post_seqG_inr {n : ℕ} (a : HOn (⊤ : X.Opens) N₁.sheaf n) :
    post (seqG h₀ h₁) ⊤ n (post biprod.inr ⊤ n a) = -post (incl h₁) ⊤ n a := by
  rw [← post_comp, seqG, biprod.inr_desc, post_apply, Ext.mk₀_neg, Ext.comp_neg]
  rfl

variable (hs : (seq h₀ h₁).ShortExact)

-- The connecting map of the two-chart sequence.
private def conn (n : ℕ) : HOn (⊤ : X.Opens) N₂.sheaf n →+
    HOn (⊤ : X.Opens) (N₀.inf' N₁).sheaf (n + 1) where
  toFun w := w.comp hs.extClass rfl
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Ext.add_comp _ _ _ _

private theorem conn_smul (n : ℕ) (c : X.functionField) (hc₀ : c ∈ N₀.stab) (hc₁ : c ∈ N₁.stab)
    (hc₂ : c ∈ N₂.stab) (hc : c ∈ (N₀.inf' N₁).stab) (w : HOn (⊤ : X.Opens) N₂.sheaf n) :
    conn h₀ h₁ hs n ((⟨c, hc₂⟩ : N₂.stab) • w) =
      (⟨c, hc⟩ : (N₀.inf' N₁).stab) • conn h₀ h₁ hs n w := by
  let φ : seq h₀ h₁ ⟶ seq h₀ h₁ :=
    { τ₁ := act (⟨c, hc⟩ : (N₀.inf' N₁).stab)
      τ₂ := biprod.map (act (⟨c, hc₀⟩ : N₀.stab)) (act (⟨c, hc₁⟩ : N₁.stab))
      τ₃ := act (⟨c, hc₂⟩ : N₂.stab)
      comm₁₂ := by
        change act _ ≫ biprod.lift _ _ = biprod.lift _ _ ≫ biprod.map _ _
        apply biprod.hom_ext
        · rw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst,
            biprod.lift_fst_assoc, act_incl _ c hc hc₀]
        · rw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd,
            biprod.lift_snd_assoc, act_incl _ c hc hc₁]
      comm₂₃ := by
        change biprod.map _ _ ≫ biprod.desc _ _ = biprod.desc _ _ ≫ act _
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
            act_incl _ c hc₀ hc₂]
        · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
            Preadditive.comp_neg, Preadditive.neg_comp, act_incl _ c hc₁ hc₂] }
  have h := ShortComplex.ShortExact.extClass_naturality hs hs φ
  change (w.comp (Ext.mk₀ (act (⟨c, hc₂⟩ : N₂.stab))) (add_zero n)).comp hs.extClass rfl =
    (w.comp hs.extClass rfl).comp (Ext.mk₀ (act (⟨c, hc⟩ : (N₀.inf' N₁).stab))) (add_zero (n + 1))
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun e ↦ w.comp e rfl) h.symm

private theorem conn_incl₀ (n : ℕ) (a : HOn (⊤ : X.Opens) N₀.sheaf n) :
    conn h₀ h₁ hs n (post (incl h₀) ⊤ n a) = 0 := by
  rw [← post_seqG_inl h₀ h₁]
  change (Ext.comp (post biprod.inl ⊤ n a) (Ext.mk₀ (seq h₀ h₁).g) (add_zero n)).comp
    hs.extClass rfl = 0
  rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

private theorem conn_incl₁ (n : ℕ) (a : HOn (⊤ : X.Opens) N₁.sheaf n) :
    conn h₀ h₁ hs n (post (incl h₁) ⊤ n a) = 0 := by
  rw [← neg_eq_zero, ← map_neg, ← post_seqG_inr h₀ h₁]
  change (Ext.comp (post biprod.inr ⊤ n a) (Ext.mk₀ (seq h₀ h₁).g) (add_zero n)).comp
    hs.extClass rfl = 0
  rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

end Step

-- The data of the two-chart step.
structure StepData (P : Subring X.functionField) (g : X.functionField) (N₀ N₁ N₂ : RatSheaf X) :
    Prop where
  h₀ : N₀ ≤ N₂
  h₁ : N₁ ≤ N₂
  hP₀ : P ≤ N₀.stab
  hP₁ : P ≤ N₁.stab
  hP₂ : P ≤ N₂.stab
  hg : g ≠ 0
  hg₀ : g ∈ N₀.stab
  hg₁ : g⁻¹ ∈ N₁.stab
  hg₂ : g ∈ N₂.stab
  hg₂' : g⁻¹ ∈ N₂.stab
  q₀ : N₀.QC
  q₁ : N₁.QC
  q₂ : N₂.QC
  l₀ : ∀ U : X.Opens, IsAffineOpen U → ∀ s ∈ N₂.sec U, ∃ k : ℕ, g ^ k * s ∈ N₀.sec U
  l₁ : ∀ U : X.Opens, IsAffineOpen U → ∀ s ∈ N₂.sec U, ∃ k : ℕ, g⁻¹ ^ k * s ∈ N₁.sec U

namespace StepData

variable {P : Subring X.functionField} {g : X.functionField} {N₀ N₁ N₂ : RatSheaf X}
  (D : StepData P g N₀ N₁ N₂)

-- Multiplication by `g` on the overlap.
private def y (n : ℕ) : letI := modOf P D.hP₂ ⊤ n
    HOn (⊤ : X.Opens) N₂.sheaf n ≃ₗ[P] HOn (⊤ : X.Opens) N₂.sheaf n :=
  letI := modOf P D.hP₂ ⊤ n
  LinearEquiv.ofLinearMap (mulEnd P D.hP₂ ⟨g, D.hg₂⟩ ⊤ n) (mulEnd P D.hP₂ ⟨g⁻¹, D.hg₂'⟩ ⊤ n)
    (LinearMap.ext fun x ↦ by
      change (⟨g, D.hg₂⟩ : N₂.stab) • ((⟨g⁻¹, D.hg₂'⟩ : N₂.stab) • x) = x
      rw [← mul_smul, show (⟨g, D.hg₂⟩ : N₂.stab) * ⟨g⁻¹, D.hg₂'⟩ = 1 from
        Subtype.ext (mul_inv_cancel₀ D.hg), one_smul])
    (LinearMap.ext fun x ↦ by
      change (⟨g⁻¹, D.hg₂'⟩ : N₂.stab) • ((⟨g, D.hg₂⟩ : N₂.stab) • x) = x
      rw [← mul_smul, show (⟨g⁻¹, D.hg₂'⟩ : N₂.stab) * ⟨g, D.hg₂⟩ = 1 from
        Subtype.ext (inv_mul_cancel₀ D.hg), one_smul])

private theorem y_pow (n k : ℕ) (x : HOn (⊤ : X.Opens) N₂.sheaf n) :
    letI := modOf P D.hP₂ ⊤ n
    (D.y n ^ k) x = (⟨g, D.hg₂⟩ : N₂.stab) ^ k • x := by
  let _ := modOf P D.hP₂ ⊤ n
  induction k with
  | zero =>
    change x = (⟨g, D.hg₂⟩ : N₂.stab) ^ 0 • x
    rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]; rfl

private theorem y_inv_pow (n k : ℕ) (x : HOn (⊤ : X.Opens) N₂.sheaf n) :
    letI := modOf P D.hP₂ ⊤ n
    ((D.y n)⁻¹ ^ k) x = (⟨g⁻¹, D.hg₂'⟩ : N₂.stab) ^ k • x := by
  let _ := modOf P D.hP₂ ⊤ n
  induction k with
  | zero =>
    change x = (⟨g⁻¹, D.hg₂'⟩ : N₂.stab) ^ 0 • x
    rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]; rfl

variable (hX : AffInf X) [CompactSpace X]

include hX in
private theorem surj₀ (n : ℕ) (w : HOn (⊤ : X.Opens) N₂.sheaf n) : letI := modOf P D.hP₂ ⊤ n
    ∃ (k : ℕ) (v : HOn (⊤ : X.Opens) N₀.sheaf n), post (incl D.h₀) ⊤ n v = (D.y n ^ k) w := by
  obtain ⟨k, v, hv⟩ := (locAt_incl hX D.h₀ D.q₀ D.q₂ g D.hg₀ D.hg₂ D.l₀ n).2 w
  exact ⟨k, v, by rw [hv, y_pow, it_act]; rfl⟩

include hX in
private theorem surj₁ (n : ℕ) (w : HOn (⊤ : X.Opens) N₂.sheaf n) : letI := modOf P D.hP₂ ⊤ n
    ∃ (k : ℕ) (v : HOn (⊤ : X.Opens) N₁.sheaf n),
      post (incl D.h₁) ⊤ n v = ((D.y n)⁻¹ ^ k) w := by
  obtain ⟨k, v, hv⟩ := (locAt_incl hX D.h₁ D.q₁ D.q₂ g⁻¹ D.hg₁ D.hg₂' D.l₁ n).2 w
  exact ⟨k, v, by rw [hv, y_inv_pow, it_act]; rfl⟩

include hX in
private theorem coker_part {R₀ : Subring X.functionField} (hR₀ : R₀ ≤ N₀.stab)
    (hRg₀ : R₀ ≤ Subring.closure (P ∪ {g})) (n : ℕ) (fg₀ : FG R₀ N₀ hR₀ n) :
    letI := modOf P D.hP₂ ⊤ n
    ∃ T : Finset (HOn (⊤ : X.Opens) N₂.sheaf n), ∀ w, ∃ (a : HOn (⊤ : X.Opens) N₀.sheaf n)
      (b : HOn (⊤ : X.Opens) N₁.sheaf n), ∃ τ ∈ Submodule.span P (T : Set _),
        post (incl D.h₀) ⊤ n a + post (incl D.h₁) ⊤ n b + τ = w := by
  let _ := modOf P D.hP₀ ⊤ n
  let _ := modOf P D.hP₁ ⊤ n
  let _ := modOf P D.hP₂ ⊤ n
  obtain ⟨T, hT⟩ := TwoChart.coker_fg (P := P) (y := D.y n)
    (i₀ := inclLin P D.h₀ D.hP₀ D.hP₂ ⊤ n) (t₀ := mulEnd P D.hP₀ ⟨g, D.hg₀⟩ ⊤ n)
    (fun v ↦ post_incl_smul D.h₀ g D.hg₀ D.hg₂ v)
    (i₁ := inclLin P D.h₁ D.hP₁ D.hP₂ ⊤ n) (t₁ := mulEnd P D.hP₁ ⟨g⁻¹, D.hg₁⟩ ⊤ n)
    (fun v ↦ post_incl_smul D.h₁ g⁻¹ D.hg₁ D.hg₂' v)
    (fg₀.fgBy D.hP₀ hR₀ ⟨g, D.hg₀⟩ hRg₀) (D.surj₀ hX n) (D.surj₁ hX n)
  refine ⟨T, fun w ↦ ?_⟩
  obtain ⟨z, hz, τ, hτ, rfl⟩ := Submodule.mem_sup.1 (hT w)
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
  exact ⟨a, b, τ, hτ, rfl⟩

include hX in
private theorem ker_part [IsNoetherianRing P] {R₀ R₁ : Subring X.functionField} (hR₀ : R₀ ≤ N₀.stab)
    (hR₁ : R₁ ≤ N₁.stab) (hRg₀ : R₀ ≤ Subring.closure (P ∪ {g}))
    (hRg₁ : R₁ ≤ Subring.closure (P ∪ {g⁻¹})) (n : ℕ) (fg₀ : FG R₀ N₀ hR₀ n)
    (fg₁ : FG R₁ N₁ hR₁ n) :
    letI := modOf P D.hP₀ ⊤ n
    letI := modOf P D.hP₁ ⊤ n
    letI := modOf P D.hP₂ ⊤ n
    Module.Finite P (LinearMap.ker ((inclLin P D.h₀ D.hP₀ D.hP₂ ⊤ n).coprod
      (-(inclLin P D.h₁ D.hP₁ D.hP₂ ⊤ n)))) := by
  let _ := modOf P D.hP₀ ⊤ n
  let _ := modOf P D.hP₁ ⊤ n
  let _ := modOf P D.hP₂ ⊤ n
  refine TwoChart.ker_fg (P := P) (y := D.y n)
    (i₀ := inclLin P D.h₀ D.hP₀ D.hP₂ ⊤ n) (t₀ := mulEnd P D.hP₀ ⟨g, D.hg₀⟩ ⊤ n)
    (fun v ↦ post_incl_smul D.h₀ g D.hg₀ D.hg₂ v)
    (i₁ := inclLin P D.h₁ D.hP₁ D.hP₂ ⊤ n) (t₁ := mulEnd P D.hP₁ ⟨g⁻¹, D.hg₁⟩ ⊤ n)
    (fun v ↦ post_incl_smul D.h₁ g⁻¹ D.hg₁ D.hg₂' v)
    (fg₀.fgBy D.hP₀ hR₀ ⟨g, D.hg₀⟩ hRg₀) (fg₁.fgBy D.hP₁ hR₁ ⟨g⁻¹, D.hg₁⟩ hRg₁)
    (D.surj₀ hX n) (D.surj₁ hX n) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨k, hk⟩ := (locAt_incl hX D.h₀ D.q₀ D.q₂ g D.hg₀ D.hg₂ D.l₀ n).1 v hv
    exact ⟨k, by rw [mulEnd_pow, smul_def, ← it_act, hk]⟩
  · obtain ⟨k, hk⟩ := (locAt_incl hX D.h₁ D.q₁ D.q₂ g⁻¹ D.hg₁ D.hg₂' D.l₁ n).1 v hv
    exact ⟨k, by rw [mulEnd_pow, smul_def, ← it_act, hk]⟩

include hX in
-- The two-chart step: finite generation descends from the two charts to the intersection.
theorem fg_inf' [IsNoetherianRing P] (hsurj : ∀ x, N₂.st x ≤ N₀.st x ⊔ N₁.st x)
    {R₀ R₁ : Subring X.functionField} (hR₀ : R₀ ≤ N₀.stab) (hR₁ : R₁ ≤ N₁.stab)
    (hRg₀ : R₀ ≤ Subring.closure (P ∪ {g})) (hRg₁ : R₁ ≤ Subring.closure (P ∪ {g⁻¹}))
    (fg₀ : ∀ n, FG R₀ N₀ hR₀ n) (fg₁ : ∀ n, FG R₁ N₁ hR₁ n) (n : ℕ) :
    FG P (N₀.inf' N₁) (stab_inf' D.hP₀ D.hP₁) n := by
  have hs := seq_shortExact D.h₀ D.h₁ hsurj
  have hP := stab_inf' D.hP₀ D.hP₁
  rw [fg_iff_finite]
  let _ := modOf P D.hP₀ ⊤ n
  let _ := modOf P D.hP₁ ⊤ n
  let _ := modOf P D.hP₂ ⊤ n
  let _ := modOf P hP ⊤ n
  have hK := D.ker_part hX hR₀ hR₁ hRg₀ hRg₁ n (fg₀ n) (fg₁ n)
  have : IsNoetherian P (LinearMap.ker ((inclLin P D.h₀ D.hP₀ D.hP₂ ⊤ n).coprod
      (-(inclLin P D.h₁ D.hP₁ D.hP₂ ⊤ n)))) := isNoetherian_of_isNoetherianRing_of_finite _ _
  let α : HOn (⊤ : X.Opens) (N₀.inf' N₁).sheaf n →ₗ[P]
      LinearMap.ker ((inclLin P D.h₀ D.hP₀ D.hP₂ ⊤ n).coprod
        (-(inclLin P D.h₁ D.hP₁ D.hP₂ ⊤ n))) :=
    LinearMap.codRestrict _ ((inclLin P inf'_le_left hP D.hP₀ ⊤ n).prod
      (inclLin P inf'_le_right hP D.hP₁ ⊤ n)) fun x ↦ by
        rw [LinearMap.mem_ker]
        change post (incl D.h₀) ⊤ n (post (incl inf'_le_left) ⊤ n x) +
          -(post (incl D.h₁) ⊤ n (post (incl inf'_le_right) ⊤ n x)) = 0
        rw [← post_comp, ← post_comp, incl_comp, incl_comp, add_neg_cancel]
  have h₁ : Module.Finite P (LinearMap.range α) := inferInstance
  have h₂ : Module.Finite P (HOn (⊤ : X.Opens) (N₀.inf' N₁).sheaf n ⧸ LinearMap.ker α) :=
    Module.Finite.equiv α.quotKerEquivRange.symm
  have hα (x) (hx : x ∈ LinearMap.ker α) : post (seqF N₀ N₁) ⊤ n x = 0 := by
    have hx' := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    exact post_eq_zero_of_seqF x (congrArg Prod.fst hx') (congrArg Prod.snd hx')
  have h₃ : Module.Finite P (LinearMap.ker α) := by
    obtain _ | m := n
    · have : LinearMap.ker α = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
        have := hs.mono_f
        exact Ext.postcomp_mk₀_injective_of_mono _ (seqF N₀ N₁)
          ((hα x hx).trans (map_zero _).symm)
      rw [this]
      infer_instance
    · let _ := modOf P D.hP₂ ⊤ m
      obtain ⟨T, hT⟩ := D.coker_part hX hR₀ hRg₀ m (fg₀ m)
      let δ : HOn (⊤ : X.Opens) N₂.sheaf m →ₗ[P]
          HOn (⊤ : X.Opens) (N₀.inf' N₁).sheaf (m + 1) :=
        { toFun := conn D.h₀ D.h₁ hs m
          map_add' := map_add _
          map_smul' := fun c x ↦ conn_smul D.h₀ D.h₁ hs m c.1 (D.hP₀ c.2) (D.hP₁ c.2)
            (D.hP₂ c.2) (hP c.2) x }
      let Q := (Submodule.span P (T : Set (HOn (⊤ : X.Opens) N₂.sheaf m))).map δ
      have : Module.Finite P Q := inferInstance
      have : IsNoetherian P Q := isNoetherian_of_isNoetherianRing_of_finite _ _
      have hle : LinearMap.ker α ≤ Q := by
        intro x hx
        obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₁ _ hs x (hα x hx) (n₀ := m) rfl
        obtain ⟨a, b, τ, hτ, rfl⟩ := hT w
        refine ⟨τ, hτ, ?_⟩
        change conn D.h₀ D.h₁ hs m τ = x
        have hw' : conn D.h₀ D.h₁ hs m
          (post (incl D.h₀) ⊤ m a + post (incl D.h₁) ⊤ m b + τ) = x := hw
        rw [map_add, map_add, conn_incl₀, conn_incl₁, zero_add, zero_add] at hw'
        exact hw'
      exact Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
  exact Module.Finite.of_submodule_quotient (LinearMap.ker α)

end StepData

end RatSheaf

end MathlibExt.AlgebraicGeometry.ModulesCohomology
