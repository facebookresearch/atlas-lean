/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexTorusBorelComparison

/-!
# Tests for `MathlibExt.AlgebraicGeometry.ComplexTorusBorelComparison`

For every complex variety `Y` this file constructs the trivial torsor `Gm ⊗ Y ⟶ Y`, on which the
torus translates the first factor, with its continuous action of `ℂˣ` on complex points
(`trivialTorsor`). The comparison is then applied to it, in particular for the base `Y = Gm`, and
to compare the rational cohomology of the Borel model of an arbitrary torsor with that of the
trivial torsor over the same variety.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.BettiFunctoriality
open MathlibExt.AlgebraicGeometry.BettiRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.ComplexTorusTorsors
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open scoped LaurentPolynomial

namespace MathlibExtTest.AlgebraicGeometry.ComplexTorusBorelComparison

/-! ### Continuity into spaces of complex points -/

/-- A complex point lies in a basic open exactly when the function does not vanish there. -/
private theorem mem_basicOpen_iff {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {W : Y.Opens}
    (f : Γ(Y, W)) (p : ComplexPoints y) (hp : p.Mem W) :
    p.Mem (Y.basicOpen f) ↔ ComplexPoints.eval f p hp ≠ 0 := by
  have h := Scheme.basicOpen_appLE p.hom ⊤ W hp.ge f
  rw [top_inf_eq] at h
  unfold ComplexPoints.Mem ComplexPoints.eval
  rw [← h]
  generalize p.hom.appLE W ⊤ hp.ge f = s
  obtain ⟨z, rfl⟩ : ∃ z, s = (Scheme.ΓSpecIso (.of ℂ)).inv z :=
    ⟨(Scheme.ΓSpecIso (.of ℂ)).hom s, by simp⟩
  rw [basicOpen_eq_of_affine]
  simp only [Iso.inv_hom_id_apply]
  constructor
  · rintro h rfl
    have hb : (PrimeSpectrum.basicOpen (0 : ℂ)) = ⊤ := h
    rw [PrimeSpectrum.basicOpen_zero] at hb
    exact bot_ne_top hb
  · intro hz
    refine eq_top_iff.mpr fun x _ ↦ ?_
    exact fun hx ↦ x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.mpr hz))

/-- Evaluation of a regular function on a basic open of an affine open, as a quotient. -/
private theorem exists_eval_eq_div {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {W : Y.Opens}
    (hW : IsAffineOpen W) (f : Γ(Y, W)) (g : Γ(Y, Y.basicOpen f)) :
    ∃ (a : Γ(Y, W)) (n : ℕ), ∀ (p : ComplexPoints y) (hp : p.Mem (Y.basicOpen f))
      (hp' : p.Mem W), ComplexPoints.eval g p hp =
        ComplexPoints.eval a p hp' / ComplexPoints.eval f p hp' ^ n := by
  have := hW.isLocalization_basicOpen f
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f g
  refine ⟨a, n, fun p hp hp' ↦ ?_⟩
  have h' := congrArg (fun s ↦ ComplexPoints.eval s p hp) h
  have hr (b : Γ(Y, W)) : ComplexPoints.eval (algebraMap Γ(Y, W) Γ(Y, Y.basicOpen f) b) p hp =
      ComplexPoints.eval b p hp' :=
    ComplexPoints.eval_map (Y.basicOpen_le f) b p hp
  simp only [ComplexPoints.eval_mul, ComplexPoints.eval_pow, hr] at h'
  rw [eq_div_iff (pow_ne_zero _ ((mem_basicOpen_iff f p hp').mp hp)), h']

/-- A quotient with nonvanishing denominator stays in an open set. -/
private theorem eventually_div_mem {N : Type*} [TopologicalSpace N] {a f : N → ℂ}
    (ha : Continuous a) (hf : Continuous f) (n : ℕ) {t : N} (h0 : f t ≠ 0) {V : Set ℂ}
    (hV : IsOpen V) (h : a t / f t ^ n ∈ V) :
    ∀ᶠ t' in nhds t, f t' ≠ 0 ∧ a t' / f t' ^ n ∈ V :=
  (hf.continuousAt.eventually_ne h0).and
    ((ha.continuousAt.div₀ (hf.pow n).continuousAt (pow_ne_zero n h0)).preimage_mem_nhds
      (hV.mem_nhds h))

/-- Continuity into the complex points may be checked, locally on the source, on generators of
the ring of functions of an affine open. -/
private theorem continuous_of_generators {T : Type*} [TopologicalSpace T] {Y : Scheme.{0}}
    {y : Y ⟶ Spec (.of ℂ)} (φ : T → ComplexPoints y)
    (h : ∀ t, ∃ (W : Y.Opens) (_ : IsAffineOpen W) (s : Set Γ(Y, W)) (N : Set T) (_ : IsOpen N)
      (_ : t ∈ N) (hN : ∀ t' ∈ N, (φ t').Mem W),
      Subring.closure (s ∪ Set.range (ComplexPoints.constHom (y := y) W)) = ⊤ ∧
      ∀ f ∈ s, Continuous fun t' : N ↦ ComplexPoints.eval f (φ t') (hN _ t'.2)) :
    Continuous φ := by
  rw [ComplexPoints.continuous_iff]
  intro U g V hV
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨hU, hgV⟩
  obtain ⟨W, hW, s, N, hNo, ht, hN, hs, hc⟩ := h t
  have hc' (f : Γ(Y, W)) : Continuous fun t' : N ↦ ComplexPoints.eval f (φ t') (hN _ t'.2) := by
    have hf : f ∈ Subring.closure (s ∪ Set.range (ComplexPoints.constHom (y := y) W)) :=
      hs ▸ Subring.mem_top f
    induction hf using Subring.closure_induction with
    | mem f hf =>
      obtain hf | ⟨c, rfl⟩ := hf
      · exact hc f hf
      · simpa using continuous_const
    | zero => simpa using continuous_const
    | one => simpa using continuous_const
    | add f g _ _ hf hg =>
      simp only [ComplexPoints.eval_add]
      exact hf.add hg
    | neg f _ hf =>
      have h' (t' : N) : ComplexPoints.eval (-f) (φ t') (hN _ t'.2) =
          -ComplexPoints.eval f (φ t') (hN _ t'.2) :=
        map_neg (ComplexPoints.evalHom (φ t') (hN _ t'.2)) f
      simp only [h']
      exact hf.neg
    | mul f g _ _ hf hg =>
      simp only [ComplexPoints.eval_mul]
      exact hf.mul hg
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le ⟨(φ t).schemePoint,
    ((φ t).schemePoint_mem_iff U).mpr hU⟩ (((φ t).schemePoint_mem_iff W).mpr (hN t ht))
  obtain ⟨a, n, ha⟩ := exists_eval_eq_div (y := y) hW f (Y.presheaf.map (homOfLE hfU).op g)
  have hfne := (mem_basicOpen_iff f (φ t) (hN t ht)).mp (((φ t).schemePoint_mem_iff _).mp hxf)
  have key : ∀ᶠ t' : N in nhds ⟨t, ht⟩, ComplexPoints.eval f (φ t') (hN _ t'.2) ≠ 0 ∧
      ComplexPoints.eval a (φ t') (hN _ t'.2) /
        ComplexPoints.eval f (φ t') (hN _ t'.2) ^ n ∈ V := by
    have e := ha (φ t) (((φ t).schemePoint_mem_iff _).mp hxf) (hN t ht)
    rw [ComplexPoints.eval_map hfU] at e
    exact eventually_div_mem (t := (⟨t, ht⟩ : N)) (hc' a) (hc' f) n hfne hV
      (Set.mem_of_eq_of_mem e.symm hgV)
  have key' := (hNo.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨t, ht⟩) ▸ Filter.image_mem_map key
  refine Filter.mem_of_superset key' ?_
  rintro _ ⟨t', ⟨h1, h2⟩, rfl⟩
  have hp := (mem_basicOpen_iff f (φ t') (hN _ t'.2)).mpr h1
  refine ⟨hp.mono hfU, ?_⟩
  rw [← ComplexPoints.eval_map hfU g _ hp, ha _ hp (hN _ t'.2)]
  exact h2

/-- Points of a scheme open in terms of the underlying scheme point. -/
private theorem mem_of_schemePoint {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {p : ComplexPoints y}
    {U : Y.Opens} (h : p.schemePoint ∈ U) : p.Mem U :=
  (p.schemePoint_mem_iff U).mp h

/-- Evaluation of a function pulled back to a smaller open. -/
private theorem eval_appLE {Y Y' : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {y' : Y' ⟶ Spec (.of ℂ)}
    (f : Y ⟶ Y') (hf : f ≫ y' = y) {U : Y'.Opens} {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (g : Γ(Y', U)) (p : ComplexPoints y) (hp : p.Mem V) (hp' : (ComplexPoints.map f hf p).Mem U) :
    ComplexPoints.eval (f.appLE U V e g) p hp =
      ComplexPoints.eval g (ComplexPoints.map f hf p) hp' := by
  rw [ComplexPoints.eval_map_point]
  exact ComplexPoints.eval_map e (f.app U g) p hp

/-- The two legs of a pushout of commutative rings generate it as a ring. -/
private theorem closure_range_union_of_isPushout {R A B C : CommRingCat.{0}} {f : R ⟶ A}
    {g : R ⟶ B} {i : A ⟶ C} {j : B ⟶ C} (h : IsPushout f g i j) :
    Subring.closure (Set.range i ∪ Set.range j) = ⊤ := by
  let S := Subring.closure (Set.range i ∪ Set.range j)
  let i' : A ⟶ CommRingCat.of S := CommRingCat.ofHom
    (i.hom.codRestrict S fun a ↦ Subring.subset_closure (Or.inl ⟨a, rfl⟩))
  let j' : B ⟶ CommRingCat.of S := CommRingCat.ofHom
    (j.hom.codRestrict S fun a ↦ Subring.subset_closure (Or.inr ⟨a, rfl⟩))
  let u : CommRingCat.of S ⟶ C := CommRingCat.ofHom S.subtype
  have hw : f ≫ i' = g ≫ j' := by
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
    exact congrArg (fun k ↦ k r) h.w
  have hu : h.desc i' j' hw ≫ u = 𝟙 C := by
    apply h.hom_ext
    · rw [h.inl_desc_assoc, Category.comp_id]
      rfl
    · rw [h.inr_desc_assoc, Category.comp_id]
      rfl
  refine eq_top_iff.mpr fun c _ ↦ ?_
  have hc : u (h.desc i' j' hw c) = c := congrArg (fun k ↦ k c) hu
  rw [← hc]
  exact (h.desc i' j' hw c).2

open Limits in
/-- A map into the complex points of a fibre product is continuous when both projections are. -/
private theorem continuous_pullback_points {T : Type*} [TopologicalSpace T]
    {X₁ X₂ Y : Scheme.{0}} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y) {x₁ : X₁ ⟶ Spec (.of ℂ)}
    {x₂ : X₂ ⟶ Spec (.of ℂ)} {π : pullback f g ⟶ Spec (.of ℂ)} (h₁ : pullback.fst f g ≫ x₁ = π)
    (h₂ : pullback.snd f g ≫ x₂ = π) (φ : T → ComplexPoints π)
    (hφ₁ : Continuous fun t ↦ ComplexPoints.map (pullback.fst f g) h₁ (φ t))
    (hφ₂ : Continuous fun t ↦ ComplexPoints.map (pullback.snd f g) h₂ (φ t)) :
    Continuous φ := by
  refine continuous_of_generators φ fun t ↦ ?_
  let p := (φ t).schemePoint
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (pullback.fst f g p))) isOpen_univ
  have hpW' : g (pullback.snd f g p) ∈ W := by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    exact hpW
  obtain ⟨_, ⟨V₁, hV₁, rfl⟩, hp₁, hVW₁⟩ := X₁.isBasis_affineOpens.exists_subset_of_mem_open
    (show pullback.fst f g p ∈ (f ⁻¹ᵁ W : Set X₁) from hpW) (f ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨V₂, hV₂, rfl⟩, hp₂, hVW₂⟩ := X₂.isBasis_affineOpens.exists_subset_of_mem_open
    (show pullback.snd f g p ∈ (g ⁻¹ᵁ W : Set X₂) from hpW') (g ⁻¹ᵁ W).isOpen
  let O := pullback.fst f g ⁻¹ᵁ V₁ ⊓ pullback.snd f g ⁻¹ᵁ V₂
  have H : IsPullback (pullback.fst f g) (pullback.snd f g) f g := .of_hasPullback f g
  have hO : IsAffineOpen O := by
    have : IsAffine _ := hW
    have : IsAffine _ := hV₁
    have : IsAffine _ := hV₂
    exact .of_isIso (Scheme.Hom.isPullback_resLE H (US := W) (UT := V₂) (UX := V₁) hVW₂ hVW₁
      rfl).isoPullback.hom
  have hP := (isIso_pushoutSection_iff H (US := W) (UT := V₂) (UX := V₁) hVW₂ hVW₁ rfl).mp
    (isIso_pushoutSection_of_isAffineOpen H hVW₂ hVW₁ rfl hW hV₂ hV₁)
  have hmem (t' : T) (h : (ComplexPoints.map (pullback.fst f g) h₁ (φ t')).Mem V₁ ∧
      (ComplexPoints.map (pullback.snd f g) h₂ (φ t')).Mem V₂) : (φ t').Mem O := by
    rw [← ComplexPoints.schemePoint_mem_iff]
    exact ⟨(ComplexPoints.schemePoint_mem_iff _ _).mpr h.1,
      (ComplexPoints.schemePoint_mem_iff _ _).mpr h.2⟩
  refine ⟨O, hO, Set.range (Scheme.Hom.appLE (pullback.fst f g) V₁ O inf_le_left) ∪
      Set.range (Scheme.Hom.appLE (pullback.snd f g) V₂ O inf_le_right),
    {t' | (ComplexPoints.map (pullback.fst f g) h₁ (φ t')).Mem V₁ ∧
      (ComplexPoints.map (pullback.snd f g) h₂ (φ t')).Mem V₂},
    ((ComplexPoints.isOpen_setOf_mem V₁).preimage hφ₁).inter
      ((ComplexPoints.isOpen_setOf_mem V₂).preimage hφ₂), ⟨mem_of_schemePoint (by exact hp₁),
      mem_of_schemePoint (by exact hp₂)⟩, hmem, eq_top_iff.mpr ?_, ?_⟩
  · exact (closure_range_union_of_isPushout hP).ge.trans
      (Subring.closure_mono Set.subset_union_left)
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine ((ComplexPoints.continuous_eval V₁ a).comp
        ((hφ₁.comp continuous_subtype_val).subtype_mk fun t' ↦ t'.2.1)).congr fun t' ↦ ?_
      exact (eval_appLE _ h₁ _ a _ _ t'.2.1).symm
    · refine ((ComplexPoints.continuous_eval V₂ a).comp
        ((hφ₂.comp continuous_subtype_val).subtype_mk fun t' ↦ t'.2.2)).congr fun t' ↦ ?_
      exact (eval_appLE _ h₂ _ a _ _ t'.2.2).symm

/-- A Laurent polynomial as a global function on the multiplicative group. -/
private noncomputable abbrev laurentFn (a : ℂ[T;T⁻¹]) : Γ(Gm.left, ⊤) :=
  (Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).inv a

/-- Evaluation of a global function on an affine scheme at a point given by a ring map. -/
private theorem eval_eq_of_specMap {R : CommRingCat.{0}} {f : Spec (.of ℂ) ⟶ Spec R}
    {k : R ⟶ .of ℂ} (hf : f = Spec.map k) (a : R) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    (Scheme.ΓSpecIso (.of ℂ)).hom (f.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso R).inv a)) = k.hom a := by
  subst hf
  have h : (Spec.map k).appLE ⊤ ⊤ e = (Spec.map k).appTop := (Scheme.Hom.app_eq_appLE _).symm
  rw [h]
  have h' := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (u a))
    (Scheme.ΓSpecIso_inv_naturality k)
  exact h'.symm.trans (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of ℂ)) (k.hom a))

/-! ### The group of points of the torus -/

/-- Two ring maps out of the Laurent polynomials that agree on constants and on the powers of the
coordinate are equal. -/
private theorem laurent_hom_ext {S : Type*} [CommRing S] {f g : ℂ[T;T⁻¹] →+* S}
    (hC : ∀ a, f (.C a) = g (.C a)) (hT : ∀ n, f (.T n) = g (.T n)) : f = g := by
  refine RingHom.ext fun p ↦ ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => rw [map_mul, map_mul, hC, hT]

/-- Every complex point of the torus comes from a unit. -/
private theorem exists_unit_of_point (p : ComplexPoints Gm.hom) :
    ∃ g : ℂˣ, p.hom = (pointOfUnit g).left := by
  obtain ⟨k, hk⟩ := Spec.map_surjective p.hom
  have h : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹]) ≫ k) = Spec.map (𝟙 _) := by
    rw [Spec.map_comp, Spec.map_id, hk]
    exact p.hom_comp
  have hu (m n : ℤ) (hmn : m + n = 0) : (LaurentPolynomial.T m : ℂ[T;T⁻¹]) * .T n = 1 := by
    rw [← LaurentPolynomial.T_add, hmn, LaurentPolynomial.T_zero]
  let u : ℂ[T;T⁻¹]ˣ := ⟨.T 1, .T (-1), hu _ _ (by simp), hu _ _ (by simp)⟩
  have hT (n : ℤ) : (u ^ n).val = .T n := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, LaurentPolynomial.T_zero]
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]
    | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]; rfl
  refine ⟨Units.map k.hom.toMonoidHom u, ?_⟩
  rw [← hk]
  refine congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (laurent_hom_ext (fun a ↦ ?_) fun n ↦ ?_)
  · rw [LaurentPolynomial.eval₂_C]
    exact congrArg (fun f ↦ f.hom a) (Spec.map_injective h)
  · rw [LaurentPolynomial.eval₂_T, ← map_zpow, Units.coe_map, hT]
    rfl

/-- The value of a power of the coordinate at the point of a unit. -/
private theorem eval_T_of_hom_eq {p : ComplexPoints Gm.hom} {g : ℂˣ}
    (h : p.hom = (pointOfUnit g).left) (n : ℤ) :
    ComplexPoints.eval (laurentFn (.T n)) p p.mem_top = (g ^ n : ℂˣ) :=
  (eval_eq_of_specMap h _ _).trans (LaurentPolynomial.eval₂_T _ _ _)

/-- A map into the points of the torus is continuous when all powers of the coordinate are. -/
private theorem continuous_torus_points {S : Type*} [TopologicalSpace S]
    (φ : S → ComplexPoints Gm.hom) (h : ∀ n : ℤ, Continuous fun s ↦
      ComplexPoints.eval (laurentFn (.T n)) (φ s) (φ s).mem_top) : Continuous φ := by
  refine continuous_of_generators φ fun s ↦
    ⟨⊤, isAffineOpen_top (Spec (.of ℂ[T;T⁻¹])),
    Set.range fun n : ℤ ↦ laurentFn (.T n), Set.univ, isOpen_univ, Set.mem_univ s,
    fun s _ ↦ (φ s).mem_top, eq_top_iff.mpr fun f _ ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, f = laurentFn a :=
      ⟨(Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).hom f, (Iso.hom_inv_id_apply _ f).symm⟩
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [show laurentFn (a + b) = laurentFn a + laurentFn b from map_add _ a b]
      exact Subring.add_mem _ (ha trivial) (hb trivial)
    | C_mul_T n a =>
      rw [show laurentFn (.C a * .T n) = laurentFn (.C a) * laurentFn (.T n) from map_mul _ _ _]
      refine Subring.mul_mem _ (Subring.subset_closure (Or.inr ⟨a, ?_⟩))
        (Subring.subset_closure (Or.inl ⟨n, rfl⟩))
      exact (congrArg (fun k ↦ k a) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹])))).symm
  · rintro _ ⟨n, rfl⟩
    exact (h n).comp continuous_subtype_val

/-- The unit `1` gives the unit point of the torus. -/
private theorem pointOfUnit_one : pointOfUnit 1 = (1 : Point ⟶ Gm) := by
  have h : LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 =
      (Bialgebra.counitAlgHom ℂ ℂ[T;T⁻¹]).toRingHom := by
    refine laurent_hom_ext (fun a ↦ ?_) fun n ↦ ?_
    · rw [LaurentPolynomial.eval₂_C]
      exact ((Bialgebra.counitAlgHom ℂ ℂ[T;T⁻¹]).commutes a).symm
    · rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
      exact (LaurentPolynomial.counit_T n).symm
  rw [Hom.one_def, show toUnit Point = 𝟙 _ from toUnit_unique _ _]
  apply Over.OverMorphism.ext
  exact (congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) h).trans (Category.id_comp _).symm

/-- Evaluation at a unit, as an algebra map. -/
private def evalAt (g : ℂˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ :=
  { LaurentPolynomial.eval₂ (RingHom.id ℂ) g with
    commutes' := fun a ↦ LaurentPolynomial.eval₂_C (RingHom.id ℂ) g a }

/-- Units multiply as points of the torus. -/
private theorem pointOfUnit_mul (g h : ℂˣ) :
    pointOfUnit (g * h) = pointOfUnit g * pointOfUnit h := by
  have hgh (x y : ℂ[T;T⁻¹]) : Commute (evalAt g x) (evalAt h y) := .all _ _
  let c := Algebra.TensorProduct.lift (evalAt g) (evalAt h) hgh
  have hc : (lift (pointOfUnit g) (pointOfUnit h)).left =
      Spec.map (CommRingCat.ofHom c.toRingHom) ≫
        (pullbackSpecIso ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹]).inv := by
    have hw := (Over.w (pointOfUnit g)).trans (Over.w (pointOfUnit h)).symm
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ hw).trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullbackSpecIso_inv_fst ℂ _ _))).trans (Spec.map_comp _ _).symm).symm)
      refine congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) (RingHom.ext fun p ↦ ?_)
      exact ((Algebra.TensorProduct.lift_tmul _ _ hgh p 1).trans
        (by rw [map_one, _root_.mul_one]; rfl)).symm
    · refine (pullback.lift_snd _ _ hw).trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullbackSpecIso_inv_snd ℂ _ _))).trans (Spec.map_comp _ _).symm).symm)
      refine congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) (RingHom.ext fun p ↦ ?_)
      exact ((Algebra.TensorProduct.lift_tmul _ _ hgh 1 p).trans
        (by rw [map_one, _root_.one_mul]; rfl)).symm
  have hm : LaurentPolynomial.eval₂ (RingHom.id ℂ) (g * h) =
      c.toRingHom.comp (Bialgebra.comulAlgHom ℂ ℂ[T;T⁻¹]).toRingHom := by
    refine laurent_hom_ext (fun a ↦ ?_) fun n ↦ ?_
    · rw [LaurentPolynomial.eval₂_C]
      exact ((c.comp (Bialgebra.comulAlgHom ℂ ℂ[T;T⁻¹])).commutes a).symm
    · rw [LaurentPolynomial.eval₂_T, mul_zpow, Units.val_mul]
      refine Eq.symm ((congrArg c (LaurentPolynomial.comul_T n)).trans ?_)
      rw [Algebra.TensorProduct.lift_tmul]
      exact congrArg₂ (· * ·) (LaurentPolynomial.eval₂_T _ _ _) (LaurentPolynomial.eval₂_T _ _ _)
  rw [Hom.mul_def]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, hc]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (Spec.map (CommRingCat.ofHom c.toRingHom) ≫ ·) (Iso.inv_hom_id_assoc _ _))).symm
  exact (congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) hm).trans
    (Spec.map_comp (CommRingCat.ofHom (Bialgebra.comulAlgHom ℂ ℂ[T;T⁻¹]).toRingHom)
      (CommRingCat.ofHom c.toRingHom))

/-! ### Translation on a product with a group object -/

section Translation

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (G Y : C) [GrpObj G]

/-- Translation on the first factor of `G ⊗ Y`. -/
private abbrev translate : G ⊗ (G ⊗ Y) ⟶ G ⊗ Y :=
  lift (fst _ _ * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)

/-- Translation of a generalized point. -/
private theorem lift_translate {Z : C} (a : Z ⟶ G) (x : Z ⟶ G ⊗ Y) :
    lift a x ≫ translate G Y = lift (a * (x ≫ fst _ _)) (x ≫ snd _ _) := by
  simp [comp_lift, MonObj.comp_mul]

/-- A group object acts on `G ⊗ Y` by translation on the first factor. -/
@[instance_reducible]
private def translation : ModObj G (G ⊗ Y) where
  smul := translate G Y
  one_smul := by
    change η ▷ (G ⊗ Y) ≫ translate G Y = (λ_ (G ⊗ Y)).hom
    have h : η[G] ▷ (G ⊗ Y) = lift 1 (snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, lift_fst, Hom.one_def]
        congr 1
        exact toUnit_unique _ _
      · rw [whiskerRight_snd, lift_snd]
    rw [h, lift_translate, _root_.one_mul, ← comp_lift, lift_fst_snd, Category.comp_id]
    exact (leftUnitor_hom _).symm
  mul_smul := by
    change μ ▷ (G ⊗ Y) ≫ translate G Y =
      (α_ G G (G ⊗ Y)).hom ≫ G ◁ translate G Y ≫ translate G Y
    have h : μ[G] ▷ (G ⊗ Y) = lift (fst _ _ ≫ fst _ _ * (fst _ _ ≫ snd _ _)) (snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, lift_fst, Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
      · rw [whiskerRight_snd, lift_snd]
    have h' : (α_ G G (G ⊗ Y)).hom ≫ G ◁ translate G Y =
        lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ translate G Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h, ← Category.assoc, h', lift_translate, lift_translate, lift_translate, lift_fst,
      lift_snd, _root_.mul_assoc]

/-- Division recovers the group element from a translated pair. -/
private theorem lift_div_translate {Z : C} (x y : Z ⟶ G ⊗ Y) (h : x ≫ snd _ _ = y ≫ snd _ _) :
    lift ((y ≫ fst _ _) / (x ≫ fst _ _)) x ≫ translate G Y = y := by
  rw [lift_translate, div_mul_cancel, h, ← comp_lift, lift_fst_snd, Category.comp_id]

/-- Division of the translated point by the point is the first projection. -/
private theorem lift_translate_div :
    lift ((translate G Y ≫ fst _ _) / (snd _ _ ≫ fst _ _)) (snd _ _) = 𝟙 (G ⊗ (G ⊗ Y)) := by
  rw [lift_fst, mul_div_cancel_right, lift_fst_snd]

end Translation

/-! ### The trivial torsor over a variety -/

variable (Y : ComplexScheme)

/-- The projection of the trivial torsor is invariant. -/
private theorem translation_invariant :
    (translation Gm Y).smul ≫ snd Gm Y = snd Gm (Gm ⊗ Y) ≫ snd Gm Y :=
  lift_snd _ _

/-- The torus acts simply transitively on the fibres of the trivial torsor. -/
private theorem isIso_relation :
    IsIso (relation (translation Gm Y) (snd Gm Y) (translation_invariant Y)) := by
  let P : ComplexScheme :=
    Over.mk (pullback.fst (snd Gm Y).left (snd Gm Y).left ≫ (Gm ⊗ Y).hom)
  let p₁ : P ⟶ Gm ⊗ Y := Over.homMk (pullback.fst _ _) rfl
  let p₂ : P ⟶ Gm ⊗ Y := Over.homMk (pullback.snd _ _) (by
    change pullback.snd _ _ ≫ (Gm ⊗ Y).hom = pullback.fst _ _ ≫ (Gm ⊗ Y).hom
    rw [← Over.w (snd Gm Y), pullback.condition_assoc])
  have hp : p₁ ≫ snd Gm Y = p₂ ≫ snd Gm Y := Over.OverMorphism.ext pullback.condition
  let r : Gm ⊗ (Gm ⊗ Y) ⟶ P := Over.homMk
    (relation (translation Gm Y) (snd Gm Y) (translation_invariant Y))
    ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w (snd Gm (Gm ⊗ Y))))
  have hr₁ : r ≫ p₁ = snd _ _ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hr₂ : r ≫ p₂ = translate Gm Y := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  let j : P ⟶ Gm ⊗ (Gm ⊗ Y) := lift ((p₂ ≫ fst _ _) / (p₁ ≫ fst _ _)) p₁
  have h₁ : r ≫ j = 𝟙 _ := by
    rw [comp_lift, GrpObj.comp_div, ← Category.assoc, ← Category.assoc, hr₁, hr₂]
    exact lift_translate_div Gm Y
  have h₂ : j ≫ r = 𝟙 _ := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · refine (congrArg (fun k : P ⟶ Gm ⊗ Y ↦ k.left) (show (j ≫ r) ≫ p₁ = 𝟙 _ ≫ p₁ from ?_))
      rw [Category.assoc, hr₁, lift_snd, Category.id_comp]
    · refine (congrArg (fun k : P ⟶ Gm ⊗ Y ↦ k.left) (show (j ≫ r) ≫ p₂ = 𝟙 _ ≫ p₂ from ?_))
      rw [Category.assoc, hr₂, lift_div_translate _ _ _ _ hp, Category.id_comp]
  exact ⟨j.left, congrArg (fun k ↦ k.left) h₁, congrArg (fun k ↦ k.left) h₂⟩

/-- The multiplicative group is smooth over `ℂ`. -/
private instance smooth_Gm : Smooth Gm.hom := by
  have : Algebra.Smooth ℂ (Polynomial ℂ) :=
    .of_equiv (MvPolynomial.uniqueAlgEquiv ℂ PUnit.{1})
  have : Algebra.Smooth (Polynomial ℂ) ℂ[T;T⁻¹] := .of_isLocalization_Away Polynomial.X
  have : IsScalarTower ℂ (Polynomial ℂ) ℂ[T;T⁻¹] := .of_algebraMap_eq fun a ↦
    (Polynomial.toLaurent_C a).symm
  have h : Algebra.Smooth ℂ ℂ[T;T⁻¹] := .comp ℂ (Polynomial ℂ) ℂ[T;T⁻¹]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr h)

/-- The multiplicative group is surjective over `ℂ`. -/
private instance surjective_Gm : Surjective Gm.hom :=
  ⟨fun s ↦ ⟨(pointOfUnit 1).left s, by
    rw [← Scheme.Hom.comp_apply, Over.w]
    rfl⟩⟩

/-- The multiplicative group is a complex variety. -/
private instance isComplexVariety_Gm : IsComplexVariety Gm := by
  have : IsReduced Gm.left := inferInstanceAs (IsReduced (Spec (.of ℂ[T;T⁻¹])))
  have : IsSeparated Gm.hom := inferInstanceAs (IsSeparated (Spec.map _))
  have : QuasiCompact Gm.hom := inferInstanceAs (QuasiCompact (Spec.map _))
  exact .of_isReduced Gm

/-- The total space of the trivial torsor over a variety is a variety. -/
private instance isComplexVariety_total [IsComplexVariety Y] : IsComplexVariety (Gm ⊗ Y) := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsReduced (Gm ⊗ Y).left := inferInstanceAs (IsReduced (pullback Gm.hom Y.hom))
  have : IsSeparated (Gm ⊗ Y).hom := inferInstanceAs (IsSeparated (pullback.fst _ _ ≫ Gm.hom))
  have : QuasiCompact (Gm ⊗ Y).hom := inferInstanceAs (QuasiCompact (pullback.fst _ _ ≫ Gm.hom))
  have : LocallyOfFiniteType (Gm ⊗ Y).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst _ _ ≫ Gm.hom))
  exact .of_isReduced (Gm ⊗ Y)

/-- The translate of a complex point of `Gm ⊗ Y` by a unit. -/
private def translatePoint (p : ℂˣ × space (Gm ⊗ Y)) : ComplexPoints (Gm ⊗ Y).hom :=
  ⟨(lift (pointOfUnit p.1) (pointOf p.2) ≫ translate Gm Y).left,
    Over.w (lift (pointOfUnit p.1) (pointOf p.2) ≫ translate Gm Y)⟩

/-- Translation multiplies the torus coordinate. -/
private theorem eval_T_translatePoint (p : ℂˣ × space (Gm ⊗ Y)) (n : ℤ) :
    ComplexPoints.eval (laurentFn (.T n)) (ComplexPoints.map (fst Gm Y).left (Over.w (fst Gm Y))
      (translatePoint Y p)) (ComplexPoints.mem_top _) = ((p.1 ^ n : ℂˣ) : ℂ) *
        ComplexPoints.eval (laurentFn (.T n))
          (ComplexPoints.map (fst Gm Y).left (Over.w (fst Gm Y)) p.2)
          (ComplexPoints.mem_top _) := by
  obtain ⟨h, hh⟩ := exists_unit_of_point
    (ComplexPoints.map (fst Gm Y).left (Over.w (fst Gm Y)) p.2)
  have hx : pointOf p.2 ≫ fst Gm Y = pointOfUnit h := Over.OverMorphism.ext hh
  have hg : (lift (pointOfUnit p.1) (pointOf p.2) ≫ translate Gm Y) ≫ fst Gm Y =
      pointOfUnit (p.1 * h) := by
    rw [lift_translate, lift_fst, hx, pointOfUnit_mul]
  have hg' : (ComplexPoints.map (fst Gm Y).left (Over.w (fst Gm Y)) (translatePoint Y p)).hom =
      (pointOfUnit (p.1 * h)).left := congrArg (fun k ↦ k.left) hg
  rw [eval_T_of_hom_eq hh, eval_T_of_hom_eq hg', mul_zpow, Units.val_mul]

/-- The torus component of a translated point depends continuously on the unit and the point. -/
private theorem continuous_fst_translatePoint : Continuous fun p ↦
    ComplexPoints.map (fst Gm Y).left (Over.w (fst Gm Y)) (translatePoint Y p) := by
  refine continuous_torus_points _ fun n ↦ ?_
  have h : Continuous fun p : ℂˣ × space (Gm ⊗ Y) ↦
      ComplexPoints.map (fst Gm Y).left (Over.w (fst Gm Y)) p.2 :=
    (ComplexPoints.continuous_map _ (Over.w (fst Gm Y))).comp continuous_snd
  have hc := (ComplexPoints.continuous_eval ⊤ (laurentFn (.T n))).comp
    (h.subtype_mk fun p ↦ ComplexPoints.mem_top _)
  have hc' : Continuous fun p : ℂˣ × space (Gm ⊗ Y) ↦ ((p.1 ^ n : ℂˣ) : ℂ) :=
    Units.continuous_val.comp ((continuous_zpow n).comp continuous_fst)
  exact (hc'.mul hc).congr fun p ↦ (eval_T_translatePoint Y p n).symm

/-- The base component of a translated point. -/
private theorem continuous_snd_translatePoint : Continuous fun p ↦
    ComplexPoints.map (snd Gm Y).left (Over.w (snd Gm Y)) (translatePoint Y p) := by
  refine ((spaceMap (snd Gm Y)).hom.continuous.comp continuous_snd).congr fun p ↦ ?_
  have hg : (lift (pointOfUnit p.1) (pointOf p.2) ≫ translate Gm Y) ≫ snd Gm Y =
      pointOf p.2 ≫ snd Gm Y := by
    rw [lift_translate, lift_snd]
  exact ComplexPoints.ext (congrArg (fun k ↦ k.left) hg).symm

/-- Translation of complex points is jointly continuous. -/
private theorem continuous_translatePoint : Continuous (translatePoint Y) :=
  continuous_pullback_points Gm.hom Y.hom (Over.w (fst Gm Y)) (Over.w (snd Gm Y))
    (translatePoint Y) (continuous_fst_translatePoint Y) (continuous_snd_translatePoint Y)

/-- The action of units on the complex points of the trivial torsor. -/
@[instance_reducible]
private def pointAction : MulAction ℂˣ (space (Gm ⊗ Y)) where
  smul g x := translatePoint Y (g, x)
  one_smul x := by
    apply ComplexPoints.ext
    change (lift (pointOfUnit 1) (pointOf x) ≫ translate Gm Y).left = (pointOf x).left
    rw [lift_translate, pointOfUnit_one, _root_.one_mul, ← comp_lift, lift_fst_snd,
      Category.comp_id]
  mul_smul g h x := by
    apply ComplexPoints.ext
    change (lift (pointOfUnit (g * h)) (pointOf x) ≫ translate Gm Y).left =
      (lift (pointOfUnit g) (lift (pointOfUnit h) (pointOf x) ≫ translate Gm Y) ≫
        translate Gm Y).left
    rw [lift_translate, lift_translate, lift_translate, lift_fst, lift_snd, pointOfUnit_mul,
      _root_.mul_assoc]

/-- The trivial torsor `Gm ⊗ Y ⟶ Y`. -/
private instance trivialTorsor : TorusTorsor (translation Gm Y) (snd Gm Y) :=
  letI := pointAction Y
  haveI : ContinuousSMul ℂˣ (space (Gm ⊗ Y)) := ⟨continuous_translatePoint Y⟩
  { compatibility := fun _ _ ↦ rfl
    invariant := translation_invariant Y
    relationIso := isIso_relation Y
    smooth := inferInstanceAs (Smooth (pullback.snd Gm.hom Y.hom))
    surjective := inferInstanceAs (Surjective (pullback.snd Gm.hom Y.hom)) }

/-! ### The comparison -/

open WantedExt.AlgebraicGeometry.ComplexTorusBorelComparisonWanted

/-- The comparison for the trivial torsor over any variety. -/
example [IsComplexVariety Y] (n : ℤ) :
    Function.Bijective (cohomologyPullback (borelQuotientMap (translation Gm Y) (snd Gm Y)) n) :=
  free_torus_quotient_comparison (Gm ⊗ Y) Y (translation Gm Y) (snd Gm Y) n

/-- The comparison for the projection `Gm ⊗ Gm ⟶ Gm`, whose base has the complex points `ℂˣ`. -/
example (n : ℤ) :
    Function.Bijective (cohomologyPullback (borelQuotientMap (translation Gm Gm) (snd Gm Gm)) n) :=
  free_torus_quotient_comparison (Gm ⊗ Gm) Gm (translation Gm Gm) (snd Gm Gm) n

variable {Y}

/-- The cohomology of the base of a torsor is that of the Borel model. -/
private def borelEquiv {X : ComplexScheme} [IsComplexVariety X] [IsComplexVariety Y]
    (A : ModObj Gm X) (q : X ⟶ Y) [TorusTorsor A q] (n : ℤ) :
    Cohomology (space Y) n ≃ₗ[ℚ] Cohomology (torsorBorel A q) n :=
  .ofBijective _ (free_torus_quotient_comparison X Y A q n)

/-- The Borel model of any torsor over `Y` has the rational cohomology of the Borel model of the
trivial torsor over `Y`. -/
example {X : ComplexScheme} [IsComplexVariety X] [IsComplexVariety Y] (A : ModObj Gm X)
    (q : X ⟶ Y) [TorusTorsor A q] (n : ℤ) :
    Nonempty (Cohomology (torsorBorel A q) n ≃ₗ[ℚ]
      Cohomology (torsorBorel (translation Gm Y) (snd Gm Y)) n) :=
  ⟨(borelEquiv A q n).symm.trans (borelEquiv (translation Gm Y) (snd Gm Y) n)⟩

/-- A degree-zero class on the base is the unit class exactly when its pullback to the Borel model
of the trivial torsor is. -/
example [IsComplexVariety Y] (a : Cohomology (space Y) 0) :
    cohomologyPullback (borelQuotientMap (translation Gm Y) (snd Gm Y)) 0 a =
        ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (rationalUnit _)) ↔
      a = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (rationalUnit _)) := by
  rw [← cohomologyPullback_mk₀_id (borelQuotientMap (translation Gm Y) (snd Gm Y))]
  exact (free_torus_quotient_comparison _ Y (translation Gm Y) (snd Gm Y) 0).injective.eq_iff

end MathlibExtTest.AlgebraicGeometry.ComplexTorusBorelComparison
