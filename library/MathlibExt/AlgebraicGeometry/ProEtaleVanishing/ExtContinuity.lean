/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Homology.Refinements

/-!
# Continuity of `Ext` along cofiltered systems

For a cone `c` over a cofiltered system `G` in an abelian category, `InjAt F n c` and
`SurjAt F n c` say that `colim Ext^n(G i, F) → Ext^n(c.pt, F)` is injective, respectively
surjective. Both pass through short exact sequences and through exact complexes.
-/

@[expose] public section

universe w v u v' u'

open CategoryTheory Limits

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

open Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

-- Restriction of an `Ext` class along a morphism of the source.
noncomputable def pull {A B : C} (f : A ⟶ B) {F : C} {n : ℕ} : Ext B F n →+ Ext A F n :=
  (Ext.mk₀ f).precomp F (zero_add n)

theorem pull_apply {A B : C} (f : A ⟶ B) {F : C} {n : ℕ} (y : Ext B F n) :
    pull f y = (Ext.mk₀ f).comp y (zero_add n) := rfl

theorem mk₀_comp_assoc {A B D : C} (f : A ⟶ B) {F : C} {a b m : ℕ} (y : Ext B D a) (z : Ext D F b)
    (h : a + b = m) : ((Ext.mk₀ f).comp y (zero_add a)).comp z h =
      (Ext.mk₀ f).comp (y.comp z h) (zero_add m) :=
  Ext.comp_assoc _ _ _ (zero_add a) h (by lia)

theorem pull_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) {F : C} {n : ℕ} (y : Ext D F n) :
    pull (f ≫ g) y = pull f (pull g y) := by
  simp only [pull_apply]
  rw [← Ext.mk₀_comp_mk₀]
  exact mk₀_comp_assoc f (Ext.mk₀ g) y (zero_add n)

theorem pull_id {A : C} {F : C} {n : ℕ} (y : Ext A F n) : pull (𝟙 A) y = y := by
  simp [pull_apply]

theorem pull_zero_map {A B : C} {F : C} {n : ℕ} (y : Ext B F n) :
    pull (0 : A ⟶ B) y = 0 := by
  simp [pull_apply]

-- The connecting map of a short exact sequence, contravariant in the source.
noncomputable def connect {S : ShortComplex C} (hS : S.ShortExact) {F : C} {n : ℕ}
    (x : Ext S.X₁ F n) : Ext S.X₃ F (n + 1) :=
  hS.extClass.comp x (add_comm 1 n)

theorem connect_sub {S : ShortComplex C} (hS : S.ShortExact) {F : C} {n : ℕ}
    (x y : Ext S.X₁ F n) : connect hS (x - y) = connect hS x - connect hS y :=
  (hS.extClass.precomp F (add_comm 1 n)).map_sub x y

theorem connect_zero {S : ShortComplex C} (hS : S.ShortExact) {F : C} {n : ℕ} :
    connect hS (0 : Ext S.X₁ F n) = 0 :=
  (hS.extClass.precomp F (add_comm 1 n)).map_zero

theorem connect_pull {S : ShortComplex C} (hS : S.ShortExact) {F : C} {n : ℕ}
    (x : Ext S.X₂ F n) : connect hS (pull S.f x) = 0 := by
  rw [connect, pull_apply]
  exact ShortComplex.ShortExact.extClass_comp_assoc hS x

theorem pull_connect {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T)
    {F : C} {n : ℕ} (x : Ext T.X₁ F n) :
    pull φ.τ₃ (connect hT x) = connect hS (pull φ.τ₁ x) := by
  rw [connect, connect, pull_apply, pull_apply, ← mk₀_comp_assoc,
    ← ShortComplex.ShortExact.extClass_naturality hS hT φ]
  exact Ext.comp_assoc_of_second_deg_zero _ _ _ _

theorem exists_connect {S : ShortComplex C} (hS : S.ShortExact) {F : C} {n : ℕ}
    (y : Ext S.X₃ F (n + 1)) (hy : pull S.g y = 0) : ∃ x, connect hS x = y :=
  Ext.contravariant_sequence_exact₃ hS F y hy (add_comm 1 n)

theorem exists_pull_f {S : ShortComplex C} (hS : S.ShortExact) {F : C} {n : ℕ}
    (x : Ext S.X₁ F n) (hx : connect hS x = 0) : ∃ p, pull S.f p = x :=
  Ext.contravariant_sequence_exact₁ hS F x (add_comm 1 n) hx

theorem exists_pull_g {S : ShortComplex C} (hS : S.ShortExact) {F : C} {n : ℕ}
    (x : Ext S.X₂ F n) (hx : pull S.f x = 0) : ∃ p, pull S.g p = x :=
  Ext.contravariant_sequence_exact₂ hS F x hx

theorem pull_injective_of_epi {A B : C} (f : A ⟶ B) [Epi f] {F : C} (y : Ext B F 0)
    (hy : pull f y = 0) : y = 0 :=
  Ext.precomp_mk₀_injective_of_epi F f (hy.trans (map_zero _).symm)

section Systems

variable {I : Type u'} [Category.{v'} I] (F : C) (n : ℕ)

-- The leg of a cone, with its source written as the cone point.
abbrev leg {D : Type*} [Category* D] {G : I ⥤ D} (c : Cone G) (i : I) : c.pt ⟶ G.obj i :=
  c.π.app i

theorem leg_w {D : Type*} [Category* D] {G : I ⥤ D} (c : Cone G) {i j : I} (f : j ⟶ i) :
    leg c j ≫ G.map f = leg c i := c.w f

-- `colim Ext^n(G i, F) → Ext^n(c.pt, F)` is injective.
def InjAt {G : I ⥤ C} (c : Cone G) : Prop :=
  ∀ (i : I) (y : Ext (G.obj i) F n), pull (leg c i) y = 0 →
    ∃ (j : I) (f : j ⟶ i), pull (G.map f) y = 0

-- `colim Ext^n(G i, F) → Ext^n(c.pt, F)` is surjective.
def SurjAt {G : I ⥤ C} (c : Cone G) : Prop :=
  ∀ y : Ext c.pt F n, ∃ (i : I) (y' : Ext (G.obj i) F n), pull (leg c i) y' = y

variable [IsCofiltered I] {F n}

section ShortExact

variable {G : I ⥤ ShortComplex C} {c : Cone G}
  (hG : ∀ i, (G.obj i).ShortExact) (hc : c.pt.ShortExact)

-- The first terms of a cone of short complexes.
abbrev cone₁ (c : Cone G) : Cone (G ⋙ ShortComplex.π₁) := ShortComplex.π₁.mapCone c

-- The middle terms of a cone of short complexes.
abbrev cone₂ (c : Cone G) : Cone (G ⋙ ShortComplex.π₂) := ShortComplex.π₂.mapCone c

-- The last terms of a cone of short complexes.
abbrev cone₃ (c : Cone G) : Cone (G ⋙ ShortComplex.π₃) := ShortComplex.π₃.mapCone c

include hG hc in
-- Injectivity for the quotient, on classes killed by the middle term.
theorem injAt_step' (h₂ : SurjAt F n (cone₂ c)) (h₁ : InjAt F n (cone₁ c)) (i : I)
    (y : Ext (G.obj i).X₃ F (n + 1)) (hy : pull (G.obj i).g y = 0)
    (hy' : pull (leg c i).τ₃ y = 0) :
    ∃ (j : I) (f : j ⟶ i), pull (G.map f).τ₃ y = 0 := by
  obtain ⟨z, rfl⟩ := exists_connect (hG i) y hy
  rw [pull_connect hc (hG i)] at hy'
  obtain ⟨p, hp⟩ := exists_pull_f hc _ hy'
  obtain ⟨k, p', rfl⟩ := h₂ p
  let l := IsCofiltered.min i k
  let a : l ⟶ i := IsCofiltered.minToLeft i k
  let b : l ⟶ k := IsCofiltered.minToRight i k
  let z' : Ext (G.obj l).X₁ F n := pull (G.map a).τ₁ z - pull (G.obj l).f (pull (G.map b).τ₂ p')
  have hz' : pull (leg c l).τ₁ z' = 0 := by
    change pull (leg c l).τ₁ (pull (G.map a).τ₁ z -
      pull (G.obj l).f (pull (G.map b).τ₂ p')) = 0
    rw [map_sub, sub_eq_zero, ← pull_comp, ← pull_comp, ← pull_comp]
    have e1 : (leg c l).τ₁ ≫ (G.map a).τ₁ = (leg c i).τ₁ := by
      rw [← ShortComplex.comp_τ₁, leg_w c a]
    have e2 : (leg c l).τ₁ ≫ (G.obj l).f ≫ (G.map b).τ₂ = c.pt.f ≫ (leg c k).τ₂ := by
      rw [← Category.assoc, (leg c l).comm₁₂, Category.assoc, ← ShortComplex.comp_τ₂, leg_w c b]
    rw [e1, Category.assoc, e2, pull_comp]
    exact hp.symm
  obtain ⟨j, f, hj⟩ := h₁ l z' hz'
  refine ⟨j, f ≫ a, ?_⟩
  have h3 : connect (hG l) z' = pull (G.map a).τ₃ (connect (hG i) z) := by
    rw [pull_connect (hG l) (hG i)]
    change connect (hG l) (_ - _) = _
    rw [connect_sub, connect_pull, sub_zero]
  rw [Functor.map_comp, ShortComplex.comp_τ₃, pull_comp, ← h3, pull_connect (hG j) (hG l)]
  have h4 : pull (G.map f).τ₁ z' = 0 := hj
  rw [h4, connect_zero]

include hG hc in
theorem injAt_step (h₂ : SurjAt F n (cone₂ c)) (h₁ : InjAt F n (cone₁ c))
    (h₂' : InjAt F (n + 1) (cone₂ c)) : InjAt F (n + 1) (cone₃ c) := by
  intro i y hy
  have h1 : pull (leg c i).τ₂ (pull (G.obj i).g y) = 0 := by
    rw [← pull_comp, (leg c i).comm₂₃, pull_comp]
    exact (congrArg _ hy).trans (map_zero _)
  obtain ⟨j, f, hf⟩ := h₂' i (pull (G.obj i).g y) h1
  have hf' : pull (G.obj j).g (pull (G.map f).τ₃ y) = 0 := by
    rw [← pull_comp, ← (G.map f).comm₂₃, pull_comp]
    exact hf
  have hy' : pull (leg c j).τ₃ (pull (G.map f).τ₃ y) = 0 := by
    rw [← pull_comp, ← ShortComplex.comp_τ₃, leg_w c f]
    exact hy
  obtain ⟨k, g, hg⟩ := injAt_step' hG hc h₂ h₁ j _ hf' hy'
  refine ⟨k, g ≫ f, ?_⟩
  change pull (G.map (g ≫ f)).τ₃ y = 0
  rw [Functor.map_comp, ShortComplex.comp_τ₃, pull_comp, hg]

omit [IsCofiltered I] in
include hG in
theorem injAt_zero (h₂ : InjAt F 0 (cone₂ c)) : InjAt F 0 (cone₃ c) := by
  intro i y hy
  have h1 : pull (leg c i).τ₂ (pull (G.obj i).g y) = 0 := by
    rw [← pull_comp, (leg c i).comm₂₃, pull_comp]
    exact (congrArg _ hy).trans (map_zero _)
  obtain ⟨j, f, hf⟩ := h₂ i (pull (G.obj i).g y) h1
  have := (hG j).epi_g
  refine ⟨j, f, pull_injective_of_epi (G.obj j).g _ ?_⟩
  change pull (G.obj j).g (pull (G.map f).τ₃ y) = 0
  rw [← pull_comp, ← (G.map f).comm₂₃, pull_comp]
  exact hf

omit [IsCofiltered I] in
include hG hc in
-- Surjectivity for the quotient, on classes killed by the middle term.
theorem surjAt_step' (h₁ : SurjAt F n (cone₁ c)) (y : Ext c.pt.X₃ F (n + 1))
    (hy : pull c.pt.g y = 0) :
    ∃ (i : I) (y' : Ext (G.obj i).X₃ F (n + 1)), pull (leg c i).τ₃ y' = y := by
  obtain ⟨z, rfl⟩ := exists_connect hc y hy
  obtain ⟨i, z', rfl⟩ := h₁ z
  exact ⟨i, connect (hG i) z', pull_connect hc (hG i) _ _⟩

omit [IsCofiltered I] in
include hG in
-- A class on the middle term of the limit which descends to the quotient of the limit comes, up to
-- a class killed by the middle term, from the quotient at a finite stage.
theorem exists_pull_sub (m : ℕ) (h₂ : SurjAt F m (cone₂ c)) (h₁ : InjAt F m (cone₁ c))
    (y : Ext c.pt.X₃ F m) :
    ∃ (i : I) (y' : Ext (G.obj i).X₃ F m), pull c.pt.g (y - pull (leg c i).τ₃ y') = 0 := by
  obtain ⟨i, p, hp⟩ := h₂ (pull c.pt.g y)
  have h1 : pull (leg c i).τ₁ (pull (G.obj i).f p) = 0 := by
    rw [← pull_comp, (leg c i).comm₁₂, pull_comp]
    have h2 : pull (leg c i).τ₂ p = pull c.pt.g y := hp
    rw [h2, ← pull_comp, c.pt.zero, pull_zero_map]
  obtain ⟨j, f, hf⟩ := h₁ i _ h1
  have h3 : pull (G.obj j).f (pull (G.map f).τ₂ p) = 0 := by
    rw [← pull_comp, ← (G.map f).comm₁₂, pull_comp]
    exact hf
  obtain ⟨r, hr⟩ := exists_pull_g (hG j) _ h3
  refine ⟨j, r, ?_⟩
  rw [map_sub, sub_eq_zero, ← pull_comp, ← (leg c j).comm₂₃, pull_comp, hr, ← pull_comp,
    ← ShortComplex.comp_τ₂, leg_w c f]
  exact hp.symm

include hG hc in
theorem surjAt_step (h₁ : SurjAt F n (cone₁ c)) (h₂ : SurjAt F (n + 1) (cone₂ c))
    (h₁' : InjAt F (n + 1) (cone₁ c)) : SurjAt F (n + 1) (cone₃ c) := by
  intro y
  obtain ⟨i, r, hr⟩ := exists_pull_sub hG (n + 1) h₂ h₁' y
  obtain ⟨k, s, hs⟩ := surjAt_step' hG hc h₁ _ hr
  let l := IsCofiltered.min i k
  let a : l ⟶ i := IsCofiltered.minToLeft i k
  let b : l ⟶ k := IsCofiltered.minToRight i k
  refine ⟨l, pull (G.map a).τ₃ r + pull (G.map b).τ₃ s, ?_⟩
  change pull (leg c l).τ₃ (pull (G.map a).τ₃ r + pull (G.map b).τ₃ s) = y
  rw [map_add, ← pull_comp, ← pull_comp, ← ShortComplex.comp_τ₃, ← ShortComplex.comp_τ₃, leg_w c a,
    leg_w c b, hs, add_sub_cancel]

omit [IsCofiltered I] in
include hG hc in
theorem surjAt_zero (h₂ : SurjAt F 0 (cone₂ c)) (h₁ : InjAt F 0 (cone₁ c)) :
    SurjAt F 0 (cone₃ c) := by
  intro y
  obtain ⟨i, r, hr⟩ := exists_pull_sub hG 0 h₂ h₁ y
  have := hc.epi_g
  exact ⟨i, r, (sub_eq_zero.1 (pull_injective_of_epi c.pt.g _ hr)).symm⟩

end ShortExact

section Complex

variable (C) in
-- The short complex `Zₙ₊₁ ⟶ Kₙ₊₁ ⟶ Zₙ` of a chain complex.
noncomputable def cyclesShortComplex (n : ℕ) : ChainComplex C ℕ ⥤ ShortComplex C where
  obj K := ShortComplex.mk (K.iCycles (n + 1)) (K.toCycles (n + 1) n) (by
    rw [← cancel_mono (K.iCycles n), Category.assoc, K.toCycles_i, K.iCycles_d, zero_comp])
  map φ :=
    { τ₁ := HomologicalComplex.cyclesMap φ (n + 1)
      τ₂ := φ.f (n + 1)
      τ₃ := HomologicalComplex.cyclesMap φ n
      comm₁₂ := HomologicalComplex.cyclesMap_i φ (n + 1)
      comm₂₃ := by
        rw [← cancel_mono (HomologicalComplex.iCycles _ n)]
        simp }
  map_id K := by
    ext <;> simp
  map_comp φ ψ := by
    ext <;> simp [HomologicalComplex.cyclesMap_comp]

omit [HasExt.{w} C] in
theorem epi_toCycles_of_exactAt (K : ChainComplex C ℕ) (n : ℕ) (hK : K.ExactAt n) :
    Epi (K.toCycles (n + 1) n) := by
  have h := (HomologicalComplex.exactAt_iff_exact_up_to_refinements K (n + 1) n _
    (by simp) rfl).1 hK
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A', π, hπ, x, hx⟩ := h (y ≫ K.iCycles n)
    (by rw [Category.assoc, K.iCycles_d, comp_zero])
  refine ⟨A', π, hπ, x, ?_⟩
  rw [← cancel_mono (K.iCycles n), Category.assoc, hx, Category.assoc, K.toCycles_i]

omit [HasExt.{w} C] in
theorem shortExact_cyclesShortComplex (K : ChainComplex C ℕ) (n : ℕ) (hK : K.ExactAt n) :
    ((cyclesShortComplex C n).obj K).ShortExact where
  mono_f := inferInstanceAs (Mono (K.iCycles (n + 1)))
  epi_g := epi_toCycles_of_exactAt K n hK
  exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A (x : A ⟶ K.X (n + 1)) (hx : x ≫ K.toCycles (n + 1) n = 0)
    have hx' : x ≫ K.d (n + 1) n = 0 := by
      rw [← K.toCycles_i, ← Category.assoc, hx, zero_comp]
    refine ⟨A, 𝟙 A, inferInstance, K.liftCycles x n (by simp) hx', ?_⟩
    exact (Category.id_comp x).trans (K.liftCycles_i x n (by simp) hx').symm

variable {K : I ⥤ ChainComplex C ℕ} {c : Cone K}
  (hK : ∀ i n, (K.obj i).ExactAt n) (hc : ∀ n, c.pt.ExactAt n)

-- The cone of the `n`-th terms.
noncomputable abbrev coneX (c : Cone K) (n : ℕ) : Cone (K ⋙ HomologicalComplex.eval C _ n) :=
  (HomologicalComplex.eval C _ n).mapCone c

-- The cone of the `n`-cycles.
noncomputable abbrev coneZ (c : Cone K) (n : ℕ) : Cone
    (K ⋙ HomologicalComplex.cyclesFunctor C _ n) :=
  (HomologicalComplex.cyclesFunctor C _ n).mapCone c

include hK hc in
-- Continuity in degrees `< q` of the positive terms of an exact complex gives continuity of its
-- cycles in the same degrees.
theorem injAt_surjAt_cycles (q : ℕ)
    (h : ∀ m < q, ∀ n, InjAt F m (coneX c (n + 1)) ∧ SurjAt F m (coneX c (n + 1))) :
    ∀ m < q, ∀ n, InjAt F m (coneZ c n) ∧ SurjAt F m (coneZ c n) := by
  have hS : ∀ n i, ((K ⋙ cyclesShortComplex C n).obj i).ShortExact := fun n i ↦
    shortExact_cyclesShortComplex _ n (hK i n)
  have hS' : ∀ n, ((cyclesShortComplex C n).mapCone c).pt.ShortExact := fun n ↦
    shortExact_cyclesShortComplex _ n (hc n)
  intro m
  induction m with
  | zero =>
    intro hm n
    have h1 : ∀ n, InjAt F 0 (coneZ c n) := fun n ↦
      injAt_zero (c := (cyclesShortComplex C n).mapCone c) (hS n) (h 0 hm n).1
    exact ⟨h1 n, surjAt_zero (c := (cyclesShortComplex C n).mapCone c) (hS n) (hS' n)
      (h 0 hm n).2 (h1 (n + 1))⟩
  | succ m ih =>
    intro hm n
    have hi := ih (by omega)
    have h1 : ∀ n, InjAt F (m + 1) (coneZ c n) := fun n ↦
      injAt_step (c := (cyclesShortComplex C n).mapCone c) (hS n) (hS' n)
        (h m (by omega) n).2 (hi (n + 1)).1 (h (m + 1) hm n).1
    exact ⟨h1 n, surjAt_step (c := (cyclesShortComplex C n).mapCone c) (hS n) (hS' n)
      (hi (n + 1)).2 (h (m + 1) hm n).2 (h1 (n + 1))⟩

theorem pull_injective_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] {m : ℕ} (y : Ext B F m)
    (hy : pull f y = 0) : y = 0 := by
  rw [← pull_id y, ← IsIso.inv_hom_id f, pull_comp, hy, map_zero]

include hK hc in
-- **Descent along an exact complex, injectivity.** Suppose `Ext^m(-, F)` is continuous on the
-- positive terms of the exact complexes `K i` for `m < q`. Then a class of degree `q` on `K i 0`
-- that dies on `K i 1` and in the limit dies at a finite stage.
theorem exists_pull_eq_zero_of_complex (q : ℕ)
    (h : ∀ m < q, ∀ n, InjAt F m (coneX c (n + 1)) ∧ SurjAt F m (coneX c (n + 1)))
    (i : I) (y : Ext ((K.obj i).X 0) F q) (hy : pull ((K.obj i).d 1 0) y = 0)
    (hy' : pull ((leg c i).f 0) y = 0) :
    ∃ (j : I) (f : j ⟶ i), pull ((K.map f).f 0) y = 0 := by
  have h1 : pull ((K.obj i).toCycles 1 0) (pull ((K.obj i).iCycles 0) y) = 0 := by
    rw [← pull_comp, HomologicalComplex.toCycles_i, hy]
  obtain _ | q := q
  · have := epi_toCycles_of_exactAt (K.obj i) 0 (hK i 0)
    have h2 := pull_injective_of_epi _ _ h1
    have h3 := pull_injective_of_isIso ((K.obj i).iCycles 0) y h2
    exact ⟨i, 𝟙 i, by rw [h3, map_zero]⟩
  · have hS : ∀ i, ((K ⋙ cyclesShortComplex C 0).obj i).ShortExact := fun i ↦
      shortExact_cyclesShortComplex _ 0 (hK i 0)
    have hS' : ((cyclesShortComplex C 0).mapCone c).pt.ShortExact :=
      shortExact_cyclesShortComplex _ 0 (hc 0)
    have h2 : pull (HomologicalComplex.cyclesMap (leg c i) 0) (pull ((K.obj i).iCycles 0) y) =
        0 := by
      rw [← pull_comp, HomologicalComplex.cyclesMap_i, pull_comp, hy', map_zero]
    obtain ⟨j, f, hf⟩ := injAt_step' (c := (cyclesShortComplex C 0).mapCone c) hS hS'
      (h q (by omega) 0).2
      (injAt_surjAt_cycles hK hc (q + 1) h q (by omega) 1).1 i _ h1 h2
    refine ⟨j, f, pull_injective_of_isIso ((K.obj j).iCycles 0) _ ?_⟩
    rw [← pull_comp, ← HomologicalComplex.cyclesMap_i, pull_comp]
    exact hf

include hK hc in
-- **Descent along an exact complex, surjectivity.** Suppose `Ext^m(-, F)` is continuous on the
-- positive terms of the exact complexes `K i` for `m < q`. Then a class of degree `q` on the limit
-- of the `K i 0` that dies on the limit of the `K i 1` comes from a finite stage.
theorem exists_pull_eq_of_complex (q : ℕ)
    (h : ∀ m < q, ∀ n, InjAt F m (coneX c (n + 1)) ∧ SurjAt F m (coneX c (n + 1)))
    (y : Ext (c.pt.X 0) F q) (hy : pull (c.pt.d 1 0) y = 0) [Nonempty I] :
    ∃ (i : I) (y' : Ext ((K.obj i).X 0) F q), pull ((leg c i).f 0) y' = y := by
  have h1 : pull (c.pt.toCycles 1 0) (pull (c.pt.iCycles 0) y) = 0 := by
    rw [← pull_comp, HomologicalComplex.toCycles_i, hy]
  obtain _ | q := q
  · have := epi_toCycles_of_exactAt c.pt 0 (hc 0)
    have h2 := pull_injective_of_epi _ _ h1
    have h3 := pull_injective_of_isIso (c.pt.iCycles 0) y h2
    exact ⟨Classical.arbitrary I, 0, by rw [h3, map_zero]⟩
  · have hS : ∀ i, ((K ⋙ cyclesShortComplex C 0).obj i).ShortExact := fun i ↦
      shortExact_cyclesShortComplex _ 0 (hK i 0)
    have hS' : ((cyclesShortComplex C 0).mapCone c).pt.ShortExact :=
      shortExact_cyclesShortComplex _ 0 (hc 0)
    obtain ⟨i, z₀, hz⟩ := surjAt_step' (c := (cyclesShortComplex C 0).mapCone c) hS hS'
      (injAt_surjAt_cycles hK hc (q + 1) h q (by omega) 1).2 _ h1
    obtain ⟨z, hz'⟩ : ∃ z : Ext ((K.obj i).cycles 0) F (q + 1),
        pull (HomologicalComplex.cyclesMap (leg c i) 0) z = pull (c.pt.iCycles 0) y := ⟨z₀, hz⟩
    refine ⟨i, pull (inv ((K.obj i).iCycles 0)) z, ?_⟩
    rw [← sub_eq_zero]
    refine pull_injective_of_isIso (c.pt.iCycles 0) _ ?_
    rw [map_sub, sub_eq_zero, ← hz', ← pull_comp, ← pull_comp,
      ← HomologicalComplex.cyclesMap_i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Complex

end Systems

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
