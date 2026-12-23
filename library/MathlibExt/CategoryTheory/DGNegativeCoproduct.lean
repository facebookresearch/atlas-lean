/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGMoritaCospanModels

/-!
# The negative-cyclic complex of a disjoint coproduct of DG categories

Let `S` be a negative trace system over a field `k`, and let `P` be a disjoint coproduct of the DG
categories `A` and `B`. The maps induced by the two inclusions make the negative-cyclic complex of
`P.category` the biproduct of those of `A` and `B`, and `dg_negative_coproduct` is the resulting
isomorphism. It identifies the map induced by a DG functor `f` out of `P.category` with the map
whose components are induced by the two restrictions of `f`. The definition keeps the full name of
the wanted definition it provides (hence `nolint defsWithUnderscore` on it).

Source: `MathlibExt.CategoryTheory.DGMoritaCospanModels`, structures `DGCoproductModel`
and `NegativeCoproductModel` (the specification). The construction is derived here.
-/

open CategoryTheory Limits MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

universe u

/-- The maps `f` and `g` are the two injections of a biproduct. -/
private def IsBiproduct {V : Type*} [Category* V] [Preadditive V] {X Y Z : V}
    (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∃ (p : Z ⟶ X) (q : Z ⟶ Y), f ≫ p = 𝟙 X ∧ g ≫ p = 0 ∧ f ≫ q = 0 ∧ g ≫ q = 𝟙 Y ∧
    p ≫ f + q ≫ g = 𝟙 Z

section Summand

variable {k : Type u} [CommRing k] {C D : DGCat k}

/-- The DG functor `F` is injective on objects and fully faithful, and the Hom complex from an
object of its image to an object outside its image is zero. -/
private structure IsSummand (F : C ⟶ D) : Prop where
  injective : Function.Injective F.obj
  isIso (a b : C) : IsIso (F.map a b)
  isZero (a : C) (y : D) : y ∉ Set.range F.obj → IsZero (dgHomComplex k (F.obj a) y)

/-- The inclusion of the tensor word of one object string in the bar term. -/
private noncomputable abbrev wordι (C : DGCat k) {n : ℕ} (s : CyclicObjects C n) :
    cycleTensor C s ⟶ barTerm C n :=
  Sigma.ι (fun t : CyclicObjects C n => cycleTensor C t) s

private theorem wordι_barMap (F : C ⟶ D) {n : ℕ} (s : CyclicObjects C n) :
    wordι C s ≫ barMap F n = mapCycleTensor F s ≫ wordι D (mappedObjects F s) :=
  Sigma.ι_comp_desc _ _

private theorem bar_hom_ext {n : ℕ} {X : Cochains k} {f g : barTerm C n ⟶ X}
    (h : ∀ s, wordι C s ≫ f = wordι C s ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

private theorem isIso_mapPathTensor {F : C ⟶ D} (hF : IsSummand F) (a : C) (xs : List C) (b : C) :
    IsIso (mapPathTensor F a xs b) := by
  induction xs generalizing a with
  | nil =>
    have := hF.isIso a b
    exact inferInstanceAs (IsIso (F.map a b ⊗ₘ 𝟙 (𝟙_ (Cochains k))))
  | cons z zs ih =>
    have := hF.isIso a z
    have := ih z
    exact inferInstanceAs (IsIso (F.map a z ⊗ₘ mapPathTensor F z zs b))

private theorem mappedObjects_injective {F : C ⟶ D} (hF : IsSummand F) (n : ℕ) :
    Function.Injective (mappedObjects F (n := n)) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  obtain ⟨h₁, h₂⟩ := CyclicObjects.mk.inj h
  obtain rfl : a = b := hF.injective h₁
  obtain rfl : s = t := funext fun i => hF.injective (congrFun h₂ i)
  rfl

/-- A tensor word starting in the image of `F` vanishes unless its string stays in the image. -/
private theorem pathTensor_eq_zero_or {F : C ⟶ D} (hF : IsSummand F) (a : C) (xs : List D)
    (y : D) : 𝟙 (pathTensor D (F.obj a) xs y) = 0 ∨ ∀ x ∈ xs, x ∈ Set.range F.obj := by
  induction xs generalizing a with
  | nil => simp
  | cons z zs ih =>
    change 𝟙 (dgHomComplex k (F.obj a) z ⊗ pathTensor D z zs y) = 0 ∨ _
    rw [← id_tensorHom_id]
    by_cases hz : z ∈ Set.range F.obj
    · obtain ⟨b, rfl⟩ := hz
      rcases ih b with h | h
      · exact .inl (h ▸ HomologicalComplex.tensorHom_zero _)
      · exact .inr (by simpa using h)
    · exact .inl ((hF.isZero a z hz).eq_of_src (𝟙 _) 0 ▸ HomologicalComplex.zero_tensorHom _)

private theorem cycleTensor_eq_zero_or {F : C ⟶ D} (hF : IsSummand F) {n : ℕ}
    (s : CyclicObjects D n) (hs : s.root ∈ Set.range F.obj) :
    𝟙 (cycleTensor D s) = 0 ∨ s ∈ Set.range (mappedObjects F) := by
  obtain ⟨_, t⟩ := s
  obtain ⟨a, rfl⟩ := hs
  refine (pathTensor_eq_zero_or hF a (List.ofFn t) (F.obj a)).imp_right fun h => ?_
  choose r hr using fun i => h (t i) (by simp)
  exact ⟨⟨a, r⟩, by rw [mappedObjects, funext hr]⟩

/-- The bar map of a summand has a retraction that is zero on the strings whose distinguished
object lies outside the image, and inverse to the bar map on all other strings. -/
private theorem exists_barMap_retraction {F : C ⟶ D} (hF : IsSummand F) (n : ℕ) :
    ∃ p : barTerm D n ⟶ barTerm C n, barMap F n ≫ p = 𝟙 _ ∧
      (∀ s, s.root ∈ Set.range F.obj → wordι D s ≫ p ≫ barMap F n = wordι D s) ∧
      ∀ s, s.root ∉ Set.range F.obj → wordι D s ≫ p = 0 := by
  have (s : CyclicObjects C n) : IsIso (mapCycleTensor F s) :=
    IsIso.comp_isIso' (isIso_mapPathTensor hF s.root (List.ofFn s.tail) s.root) inferInstance
  have (s : CyclicObjects D n) : ∃ g : cycleTensor D s ⟶ barTerm C n,
      (∀ t (h : mappedObjects F t = s),
        mapCycleTensor F t ≫ eqToHom (by rw [h]) ≫ g = wordι C t) ∧
      (s.root ∈ Set.range F.obj → g ≫ barMap F n = wordι D s) ∧
      (s.root ∉ Set.range F.obj → g = 0) := by
    by_cases hs : s ∈ Set.range (mappedObjects F)
    · obtain ⟨t, rfl⟩ := hs
      refine ⟨inv (mapCycleTensor F t) ≫ wordι C t, fun t' h => ?_, fun _ => ?_, fun h => ?_⟩
      · obtain rfl := mappedObjects_injective hF n h
        simp
      · rw [Category.assoc, wordι_barMap, IsIso.inv_hom_id_assoc]
      · exact absurd ⟨t.root, rfl⟩ h
    · refine ⟨0, fun t h => absurd ⟨t, h⟩ hs, fun h => ?_, fun _ => rfl⟩
      have h₀ := (cycleTensor_eq_zero_or hF s h).resolve_right hs
      exact ((IsZero.iff_id_eq_zero _).2 h₀).eq_of_src _ _
  choose g hg h₁ h₀ using this
  obtain ⟨p, hp⟩ : ∃ p : barTerm D n ⟶ barTerm C n, ∀ s, wordι D s ≫ p = g s :=
    ⟨Sigma.desc g, fun _ => Sigma.ι_comp_desc _ _⟩
  refine ⟨p, bar_hom_ext fun s => ?_, fun s h => ?_, fun s h => ?_⟩
  · rw [← Category.assoc, wordι_barMap, Category.assoc, hp, Category.comp_id]
    simpa using hg _ s rfl
  · rw [← Category.assoc, hp, h₁ s h]
  · rw [hp, h₀ s h]

end Summand

section NegativeCyclic

variable {k : Type u} [CommRing k] {A B D : DGCat k} (S : NegativeTraceSystem k)

/-- The coordinates of a negative-cyclic cochain, one for each power of `u` and each bar degree. -/
private noncomputable def coordinates (C : DGCat k) (n : ℤ) :
    (S.negative C).complex.X n ≃ₗ[k] ∀ i : ℕ, TraceValues C (n - 2 * (i : ℤ)) :=
  ((S.negative C).termIso n).toLinearEquiv ≪≫ₗ
    LinearEquiv.piCongrRight fun i =>
      ((S.mixed C).total.termIso (n - 2 * (i : ℤ))).toLinearEquiv

/-- A DG functor acts on the coordinates by its bar maps. -/
private theorem coordinates_map (f : A ⟶ D) (n : ℤ) (z : (S.negative A).complex.X n) (i m : ℕ) :
    coordinates S D n ((S.map f).map.f n z) i m = (barMap f m).f _ (coordinates S A n z i m) := by
  have h₁ := congrFun (ConcreteCategory.congr_hom ((S.map f).normalized n) z) i
  have h₂ := ConcreteCategory.congr_hom ((S.traceMap f).term_eq (n - 2 * (i : ℤ)))
    (((S.negative A).termIso n).hom z i)
  have h₃ (r : ℤ) : traceTermMap f r = DirectSum.lmap fun m => ((barMap f m).f (r + m)).hom :=
    DirectSum.linearMap_ext _ fun m => LinearMap.ext fun x => by simp [traceTermMap, includeTrace]
  refine (congrArg (fun w => ((S.mixed D).total.termIso _).hom.hom w m) h₁).trans ?_
  refine (congrArg (· m) h₂).trans ?_
  exact congrArg (fun w : TraceValues D _ => w m)
    (LinearMap.congr_fun (h₃ (n - 2 * (i : ℤ))) (coordinates S A n z i))

/-- If the bar maps of `f` and `g` are the injections of a biproduct in every bar degree, then so
are their maps of negative-cyclic complexes in every degree. -/
private theorem isBiproduct_negative {f : A ⟶ D} {g : B ⟶ D}
    (h : ∀ m, IsBiproduct (barMap f m) (barMap g m)) (n : ℤ) :
    IsBiproduct ((S.map f).map.f n) ((S.map g).map.f n) := by
  choose p q hfp hgp hfq hgq hpq using h
  -- Bar maps in every bar degree induce a map of negative-cyclic terms, coordinate by coordinate.
  let T {C : DGCat k} (e : ∀ m, barTerm D m ⟶ barTerm C m) :
      (S.negative D).complex.X n ⟶ (S.negative C).complex.X n :=
    ModuleCat.ofHom ((coordinates S C n).symm.toLinearMap ∘ₗ
      LinearMap.piMap (fun i : ℕ => DirectSum.lmap fun m =>
        ((e m).f (n - 2 * (i : ℤ) + m)).hom) ∘ₗ (coordinates S D n).toLinearMap)
  have hT {C : DGCat k} (e : ∀ m, barTerm D m ⟶ barTerm C m) (z) (i m : ℕ) :
      coordinates S C n (T e z) i m = (e m).f _ (coordinates S D n z i m) := by
    simp [T]
  have ext {C : DGCat k} {z w : (S.negative C).complex.X n}
      (h : ∀ i m, coordinates S C n z i m = coordinates S C n w i m) : z = w :=
    (coordinates S C n).injective (funext fun i => DFinsupp.ext (h i))
  have ev {X Y : Cochains k} {a b : X ⟶ Y} (h : a = b) (r : ℤ) (x : X.X r) :
      a.f r x = b.f r x := by rw [h]
  refine ⟨T p, T q, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine ConcreteCategory.hom_ext _ _ fun z => ext fun i m => ?_
  · simpa [hT, coordinates_map] using ev (hfp m) _ (coordinates S A n z i m)
  · simpa [hT, coordinates_map] using ev (hgp m) _ (coordinates S B n z i m)
  · simpa [hT, coordinates_map] using ev (hfq m) _ (coordinates S A n z i m)
  · simpa [hT, coordinates_map] using ev (hgq m) _ (coordinates S B n z i m)
  · simpa [hT, coordinates_map] using ev (hpq m) _ (coordinates S D n z i m)

/-- Two cochain maps that are the injections of a biproduct in every degree identify their target
with the biproduct of their sources. -/
private theorem isIso_biprodDesc {X Y Z : Cochains k} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : ∀ n, IsBiproduct (f.f n) (g.f n)) : IsIso (biprod.desc f g) := by
  have (n : ℤ) : IsIso ((biprod.desc f g).f n) := by
    obtain ⟨p, q, hfp, hgp, hfq, hgq, hpq⟩ := h n
    refine ⟨p ≫ (biprod.inl : X ⟶ X ⊞ Y).f n + q ≫ (biprod.inr : Y ⟶ X ⊞ Y).f n, ?_, ?_⟩
    · apply HomologicalComplex.biprodX_ext_from <;>
        simp [reassoc_of% hfp, reassoc_of% hgp, reassoc_of% hfq, reassoc_of% hgq]
    · simpa using hpq
  exact HomologicalComplex.Hom.isIso_of_components _

end NegativeCyclic

/-- The bar maps of the two inclusions of a disjoint coproduct are the injections of a biproduct. -/
private theorem isBiproduct_barMap {k : Type u} [Field k] {A B : DGCat k}
    (P : DGCoproductModel A B) (n : ℕ) : IsBiproduct (barMap P.inl n) (barMap P.inr n) := by
  have cover (x : P.category) : x ∈ Set.range P.inl.obj ∨ x ∈ Set.range P.inr.obj := by
    rcases h : P.objects x with a | b
    · exact .inl ⟨a, P.objects.injective (by rw [P.inl_object, h])⟩
    · exact .inr ⟨b, P.objects.injective (by rw [P.inr_object, h])⟩
  have disjoint {x : P.category} (hl : x ∈ Set.range P.inl.obj) : x ∉ Set.range P.inr.obj := by
    rintro ⟨b, rfl⟩
    obtain ⟨a, h⟩ := hl
    simpa [P.inl_object, P.inr_object] using congrArg P.objects h
  obtain ⟨p, hp, hp₁, hp₀⟩ := exists_barMap_retraction (F := P.inl)
    { injective a a' h := Sum.inl_injective (by rw [← P.inl_object, ← P.inl_object, h])
      isIso := P.inl_fullyFaithful
      isZero a y hy := by
        obtain ⟨b, rfl⟩ := (cover y).resolve_left hy
        exact (P.cross_zero a b).1 } n
  obtain ⟨q, hq, hq₁, hq₀⟩ := exists_barMap_retraction (F := P.inr)
    { injective b b' h := Sum.inr_injective (by rw [← P.inr_object, ← P.inr_object, h])
      isIso := P.inr_fullyFaithful
      isZero b y hy := by
        obtain ⟨a, rfl⟩ := (cover y).resolve_right hy
        exact (P.cross_zero a b).2 } n
  refine ⟨p, q, hp, bar_hom_ext fun s => ?_, bar_hom_ext fun s => ?_, hq, bar_hom_ext fun s => ?_⟩
  · rw [← Category.assoc, wordι_barMap, Category.assoc, hp₀ _ fun h => disjoint h ⟨_, rfl⟩,
      comp_zero, comp_zero]
  · rw [← Category.assoc, wordι_barMap, Category.assoc, hq₀ _ (disjoint ⟨_, rfl⟩),
      comp_zero, comp_zero]
  · rw [Preadditive.comp_add, Category.comp_id]
    by_cases h : s.root ∈ Set.range P.inl.obj
    · rw [hp₁ s h, ← Category.assoc _ q, hq₀ s (disjoint h), zero_comp, add_zero]
    · rw [hq₁ s ((cover _).resolve_left h), ← Category.assoc _ p, hp₀ s h, zero_comp, zero_add]

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- The full [[u]] trace of the actual coproduct splits on its native inclusion maps. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_negative_coproduct (k : Type u) [Field k] (A B : DGCat k)
    (S : NegativeTraceSystem k) (P : DGCoproductModel A B) : NegativeCoproductModel S P :=
  have := isIso_biprodDesc (isBiproduct_negative S (isBiproduct_barMap P))
  { iso := (asIso (biprod.desc (S.map P.inl).map (S.map P.inr).map)).symm
    inl_eq := by simp
    inr_eq := by simp
    map_eq := fun f => by
      rw [Iso.symm_hom, Iso.eq_inv_comp, S.map_comp, S.map_comp]
      apply biprod.hom_ext' <;> simp }

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
