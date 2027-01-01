/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.RealSpectrum
public import MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

/-!
# Weak fibre products of affinoid perfectoid pairs and pulled-back v-covers

* `exists_fiber_object`: two morphisms of affinoid perfectoid pairs of characteristic `p` with the
  same target have a weak fibre product as soon as some object maps to both sources compatibly.
* `exists_finite_pullback_family`: for a v-cover of `X` and a morphism `g : Y ⟶ X` there are
  finitely many morphisms to `Y` whose composites with `g` factor through members of the cover and
  which reach all real points of `Y`.
-/

@[expose] public noncomputable section

open Topology NNReal CategoryTheory TensorProduct

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

variable {p : ℕ} [hp : Fact p.Prime]

/-- The ring homomorphism on plus rings given by a morphism of complete uniform Tate Huber pairs. -/
private def plusMap {P Q : HuberPair} (f : RingMap P Q) : P.plus →+* Q.plus :=
  (f.hom.comp P.plus.subtype).codRestrict Q.plus fun a ↦ f.plus a a.2

omit hp in
private theorem bijective_pow_plus {A : Type*} [CommRing A] {D : Subring A} {t : A}
    (H : IsPerfectTate p D t) : Function.Bijective fun a : D ↦ a ^ p := by
  constructor
  · intro a b hab
    exact Subtype.ext (H.perfect.1 (congrArg Subtype.val hab))
  · intro a
    obtain ⟨b, hb⟩ := H.perfect.2 (a : A)
    simp only at hb
    exact ⟨⟨b, H.root b (by rw [hb]; exact a.2)⟩, Subtype.ext hb⟩

/-- Let `f : U ⟶ X` and `g : Y ⟶ X` be morphisms of affinoid perfectoid pairs of characteristic `p`.
If some affinoid perfectoid pair of characteristic `p` has morphisms to `U` and to `Y` with the same
composite to `X`, then there are such a pair `V` and morphisms `q₁ : V ⟶ U` and `q₂ : V ⟶ Y` with
`q₁ ≫ f = q₂ ≫ g`, such that any `a : W ⟶ U` and `b : W ⟶ Y` with `a ≫ f = b ≫ g` are the composites
of one morphism `W ⟶ V` with `q₁` and `q₂`. -/
theorem exists_fiber_object {X U Y : CharPPerfectoidPair p} (f : U ⟶ X) (g : Y ⟶ X)
    (hW : ∃ (W : CharPPerfectoidPair p) (a : W ⟶ U) (b : W ⟶ Y), a ≫ f = b ≫ g) :
    ∃ (V : CharPPerfectoidPair p) (q₁ : V ⟶ U) (q₂ : V ⟶ Y), q₁ ≫ f = q₂ ≫ g ∧
      ∀ (W : CharPPerfectoidPair p) (a : W ⟶ U) (b : W ⟶ Y), a ≫ f = b ≫ g →
        ∃ c : W ⟶ V, c ≫ q₁ = a ∧ c ≫ q₂ = b := by
  obtain ⟨t, ht, hu, hn⟩ := exists_uniformizer X.toHuberPair
  have hnU := hn.map f.continuous
  have hnY := hn.map g.continuous
  have HX := isPerfectTate_plus ht hu hn
  have HU := isPerfectTate_plus (f.plus t ht) (hu.map f.hom) hnU
  have HY := isPerfectTate_plus (g.plus t ht) (hu.map g.hom) hnY
  let _ : Algebra X.plus U.plus := (plusMap f).toAlgebra
  let _ : Algebra X.plus Y.plus := (plusMap g).toAlgebra
  let E := U.plus ⊗[X.plus] Y.plus
  have hcharX : (p : X.plus) = 0 := Subtype.ext (by simp)
  have hcharE : (p : E) = 0 := by rw [← map_natCast (algebraMap X.plus E), hcharX, map_zero]
  have hperfE : Function.Bijective fun a : E ↦ a ^ p :=
    bijective_pow_tensorProduct hcharX (bijective_pow_plus HX) (bijective_pow_plus HU)
      (bijective_pow_plus HY)
  let i₁ : U.plus →+* E := (Algebra.TensorProduct.includeLeft : U.plus →ₐ[X.plus] E)
  let i₂ : Y.plus →+* E := (Algebra.TensorProduct.includeRight : Y.plus →ₐ[X.plus] E)
  have hi₁ : ∀ x : X.plus, i₁ (plusMap f x) = algebraMap X.plus E x := fun x ↦
    (Algebra.TensorProduct.includeLeft : U.plus →ₐ[X.plus] E).commutes x
  have hi₂ : ∀ x : X.plus, i₂ (plusMap g x) = algebraMap X.plus E x := fun x ↦
    (Algebra.TensorProduct.includeRight : Y.plus →ₐ[X.plus] E).commutes x
  let tE : E := algebraMap X.plus E ⟨t, ht⟩
  let loc : E →+* Localization.Away tE := algebraMap E (Localization.Away tE)
  have hut : IsUnit (loc tE) := IsLocalization.Away.algebraMap_isUnit tE
  have H : IsPerfectTate p loc.range (loc tE) := isPerfectTate_localization tE hcharE hperfE
  -- maps from the localized tensor product to a test object
  have key : ∀ (W : CharPPerfectoidPair p) (a : W ⟶ U) (b : W ⟶ Y), a ≫ f = b ≫ g →
      ∃ ψ : Localization.Away tE →+* W.ring, (∀ d ∈ loc.range, ψ d ∈ W.plus) ∧
        (∀ x, ψ (loc (i₁ x)) = a.hom x) ∧ (∀ y, ψ (loc (i₂ y)) = b.hom y) ∧
          ψ (loc tE) = a.hom (f.hom t) := by
    intro W a b hab
    have hab' : ∀ x, a.hom (f.hom x) = b.hom (g.hom x) := fun x ↦
      congrArg (fun k : W ⟶ X ↦ k.hom x) hab
    obtain ⟨ψ₀, hψ₁, hψ₂⟩ := exists_tensorProduct_lift (R := X.plus) (plusMap a) (plusMap b)
      (fun x ↦ Subtype.ext (hab' x))
    have hψt : ψ₀ tE = plusMap a (plusMap f ⟨t, ht⟩) := by
      rw [← hψ₁]
      exact congrArg ψ₀ (hi₁ ⟨t, ht⟩).symm
    have hunit : IsUnit ((W.plus.subtype.comp ψ₀) tE) := by
      rw [RingHom.comp_apply, hψt]
      exact (hu.map f.hom).map a.hom
    refine ⟨IsLocalization.Away.lift tE hunit, ?_, fun x ↦ ?_, fun y ↦ ?_, ?_⟩
    · rintro _ ⟨e, rfl⟩
      rw [IsLocalization.Away.lift_eq]
      exact (ψ₀ e).2
    · rw [IsLocalization.Away.lift_eq]
      exact congrArg Subtype.val (hψ₁ x)
    · rw [IsLocalization.Away.lift_eq]
      exact congrArg Subtype.val (hψ₂ y)
    · rw [IsLocalization.Away.lift_eq]
      exact congrArg Subtype.val hψt
  have hne : (1 : Localization.Away tE) ∉ scaled loc.range (loc tE) 1 := by
    rintro ⟨d, hd, h⟩
    obtain ⟨W, a, b, hab⟩ := hW
    obtain ⟨ψ, hψ, -, -, hψt⟩ := key W a b hab
    have h1 : loc tE * d = 1 := by simpa using h
    have h2 := congrArg ψ h1
    rw [map_mul, map_one, hψt] at h2
    exact not_exists_mul_eq_one ((hu.map f.hom).map a.hom)
      (hnU.map a.continuous) (hψ d hd) h2
  let ι := toPair H hne
  obtain ⟨g₁, hg₁⟩ := exists_extension HU.t_mem HU.t_unit HU.bounded ((ι.comp loc).comp i₁) (by
    have h1 : i₁ ⟨f.hom t, HU.t_mem⟩ = tE := hi₁ ⟨t, ht⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, h1]
    exact hut.map ι)
  obtain ⟨g₂, hg₂⟩ := exists_extension HY.t_mem HY.t_unit HY.bounded ((ι.comp loc).comp i₂) (by
    have h1 : i₂ ⟨g.hom t, HY.t_mem⟩ = tE := hi₂ ⟨t, ht⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, h1]
    exact hut.map ι)
  have hg₁' : ∀ (x : U.ring) (hx : x ∈ U.plus), g₁ x = ι (loc (i₁ ⟨x, hx⟩)) := hg₁
  have hg₂' : ∀ (x : Y.ring) (hx : x ∈ Y.plus), g₂ x = ι (loc (i₂ ⟨x, hx⟩)) := hg₂
  have hg₁t : g₁ (f.hom t) = ι (loc tE) := by
    rw [hg₁' _ HU.t_mem]
    exact congrArg (fun e ↦ ι (loc e)) (hi₁ ⟨t, ht⟩)
  have hg₂t : g₂ (g.hom t) = ι (loc tE) := by
    rw [hg₂' _ HY.t_mem]
    exact congrArg (fun e ↦ ι (loc e)) (hi₂ ⟨t, ht⟩)
  let q₁ : RingMap U.toHuberPair (completedPair H hne).toHuberPair :=
    ringMapOfBounded HU.t_unit hnU g₁
      (fun x hx ↦ by rw [hg₁' x hx]; exact toPair_mem_plus H hne ⟨_, rfl⟩)
      (by rw [hg₁t]; exact isTopologicallyNilpotent_toPair H hne)
  let q₂ : RingMap Y.toHuberPair (completedPair H hne).toHuberPair :=
    ringMapOfBounded HY.t_unit hnY g₂
      (fun x hx ↦ by rw [hg₂' x hx]; exact toPair_mem_plus H hne ⟨_, rfl⟩)
      (by rw [hg₂t]; exact isTopologicallyNilpotent_toPair H hne)
  refine ⟨completedPair H hne, q₁, q₂, ?_, fun W a b hab ↦ ?_⟩
  · apply RingMap.ext
    refine ringHom_ext_of_plus hu hn ht fun x hx ↦ ?_
    change g₁ (f.hom x) = g₂ (g.hom x)
    rw [hg₁' _ (f.plus x hx), hg₂' _ (g.plus x hx)]
    exact congrArg (fun e ↦ ι (loc e)) ((hi₁ ⟨x, hx⟩).trans (hi₂ ⟨x, hx⟩).symm)
  · obtain ⟨ψ, hψ, hψ₁, hψ₂, hψt⟩ := key W a b hab
    obtain ⟨c, hc⟩ := exists_ringMap_of_completedPair H hne W.toHuberPair ψ hψ (by
      rw [hψt]; exact hnU.map a.continuous)
    refine ⟨c, ?_, ?_⟩
    · apply RingMap.ext
      refine ringHom_ext_of_plus HU.t_unit hnU HU.t_mem fun x hx ↦ ?_
      change c.hom (g₁ x) = a.hom x
      rw [hg₁' x hx, hc, hψ₁]
    · apply RingMap.ext
      refine ringHom_ext_of_plus HY.t_unit hnY HY.t_mem fun x hx ↦ ?_
      change c.hom (g₂ x) = b.hom x
      rw [hg₂' x hx, hc, hψ₂]

/-- Let the family `f i : U i ⟶ X` be a v-cover of an affinoid perfectoid pair `X` of characteristic
`p`, let `g : Y ⟶ X` be a morphism of such pairs, and let `t` be a topologically nilpotent unit of
the ring of `X` lying in its plus ring. Then there are finitely many morphisms `q j : V j ⟶ Y` such
that every `q j ≫ g` factors through some `f i`, and such that every real point of `Y`, relative to
the image of `t`, is the restriction of a real point of some `V j`. -/
theorem exists_finite_pullback_family {X Y : CharPPerfectoidPair p} {ι : Type 1}
    (U : ι → CharPPerfectoidPair p) (f : ∀ i, U i ⟶ X) (hf : IsVCover p X U f) (g : Y ⟶ X)
    {t : X.ring} (ht : t ∈ X.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) :
    ∃ (J : Type 1) (_ : Finite J) (V : J → CharPPerfectoidPair p) (q : ∀ j, V j ⟶ Y),
      (∀ j, ∃ (i : ι) (r : V j ⟶ U i), r ≫ f i = q j ≫ g) ∧
      ∀ y ∈ realPoints Y.plus (g.hom t), ∃ j, ∃ v ∈ realPoints (V j).plus ((q j).hom (g.hom t)),
        v.comap (q j).hom = y := by
  classical
  obtain ⟨I, O, -, hO⟩ := hf ⊤ (isCompact_univ_space X.toHuberPair)
  let J := {i : ι // i ∈ I ∧ ∃ (W : CharPPerfectoidPair p) (a : W ⟶ U i) (b : W ⟶ Y),
    a ≫ f i = b ≫ g}
  have hJ : Finite J := Finite.of_injective (fun j : J ↦ (⟨j.1, j.2.1⟩ : I)) fun a b h ↦
    Subtype.ext (congrArg (fun x : I ↦ (x : ι)) h)
  choose V q₁ q₂ hq hV using fun j : J ↦ exists_fiber_object (f j.1) g j.2.2
  refine ⟨J, hJ, V, q₂, fun j ↦ ⟨j.1, q₁ j, hq j⟩, fun y hy ↦ ?_⟩
  have hx : y.comap g.hom ∈ realPoints X.plus t := comap_mem_realPoints g hy
  let x' := realPoint hu hn _ hx
  obtain ⟨i, hi, u, -, hux⟩ : ∃ i ∈ I, ∃ u ∈ (O i : Set _), spaceMap p (f i) u = x' := by
    have h1 : x' ∈ ⋃ i ∈ I, spaceMap p (f i) '' (O i : Set _) := hO ▸ Set.mem_univ x'
    simpa using h1
  have hnU := hn.map (f i).continuous
  have hnY := hn.map g.continuous
  obtain ⟨w, hw, hwu⟩ := exists_realPoint_of_space (hu.map (f i).hom) hnU u
  have hwx : w.comap (f i).hom = y.comap g.hom := by
    refine eq_of_mono hx.2 (show w ((f i).hom t) = 1 / 2 from hw.2) fun a b hab ↦ ?_
    refine hwu _ _ ?_
    have h1 : x'.1.relation.vle a b := hab
    rw [← hux] at h1
    exact h1
  have hwx' : ∀ a, w ((f i).hom a) = y (g.hom a) := fun a ↦ congrArg (fun v ↦ v a) hwx
  obtain ⟨W, k₁, k₂, hk, -, hk₂, -⟩ := exists_test_object (f i) g ht hu hn (y.comap g.hom) w y
    (fun a b ↦ by rw [hwx', hwx']; rfl) (fun a b ↦ Iff.rfl)
    (by rw [hx.2, ← NNReal.coe_lt_coe]; push_cast; norm_num) hw.1 hy.1
  let j : J := ⟨i, hi, W, k₁, k₂, hk⟩
  obtain ⟨c, -, hc₂⟩ := hV j W k₁ k₂ hk
  have hnW := hnY.map k₂.continuous
  obtain ⟨v, hv⟩ := realPoints_nonempty (k₂.plus _ (g.plus t ht)) ((hu.map g.hom).map k₂.hom) hnW
  have hc₂' : ∀ a, c.hom ((q₂ j).hom a) = k₂.hom a := fun a ↦
    congrArg (fun k : W ⟶ Y ↦ k.hom a) hc₂
  refine ⟨j, v.comap c.hom, ⟨fun a ha ↦ hv.1 _ (c.plus a ha), ?_⟩, ?_⟩
  · rw [Valuation.comap_apply, hc₂']
    exact hv.2
  · refine eq_of_mono (t := g.hom t) hy.2 ?_ fun a b hab ↦ ?_
    · rw [Valuation.comap_apply, Valuation.comap_apply, hc₂']
      exact hv.2
    · rw [Valuation.comap_apply, Valuation.comap_apply, Valuation.comap_apply,
        Valuation.comap_apply, hc₂', hc₂']
      obtain ⟨d, hd, h⟩ := hk₂ a b hab
      rw [h, map_mul]
      exact mul_le_of_le_one_right' (hv.1 d hd)

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
