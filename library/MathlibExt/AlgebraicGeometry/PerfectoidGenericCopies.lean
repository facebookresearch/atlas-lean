/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidGeometricPoints
public import MathlibExt.AlgebraicGeometry.PerfectoidSliceSites
import MathlibExt.AlgebraicGeometry.PerfectoidAffineSections
import MathlibExt.AlgebraicGeometry.PerfectoidPointSections
import MathlibExt.AlgebraicGeometry.PerfectoidPointwiseDescent
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.AlgebraicGeometry.PerfectoidUltraproduct

/-!
# Lifts of a quotient section over a valued field

Let `L` be an algebraically closed valued field pair over an affine perfectoid `T` such that the
image of the ring of `T` in the field of `L` is an algebraically closed subfield. The pullback to a
valued field pair of a lift to `L` of a section of a diamond quotient over `T` depends only on the
map to `T`, not on the map to `L`.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory CategoryTheory.Limits Opposite
open AffinePerfectoidVSite PerfectoidLocalModels PerfectoidDiamondModels PerfectoidSliceSites
open MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

/-- Monic polynomials of positive degree have roots. -/
@[expose] def HasRoots (A : Type) [CommRing A] : Prop :=
  ∀ q : Polynomial A, q.Monic → q.natDegree ≠ 0 → ∃ a, q.eval a = 0

open ValuativeRel in
/-- The coarsening of a valuation relation by the integral elements of another one. -/
@[instance_reducible] private def coarsen {A B : Type} [CommRing A] [CommRing B] (u : A →+* B)
    [ValuativeRel A] [ValuativeRel B] : ValuativeRel B where
  vle x y := ∃ a : A, a ≤ᵥ 1 ∧ x ≤ᵥ u a * y
  vle_total x y := (vle_total x y).imp (fun h ↦ ⟨1, vle_refl _, by simpa using h⟩)
    (fun h ↦ ⟨1, vle_refl _, by simpa using h⟩)
  vle_trans := by
    rintro x y z ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    refine ⟨a * b, by simpa using mul_vle_mul ha hb, h.trans ?_⟩
    simpa only [map_mul, mul_assoc] using mul_vle_mul_right h' (u a)
  vle_add := by
    rintro x y z ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    rcases vle_total (u a * z) (u b * z) with e | e
    · exact ⟨b, hb, vle_add (h.trans e) h'⟩
    · exact ⟨a, ha, vle_add h (h'.trans e)⟩
  mul_vle_mul_left := by
    rintro x y ⟨a, ha, h⟩ z
    exact ⟨a, ha, by simpa only [mul_assoc] using mul_vle_mul_left h z⟩
  vle_mul_cancel := by
    rintro x y z hz ⟨a, ha, h⟩
    have hz' : ¬ z ≤ᵥ 0 := fun h ↦ hz ⟨1, vle_refl _, by simpa using h⟩
    exact ⟨a, ha, vle_mul_cancel hz' (by simpa only [mul_assoc] using h)⟩
  not_vle_one_zero := by
    rintro ⟨a, -, h⟩
    exact not_vle_one_zero (by simpa using h)
  vle_mul_comm := ⟨1, vle_refl _, by simp [mul_comm, vle_refl]⟩

open ValuativeRel in
/-- A map to a valued field pair which hits its closed point is surjective on points. -/
theorem surjective_of_closed {M L : Affine p} {m : Space p M} {l : Space p L}
    (hl : IsClosedPoint L l) (u : M ⟶ L) (h : spaceMap p u m = l) :
    Function.Surjective (spaceMap p u) := by
  intro t
  let _ : ValuativeRel L.ring := t.1.relation
  let _ : ValuativeRel M.ring := m.1.relation
  let _ := hl.1.toField
  have hlm (a b : L.ring) : l.1.relation.vle a b ↔ u.hom a ≤ᵥ u.hom b := by rw [← h]; rfl
  have hdiv {a b : L.ring} (hb : b ≠ 0) (hab : u.hom a ≤ᵥ u.hom b) : a ≤ᵥ b := by
    have e : a * b⁻¹ ∈ L.plus := by
      rw [← hl.2.2, hlm, map_mul, map_one]
      have := mul_vle_mul_left hab (u.hom b⁻¹)
      rwa [← map_mul u.hom b, mul_inv_cancel₀ hb, map_one] at this
    have := mul_vle_mul_left (t.2.2 _ e : a * b⁻¹ ≤ᵥ 1) b
    rwa [mul_assoc, inv_mul_cancel₀ hb, mul_one, one_mul] at this
  have hzero {a : L.ring} (ha : a ≤ᵥ 0) : a = 0 := vle_zero_iff.mp ha
  have hc {x y : M.ring} (h : x ≤ᵥ y) : (coarsen u.hom).vle x y := ⟨1, vle_refl _, by simpa⟩
  obtain ⟨w, hw⟩ := M.toHuberPair.exists_space_eq (coarsen u.hom) (fun a ha ↦ hc (m.2.2 a ha))
    (s := Units.map u.hom.toMonoidHom L.parameter)
    (by
      rintro ⟨a, ha, e⟩
      have e' : u.hom 1 ≤ᵥ u.hom (a * L.parameter) := by simpa using e
      have h0 : a * (L.parameter : L.ring) ≠ 0 := by
        rintro h0
        rw [h0, map_one, map_zero] at e'
        exact not_vle_one_zero e'
      refine L.toHuberPair.parameter_vlt_one t ((hdiv h0 e').trans ?_)
      simpa using mul_vle_mul_left ha (L.parameter : L.ring))
    fun a ha ↦ (M.toHuberPair.exists_unit_vle m fun h ↦ ha (hc h)).imp fun _ ↦ hc
  refine ⟨w, Subtype.ext ?_⟩
  change AffineAdicSpectra.comap u.hom w.1 = t.1
  rw [hw]
  refine AffineAdicSpectra.Spectrum.ext (ValuativeRel.ext (funext fun x ↦ funext fun y ↦
    propext ?_))
  constructor
  · rintro ⟨a, ha, e⟩
    rw [← map_mul] at e
    by_cases h0 : a * y = 0
    · rw [h0, map_zero, ← map_zero u.hom, ← hlm, hl.2.1] at e
      rw [e]
      exact zero_vle _
    · refine (hdiv h0 e).trans ?_
      simpa using mul_vle_mul_left ha y
  · intro hxy
    by_cases h0 : y = 0
    · subst h0
      exact ⟨1, vle_refl _, by rw [hzero hxy]; simp [vle_refl]⟩
    · refine ⟨x * y⁻¹, ?_, ?_⟩
      · have := mul_vle_mul_left hxy y⁻¹
        rwa [mul_inv_cancel₀ h0] at this
      · rw [← map_mul, mul_assoc, inv_mul_cancel₀ h0, mul_one]

private theorem cancel_of_surjective {X : PerfectoidSpace p} {M L : Affine p} {u : M ⟶ L}
    (h : Function.Surjective (spaceMap p u)) {a b : affineSheaf p L ⟶ X.sheaf}
    (e : affineMap p u ≫ a = affineMap p u ≫ b) : a = b := by
  apply (affineSections p).injective
  have hX := (isSheaf_iff_isSheaf_of_type _ _).1 X.sheaf.property
  refine (hX _ (cover_mem p L _ _ (isVCover_of_surjective u h))).isSeparatedFor.ext ?_
  rintro V v ⟨W, v', _, ⟨_⟩, rfl⟩
  rw [← affineSections_precomp, ← affineSections_precomp, affineMap_comp, Category.assoc,
    Category.assoc, e]

/-- Lifts of the same quotient section over a larger valued field pair are already defined over
an algebraically closed one. -/
private theorem exists_lift_of_closed (R : Relation p) {M L : Affine p} {m : Space p M}
    {l : Space p L} (hm : IsClosedPoint M m) (hl : IsClosedPoint L l) (hL : HasRoots L.ring)
    (u : M ⟶ L) (h : spaceMap p u m = l) (z : affineSheaf p L ⟶ R.X.sheaf)
    (w : affineSheaf p M ⟶ R.X.sheaf)
    (e : w ≫ quotientAtlas p R = affineMap p u ≫ z ≫ quotientAtlas p R) :
    ∃ y : affineSheaf p L ⟶ R.X.sheaf, affineMap p u ≫ y = w ∧
      y ≫ quotientAtlas p R = z ≫ quotientAtlas p R := by
  have hk := isKernelPair_quotientAtlas p R
  have he : (affineMap p u ≫ z) ≫ quotientAtlas p R = w ≫ quotientAtlas p R := by
    rw [Category.assoc, e]
  let r := hk.lift (affineMap p u ≫ z) w he
  obtain ⟨v, hv, hs⟩ := exists_lift_of_proetale hm hl hL h R.source_proetale z r
    (hk.lift_fst _ _ _)
  refine ⟨v ≫ R.target, ?_, ?_⟩
  · rw [← Category.assoc, hv]
    exact hk.lift_snd _ _ _
  · rw [Category.assoc, ← hk.w, ← Category.assoc, hs]

/-- Let the image of the ring of `T` in the field of `L` be an algebraically closed subfield. There
are a valued field pair `L₁` over two copies of `L` that agree over `T` and a valued field pair `L₂`
over three copies, any two of which come from `L₁`. After a map that is surjective on points, two
maps of a valued field pair to `L` that agree over `T` are the first copies of two maps to `L₁` with
the same second copy. -/
private theorem exists_generic_copies {L T : Affine p} {l : Space p L} (hl : IsClosedPoint L l)
    (c : L ⟶ T) (hc : ∀ a : T.ring, c.hom a ≠ 0 → ∃ b, c.hom (a * b) = 1)
    (hr : ∀ q : Polynomial T.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, c.hom (q.eval a) = 0) :
    ∃ (L₁ L₂ : Affine p) (l₁ : Space p L₁) (l₂ : Space p L₂) (d e : L₁ ⟶ L)
      (d₀₁ d₀₂ d₁₂ : L₂ ⟶ L₁),
      IsClosedPoint L₁ l₁ ∧ IsClosedPoint L₂ l₂ ∧ spaceMap p d l₁ = l ∧ spaceMap p e l₁ = l ∧
      spaceMap p d₀₂ l₂ = l₁ ∧ d ≫ c = e ≫ c ∧
      d₀₁ ≫ d = d₀₂ ≫ d ∧ d₀₁ ≫ e = d₁₂ ≫ d ∧ d₀₂ ≫ e = d₁₂ ≫ e ∧
      ∀ (M : Affine p) (m : Space p M), IsClosedPoint M m → ∀ q₁ q₂ : M ⟶ L, q₁ ≫ c = q₂ ≫ c →
        ∃ (N : Affine p) (a : N ⟶ M) (r₁ r₂ : N ⟶ L₁), Function.Surjective (spaceMap p a) ∧
          r₁ ≫ d = a ≫ q₁ ∧ r₂ ≫ d = a ≫ q₂ ∧ r₁ ≫ e = r₂ ≫ e := by
  obtain ⟨P, z, d, e, hz, hd, he, hde, h⟩ := exists_two_copies hl c hc hr
  obtain ⟨Q, w, a, s, t, hw, _, hs, h₀, h₁, h₂⟩ := h P z hz d e hde
  refine ⟨P, Q, z, w, d, e, a, s, t, hz, hw, hd, he, hs hd, hde, h₀.symm, h₁.symm, h₂, ?_⟩
  intro M m hm q r hqr
  obtain ⟨N, n, b, i, j, _, hb, _, hi, hj, hij⟩ := h M m hm q r hqr
  exact ⟨N, b, i, j, surjective_of_closed hm b hb, hi, hj, hij⟩

-- Let `L` be an algebraically closed valued field pair over `T` such that the image of the ring of
-- `T` in the field of `L` is an algebraically closed subfield. Two maps of a valued field pair to
-- `L` with the same composite to `T` pull back a lift to `L` of a section of the quotient over `T`
-- to the same section.
/-- If `L` and the image of `T` are algebraically closed, `q₁` and `q₂` pull `z` back equally. -/
theorem lift_eq_of_comp_eq (R : Relation p) {L T : Affine p} {l : Space p L}
    (hl : IsClosedPoint L l) (hL : HasRoots L.ring) (c : L ⟶ T)
    (hc : ∀ a : T.ring, c.hom a ≠ 0 → ∃ b, c.hom (a * b) = 1)
    (hr : ∀ q : Polynomial T.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, c.hom (q.eval a) = 0)
    (s : affineSheaf p T ⟶ Relation.quotient p R) (z : affineSheaf p L ⟶ R.X.sheaf)
    (hz : z ≫ quotientAtlas p R = affineMap p c ≫ s)
    {M : Affine p} {m : Space p M} (hm : IsClosedPoint M m) (q₁ q₂ : M ⟶ L)
    (hq : q₁ ≫ c = q₂ ≫ c) : affineMap p q₁ ≫ z = affineMap p q₂ ≫ z := by
  obtain ⟨L₁, L₂, l₁, l₂, d, e, d₀₁, d₀₂, d₁₂, hl₁, hl₂, hd, he, hd₂, hde, h₀, h₁, h₂, hM⟩ :=
    exists_generic_copies hl c hc hr
  have key (w : affineSheaf p L ⟶ R.X.sheaf)
      (hw : w ≫ quotientAtlas p R = affineMap p c ≫ s) :
      ∃ y : affineSheaf p L ⟶ R.X.sheaf, affineMap p e ≫ y = affineMap p d ≫ w ∧
        y ≫ quotientAtlas p R = affineMap p c ≫ s := by
    obtain ⟨y, hy, hy'⟩ := exists_lift_of_closed R hl₁ hl hL e he w (affineMap p d ≫ w) (by
      rw [Category.assoc, hw, ← Category.assoc, ← affineMap_comp, hde, affineMap_comp,
        Category.assoc])
    exact ⟨y, hy, hy'.trans hw⟩
  obtain ⟨y, hy, hy'⟩ := key z hz
  obtain ⟨y₂, hy₂, -⟩ := key y hy'
  have h (w w' : affineSheaf p L ⟶ R.X.sheaf) (h : affineMap p e ≫ w' = affineMap p d ≫ w)
      {k : L₂ ⟶ L₁} : affineMap p (k ≫ e) ≫ w' = affineMap p (k ≫ d) ≫ w := by
    rw [affineMap_comp, affineMap_comp, Category.assoc, Category.assoc, h]
  have hyy : y = y₂ := by
    refine cancel_of_surjective (surjective_of_closed (m := l₂) hl (d₀₂ ≫ e) ?_) ?_
    · exact (congrArg (spaceMap p e) hd₂).trans he
    · rw [h z y hy, ← h₀, ← h z y hy, h₁, ← h y y₂ hy₂, h₂]
  have hzy : z = y := by
    refine cancel_of_surjective (surjective_of_closed hl d hd) ?_
    rw [← hy, ← hy₂, ← hyy]
  have hz' : affineMap p e ≫ z = affineMap p d ≫ z := by
    conv_lhs => rw [hzy]
    exact hy
  obtain ⟨N, a, r₁, r₂, ha, e₁, e₂, e₃⟩ := hM M m hm q₁ q₂ hq
  refine cancel_of_surjective ha ?_
  have step (r : N ⟶ L₁) : affineMap p (r ≫ d) ≫ z = affineMap p (r ≫ e) ≫ z := by
    rw [affineMap_comp, affineMap_comp, Category.assoc, Category.assoc, hz']
  rw [← Category.assoc, ← Category.assoc, ← affineMap_comp, ← affineMap_comp, ← e₁, ← e₂, step,
    step, e₃]

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
