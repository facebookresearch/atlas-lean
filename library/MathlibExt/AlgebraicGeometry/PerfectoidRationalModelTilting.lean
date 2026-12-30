/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidRationalTilting
public import MathlibExt.AlgebraicGeometry.PerfectoidSharpApproximation
public import MathlibExt.AlgebraicGeometry.PerfectoidTestUntilt

/-!
# The tilt of a rational localization is a rational localization

For an affine untilt `P` and a rational localization of `P`, whose numerators and denominator need
not be sharps, the tilt of the localization is a rational localization of the tilt of `P`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidRationalModelTilting.Internal

open CategoryTheory TopologicalSpace Topology
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open IntegralTiltModels AffineUntiltingGeometry PerfectoidIntegralTilt.Internal
open PerfectoidUntiltModel.Internal PerfectoidUntiltingMaps.Internal PerfectoidRationalTilting
open PerfectoidSharpApproximation.Internal PerfectoidTestUntilt.Internal AffineAdicSpectra

variable {p : ℕ} [hp : Fact p.Prime]

/-- Points of the spectrum of a tilt are determined by comparisons of integral elements. -/
private theorem tiltPoint_ext {X : AffineUntilting p} {w w' : X.tilt.pair.toHuberPair.Space}
    (h : ∀ a b : IntegralRing p X.pair,
      w.1.relation.vle (TiltModel.integralMap p X.pair X.tilt a)
        (TiltModel.integralMap p X.pair X.tilt b) ↔
      w'.1.relation.vle (TiltModel.integralMap p X.pair X.tilt a)
        (TiltModel.integralMap p X.pair X.tilt b)) : w = w' := by
  apply Subtype.ext
  apply Spectrum.ext
  apply ValuativeRel.ext
  funext x y
  obtain ⟨n, a, ha⟩ := exists_integralMap_eq X.tilt x
  obtain ⟨m, b, hb⟩ := exists_integralMap_eq X.tilt y
  set ρ := TiltModel.integralMap p X.pair X.tilt (rootElement p X.pair) with hρ
  have hu : IsUnit (ρ ^ (n + m)) := (isUnit_integralMap_rootElement X.tilt).pow _
  have hx : x * ρ ^ (n + m) =
      TiltModel.integralMap p X.pair X.tilt (rootElement p X.pair ^ m * a) := by
    rw [map_mul, map_pow, ← ha, ← hρ, pow_add]; ring
  have hy : y * ρ ^ (n + m) =
      TiltModel.integralMap p X.pair X.tilt (rootElement p X.pair ^ n * b) := by
    rw [map_mul, map_pow, ← hb, ← hρ, pow_add]; ring
  have key : ∀ v : X.tilt.pair.toHuberPair.Space, v.1.relation.vle x y ↔
      v.1.relation.vle (x * ρ ^ (n + m)) (y * ρ ^ (n + m)) := by
    intro v
    refine ⟨fun h ↦ v.1.relation.mul_vle_mul_left h _, fun h ↦ v.1.relation.vle_mul_cancel ?_ h⟩
    exact HuberPair.isUnit_iff_forall_not_vle_zero.mp hu v
  apply propext
  rw [key w, key w', hx, hy]
  exact h _ _

/-- The tilting homeomorphisms are natural. -/
theorem homeomorph_spa {X Y : AffineUntilting p} (q : Y ⟶ X) (v : Y.pair.toHuberPair.Space) :
    X.points.homeomorph (q.original.spa v) = q.tilted.spa (Y.points.homeomorph v) := by
  apply tiltPoint_ext
  intro a b
  rw [X.points.comparison]
  change v.1.relation.vle (q.original.hom (sharp p X.pair a)) (q.original.hom (sharp p X.pair b)) ↔
    (Y.points.homeomorph v).1.relation.vle (q.tilted.hom _) (q.tilted.hom _)
  rw [(q.sharp a).1, (q.sharp b).1, Y.points.comparison, (q.sharp a).2, (q.sharp b).2]

/-- An element `s` is a unit whose inverse multiplies `T` into the plus subring exactly when, at
every point of the adic spectrum, `s` does not vanish and bounds every element of `T`. -/
private theorem exists_unit_fractions_iff {C : HuberPair} (T : Set C.ring) (s : C.ring) :
    (∃ u : C.ringˣ, (u : C.ring) = s ∧ ∀ t ∈ T, t * ((u⁻¹ : C.ringˣ) : C.ring) ∈ C.plus) ↔
      ∀ w : C.Space, ¬ w.1.relation.vle s 0 ∧ ∀ t ∈ T, w.1.relation.vle t s := by
  constructor
  · rintro ⟨u, rfl, hT⟩ w
    refine ⟨HuberPair.isUnit_iff_forall_not_vle_zero.mp u.isUnit w, fun t ht ↦ ?_⟩
    have := w.1.relation.mul_vle_mul_left (w.2.2 _ (hT t ht)) (u : C.ring)
    rwa [Units.inv_mul_cancel_right, one_mul] at this
  · intro h
    obtain ⟨u, rfl⟩ := HuberPair.isUnit_iff_forall_not_vle_zero.mpr fun w ↦ (h w).1
    refine ⟨u, rfl, fun t ht ↦ HuberPair.mem_plus_iff_forall_vle_one.mpr fun w ↦ ?_⟩
    have := w.1.relation.mul_vle_mul_left ((h w).2 t ht) ((u⁻¹ : C.ringˣ) : C.ring)
    rwa [Units.mul_inv] at this

/-- The rational subset with given numerators and denominator. -/
private def rationalSubset (C : HuberPair) (T : Set C.ring) (s : C.ring) : Set C.Space :=
  {v | ¬ v.1.relation.vle s 0 ∧ ∀ t ∈ T, v.1.relation.vle t s}

private theorem isOpen_rationalSubset (C : HuberPair) (T : Finset C.ring) (s : C.ring) :
    IsOpen (rationalSubset C (T : Set C.ring) s) := by
  have h : rationalSubset C (T : Set C.ring) s =
      (Subtype.val ⁻¹' basicOpen 0 s) ∩ ⋂ t ∈ T, (Subtype.val ⁻¹' basicOpen t s) := by
    ext v
    simp only [rationalSubset, basicOpen, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨@ValuativeRel.zero_vle _ _ v.1.relation s, h1⟩, fun t ht ↦ ⟨h2 t ht, h1⟩⟩
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, fun t ht ↦ (h2 t ht).1⟩
  rw [h]
  have hb : ∀ a : C.ring, IsOpen (Subtype.val ⁻¹' basicOpen a s : Set C.Space) := fun a ↦ by
    have : IsOpen (basicOpen a s) := isOpen_generateFrom_of_mem ⟨a, s, rfl⟩
    exact this.preimage continuous_subtype_val
  exact (hb 0).inter (isOpen_biInter_finset fun t _ ↦ hb t)

private theorem originalFractions_iff {P : HuberPair} (T : Finset P.ring) (s : P.ring)
    {C : HuberPair} (f : RingMap P C) : OriginalFractions P T s f ↔
      ∀ w : C.Space, f.spa w ∈ rationalSubset P (T : Set P.ring) s := by
  have h := exists_unit_fractions_iff (C := C) (f.hom '' (T : Set P.ring)) (f.hom s)
  constructor
  · rintro ⟨u, hu, hT⟩ w
    have := h.mp ⟨u, hu, by rintro _ ⟨t, ht, rfl⟩; exact hT t ht⟩ w
    refine ⟨?_, fun t ht ↦ this.2 _ ⟨t, ht, rfl⟩⟩
    change ¬ w.1.relation.vle (f.hom s) (f.hom 0)
    rw [map_zero]
    exact this.1
  · intro hw
    obtain ⟨u, hu, hT⟩ := h.mpr fun w ↦ by
      refine ⟨?_, ?_⟩
      · have := (hw w).1
        change ¬ w.1.relation.vle (f.hom s) (f.hom 0) at this
        rwa [map_zero] at this
      · rintro _ ⟨t, ht, rfl⟩
        exact (hw w).2 t ht
    exact ⟨u, hu, fun t ht ↦ hT _ ⟨t, ht, rfl⟩⟩

/-- A rational subset with finitely many numerators, which generate an open ideal, is also defined
by finitely many numerators, one of them a unit, and a denominator which are all sharps of elements
of the integral tilt. -/
private theorem exists_sharp_rationalSubset {P : AffineUntilting p} (T : Finset P.pair.ring)
    (s : P.pair.ring) (hT : IsOpen (Ideal.span (T : Set P.pair.ring) : Set P.pair.ring)) :
    ∃ (T' : Finset (IntegralRing p P.pair)) (s' : IntegralRing p P.pair),
      (∃ t ∈ T', IsUnit (sharp p P.pair t)) ∧
      rationalSubset P.pair.toHuberPair (T : Set P.pair.ring) s =
        rationalSubset P.pair.toHuberPair (sharp p P.pair '' (T' : Set (IntegralRing p P.pair)))
          (sharp p P.pair s') := by
  classical
  obtain ⟨F⟩ := nonempty_frame P
  set π := sharp p P.pair F.ϖ with hπ
  obtain ⟨u, hu⟩ := F.isUniformizer.isUnit
  have hn := F.isUniformizer.nilpotent
  -- a power of the uniformizer is a combination of the numerators
  obtain ⟨n, hn1⟩ : ∃ n, π ^ n * 1 ∈ (Ideal.span (T : Set P.pair.ring) : Set P.pair.ring) :=
    HuberPair.exists_pow_mul_mem_nhds hn 1 (hT.mem_nhds (Ideal.zero_mem _))
  rw [mul_one, SetLike.mem_coe, Submodule.mem_span_finset] at hn1
  obtain ⟨a, -, ha⟩ := hn1
  -- common denominators
  choose K hK using fun x : P.pair.ring ↦
    HuberPair.exists_pow_mul_mem_plus (C := P.pair.toHuberPair) hn x
  have hπmem : π ∈ P.pair.plus := HuberPair.mem_plus_of_isTopologicallyNilpotent hn
  have hK' : ∀ (x : P.pair.ring) (m : ℕ), K x ≤ m → π ^ m * x ∈ P.pair.plus := by
    intro x m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, pow_add, mul_assoc]
    exact mul_mem (pow_mem hπmem j) (hK x)
  let N₁ := (insert s T).sup K
  let N₂ := T.sup fun t ↦ K (a t)
  let N := N₁ + (N₂ + n)
  have hN₁ : ∀ x ∈ insert s T, π ^ N₁ * x ∈ P.pair.powerbounded := fun x hx ↦
    P.pair.plus_bound (hK' x N₁ (Finset.le_sup hx))
  have hN₂ : ∀ t ∈ T, π ^ N₂ * a t ∈ P.pair.plus := fun t ht ↦
    hK' _ N₂ (Finset.le_sup (f := fun t ↦ K (a t)) ht)
  -- approximations of the scaled elements
  have happ : ∀ x : P.pair.ring, ∃ g : IntegralRing p P.pair, x ∈ insert s T →
      ∀ v : P.pair.toHuberPair.Space,
        value v (π ^ N₁ * x - sharp p P.pair g) < value v (π ^ N₁ * x) ∨
          (value v (π ^ N₁ * x) ≤ value v π ^ (N + 1) ∧
            value v (sharp p P.pair g) ≤ value v π ^ (N + 1)) := by
    intro x
    by_cases hx : x ∈ insert s T
    · obtain ⟨g, hg⟩ := exists_sharp_approximation F ⟨_, hN₁ x hx⟩ (N + 1)
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose g hg using happ
  have hs : s ∈ insert s T := Finset.mem_insert_self _ _
  have ht' : ∀ t ∈ T, t ∈ insert s T := fun t ht ↦ Finset.mem_insert_of_mem ht
  refine ⟨insert (F.ϖ ^ N) (T.image g), g s, ⟨F.ϖ ^ N, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
  · rw [sharp_pow]
    exact F.isUniformizer.isUnit.pow N
  ext v
  have hπ0 : 0 < value v π := zero_lt_iff.mpr (value_sharp_ϖ_ne_zero F v)
  have hπ1 : value v π < 1 := value_sharp_ϖ_lt_one F v
  have hlt : value v π ^ (N + 1) < value v π ^ N :=
    pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 N.lt_succ_self
  -- comparison of an element with its approximation
  have hcomp : ∀ x ∈ insert s T, value v (sharp p P.pair (g x)) = value v (π ^ N₁ * x) ∨
      (value v (π ^ N₁ * x) ≤ value v π ^ (N + 1) ∧
        value v (sharp p P.pair (g x)) ≤ value v π ^ (N + 1)) := by
    intro x hx
    rcases hg x hx v with h | h
    · left
      rw [Valuation.map_sub_swap] at h
      exact Valuation.map_eq_of_sub_lt _ h
    · exact .inr h
  have hvle : ∀ x y : P.pair.ring, v.1.relation.vle x y ↔ value v x ≤ value v y :=
    let := v.1.relation
    fun _ _ ↦ (value v).vle_iff_le
  have hscale : ∀ x y : P.pair.ring, v.1.relation.vle x y ↔
      value v (π ^ N₁ * x) ≤ value v (π ^ N₁ * y) := by
    intro x y
    rw [map_mul, map_mul, mul_le_mul_iff_right₀ (by rw [map_pow]; exact pow_pos hπ0 _), hvle]
  have hset : v ∈ rationalSubset P.pair.toHuberPair
      (sharp p P.pair '' ((insert (F.ϖ ^ N) (T.image g) : Finset _) :
        Set (IntegralRing p P.pair))) (sharp p P.pair (g s)) ↔
      value v π ^ N ≤ value v (sharp p P.pair (g s)) ∧
        ∀ t ∈ T, value v (sharp p P.pair (g t)) ≤ value v (sharp p P.pair (g s)) := by
    constructor
    · rintro ⟨-, h⟩
      constructor
      · have := h _ ⟨F.ϖ ^ N, by simp, rfl⟩
        rwa [hvle, sharp_pow, map_pow] at this
      · intro t ht
        have := h _ ⟨g t, by simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image, Finset.mem_coe]; exact .inr ⟨t, ht, rfl⟩, rfl⟩
        rwa [hvle] at this
    · rintro ⟨h1, h2⟩
      constructor
      · rw [hvle, map_zero, not_le]
        exact (pow_pos hπ0 N).trans_le h1
      · rintro _ ⟨t, ht, rfl⟩
        rw [hvle]
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image, Finset.mem_coe] at ht
        rcases ht with rfl | ⟨t, ht, rfl⟩
        · rwa [sharp_pow, map_pow]
        · exact h2 t ht
  rw [hset]
  constructor
  · rintro ⟨h1, h2⟩
    -- the denominator is bounded below on the rational subset
    have hlow : value v π ^ N ≤ value v (π ^ N₁ * s) := by
      have h3 : value v (π ^ (N₂ + n)) ≤ value v s := by
        have h4 : π ^ (N₂ + n) = ∑ t ∈ T, (π ^ N₂ * a t) * t := by
          rw [pow_add, ← ha, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [smul_eq_mul, mul_assoc]
        rw [h4]
        refine Valuation.map_sum_le _ fun t ht ↦ ?_
        rw [map_mul]
        calc value v (π ^ N₂ * a t) * value v t ≤ 1 * value v s :=
              mul_le_mul' (value_le_one_of_mem_plus v (hN₂ t ht)) ((hvle _ _).mp (h2 t ht))
          _ = value v s := one_mul _
      rw [map_mul, ← map_pow]
      change value v (π ^ (N₁ + (N₂ + n))) ≤ _
      rw [pow_add, map_mul]
      exact mul_le_mul' le_rfl h3
    have hgs : value v (sharp p P.pair (g s)) = value v (π ^ N₁ * s) := by
      rcases hcomp s hs with h | h
      · exact h
      · exact absurd (hlow.trans h.1) (not_le.mpr hlt)
    rw [hgs]
    refine ⟨hlow, fun t ht ↦ ?_⟩
    rcases hcomp t (ht' t ht) with h | h
    · rw [h]
      exact (hscale t s).mp (h2 t ht)
    · exact h.2.trans (hlt.le.trans hlow)
  · rintro ⟨h1, h2⟩
    have hgs : value v (sharp p P.pair (g s)) = value v (π ^ N₁ * s) := by
      rcases hcomp s hs with h | h
      · exact h
      · exact absurd (h1.trans h.2) (not_le.mpr hlt)
    rw [hgs] at h1 h2
    refine ⟨fun h0 ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hscale, mul_zero, map_zero, le_zero_iff] at h0
      rw [h0] at h1
      exact absurd (h1.trans_lt (pow_pos hπ0 N)) (lt_irrefl _)
    · rw [hscale]
      rcases hcomp t (ht' t ht) with h | h
      · rw [← h]
        exact h2 t ht
      · exact h.1.trans (hlt.le.trans h1)

private theorem mem_rationalSubset_homeomorph_iff {P : AffineUntilting p}
    (T : Set (IntegralRing p P.pair)) (s : IntegralRing p P.pair) (v : P.pair.toHuberPair.Space) :
    P.points.homeomorph v ∈ rationalSubset P.tilt.pair.toHuberPair
        (TiltModel.integralMap p P.pair P.tilt '' T) (TiltModel.integralMap p P.pair P.tilt s) ↔
      v ∈ rationalSubset P.pair.toHuberPair (sharp p P.pair '' T) (sharp p P.pair s) := by
  have h0 := P.points.comparison v s 0
  rw [map_zero, sharp_zero] at h0
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h ↦ h1 (h0.mpr h), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (P.points.comparison v t s).mp (h2 _ ⟨t, ht, rfl⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun h ↦ h1 (h0.mp h), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (P.points.comparison v t s).mpr (h2 _ ⟨t, ht, rfl⟩)

/-- The map on spectra of a rational localization is an open embedding onto the rational subset. -/
private theorem isOpenEmbedding_original {P : AffineUntilting p} (D : OriginalRationalModel p P) :
    IsOpenEmbedding D.map.original.spa ∧ Set.range D.map.original.spa =
      rationalSubset P.pair.toHuberPair (D.numerators : Set P.pair.ring) D.denominator := by
  have h : D.map.original.spa = Subtype.val ∘ D.point := by
    funext v
    exact (D.point_normalized v).symm
  have hopen : IsOpen {v : P.pair.toHuberPair.Space | ¬ v.1.relation.vle D.denominator 0 ∧
      ∀ a ∈ D.numerators, v.1.relation.vle a D.denominator} :=
    isOpen_rationalSubset P.pair.toHuberPair D.numerators D.denominator
  constructor
  · rw [h]
    exact hopen.isOpenEmbedding_subtypeVal.comp D.point.isOpenEmbedding
  · rw [h, D.point.surjective.range_comp, Subtype.range_coe]
    rfl

/-- The tilt of `D` has the defining properties of a rational localization of the tilt of `P`. -/
theorem exists_tilt_data {P : AffineUntilting p} (D : OriginalRationalModel p P) :
    ∃ (T : Finset P.tilt.pair.ring) (s : P.tilt.pair.ring),
      IsOpen (Ideal.span (T : Set P.tilt.pair.ring) : Set P.tilt.pair.ring) ∧
      PerfectoidLocalModels.FractionCondition p T s D.affine.tilt.pair.toHuberPair D.map.tilted ∧
      (∀ (C : HuberPair) (f : RingMap P.tilt.pair.toHuberPair C),
        PerfectoidLocalModels.FractionCondition p T s C f →
        ∃! g : RingMap D.affine.tilt.pair.toHuberPair C, g.hom.comp D.map.tilted.hom = f.hom) ∧
      IsOpenEmbedding D.map.tilted.spa ∧
      Set.range D.map.tilted.spa = PerfectoidLocalModels.rationalSet p P.tilt.pair T s := by
  classical
  obtain ⟨T, s, ⟨t₀, ht₀, hu⟩, hset⟩ :=
    exists_sharp_rationalSubset D.numerators D.denominator D.open_ideal
  obtain ⟨hemb, hrange⟩ := isOpenEmbedding_original D
  let j := TiltModel.integralMap p P.pair P.tilt
  have hcoe : ((T.image j : Finset P.tilt.pair.ring) : Set P.tilt.pair.ring) =
      j '' (T : Set (IntegralRing p P.pair)) := Finset.coe_image
  -- the map on spectra of the tilted localization
  have hspa : D.map.tilted.spa =
      P.points.homeomorph ∘ D.map.original.spa ∘ D.affine.points.homeomorph.symm := by
    funext w
    obtain ⟨v, rfl⟩ := D.affine.points.homeomorph.surjective w
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (homeomorph_spa D.map v).symm
  have hemb' : IsOpenEmbedding D.map.tilted.spa := by
    rw [hspa]
    exact P.points.homeomorph.isOpenEmbedding.comp
      (hemb.comp D.affine.points.homeomorph.symm.isOpenEmbedding)
  have hrange' : Set.range D.map.tilted.spa =
      rationalSubset P.tilt.pair.toHuberPair ((T.image j : Finset _) : Set P.tilt.pair.ring)
        (j s) := by
    rw [hspa, Set.range_comp, Function.Surjective.range_comp
      D.affine.points.homeomorph.symm.surjective, hrange, hset, hcoe]
    ext w
    obtain ⟨v, rfl⟩ := P.points.homeomorph.surjective w
    rw [P.points.homeomorph.injective.mem_set_image]
    exact (mem_rationalSubset_homeomorph_iff _ _ v).symm
  refine ⟨T.image j, j s, ?_, ?_, ?_, hemb', hrange'⟩
  · have h1 : Ideal.span ((T.image j : Finset _) : Set P.tilt.pair.ring) = ⊤ := by
      refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ?_) (isUnit_integralMap P.tilt hu)
      exact Finset.mem_image_of_mem j ht₀
    rw [h1]
    exact isOpen_univ
  · refine (originalFractions_iff (P := P.tilt.pair.toHuberPair) (T.image j) (j s)
      (C := D.affine.tilt.pair.toHuberPair) D.map.tilted).mpr fun w ↦ ?_
    rw [← hrange']
    exact ⟨w, rfl⟩
  · intro C f hf
    obtain ⟨U⟩ := nonempty_testUntilt P C f
    have h1 : OriginalFractions P.pair.toHuberPair D.numerators D.denominator U.map := by
      obtain ⟨u, hu, hT⟩ := U.fractions T s (by
        obtain ⟨u, hu, hT⟩ := hf
        exact ⟨u, hu, fun t ht ↦ hT _ (Finset.mem_image_of_mem j ht)⟩)
      rw [originalFractions_iff, hset]
      intro w
      have h2 := (exists_unit_fractions_iff (C := U.D) (U.map.hom '' (sharp p P.pair ''
        (T : Set (IntegralRing p P.pair)))) (U.map.hom (sharp p P.pair s))).mp
          ⟨u, hu, by rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact hT t ht⟩ w
      refine ⟨?_, ?_⟩
      · change ¬ w.1.relation.vle (U.map.hom _) (U.map.hom 0)
        rw [map_zero]
        exact h2.1
      · rintro _ ⟨t, ht, rfl⟩
        exact h2.2 _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨k, hk, hk'⟩ := D.universal U.D U.map h1
    obtain ⟨g, hg, hgk⟩ := U.exists_tilt D.map k hk
    refine ⟨g, hg, fun g' hg' ↦ ?_⟩
    obtain ⟨k', hk1, hk2⟩ := U.exists_untilt D.map g' hg'
    rw [hk' k' hk1] at hk2
    exact U.tilt_unique hk2 hgk

/-- The tilt of a rational localization, as a rational localization of the tilt. -/
def tiltRationalModel {P : AffineUntilting p} (D : OriginalRationalModel p P) :
    PerfectoidLocalModels.RationalModel p P.tilt.pair where
  numerators := (exists_tilt_data D).choose
  denominator := (exists_tilt_data D).choose_spec.choose
  open_ideal := (exists_tilt_data D).choose_spec.choose_spec.1
  affine := D.affine.tilt.pair
  map := D.map.tilted
  fractions := (exists_tilt_data D).choose_spec.choose_spec.2.1
  universal := (exists_tilt_data D).choose_spec.choose_spec.2.2.1
  embedding := (exists_tilt_data D).choose_spec.choose_spec.2.2.2.1
  range := (exists_tilt_data D).choose_spec.choose_spec.2.2.2.2

/-- If `v` is in the image of the localization `D`, its tilt is in the image of the tilt of `D`. -/
theorem mem_range_tiltRationalModel {P : AffineUntilting p} (D : OriginalRationalModel p P)
    {v : P.pair.toHuberPair.Space} (hv : v ∈ Set.range D.map.original.spa) :
    P.points.homeomorph v ∈ Set.range (tiltRationalModel D).map.spa := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨D.affine.points.homeomorph w, (homeomorph_spa D.map w).symm⟩

end MathlibExt.AlgebraicGeometry.PerfectoidRationalModelTilting.Internal
