/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral

/-!
# Rational localizations of affine perfectoids

Every nonempty rational subset `{v | v(t) ≤ v(s) ≠ 0 for t ∈ T}` of the adic spectrum of an affine
perfectoid of characteristic `p`, where `T` generates an open ideal, has a rational model, which is
unique up to isomorphism. The fractions with denominator a power of `s` are dense in its ring.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open Topology TopologicalSpace
open MathlibExt.RingTheory.CompleteHuberPairModels
open AffinePerfectoidVSite AffineAdicSpectra

variable {p : ℕ} [Fact p.Prime]

private lemma perfectRing_away {A D : Type} [CommRing A] [CommRing D] [Algebra A D] (s : A)
    [IsLocalization.Away s D] [CharP A p] [PerfectRing A p] [CharP D p] (hA : IsReduced A) :
    PerfectRing D p := by
  have : IsReduced D := isReduced_localizationPreserves (.powers s) D hA
  refine PerfectRing.ofSurjective D p fun x ↦ ?_
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s x
  let r (a : A) : A := (frobeniusEquiv A p).symm a
  have hr (a : A) : r a ^ p = a := frobeniusEquiv_symm_pow_p A p a
  have hs := IsLocalization.Away.mul_invSelf (S := D) s
  refine ⟨algebraMap A D (r (a * s ^ (n * (p - 1)))) * IsLocalization.Away.invSelf s ^ n, ?_⟩
  have e : n + n * (p - 1) = n * p := by
    rw [Nat.mul_sub_one, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right n (Fact.out : p.Prime).pos)]
  rw [frobenius_def, mul_pow, ← map_pow, hr, map_mul, ← h, map_pow, mul_assoc x, ← pow_add, e,
    ← pow_mul, mul_assoc, ← mul_pow, hs, one_pow, mul_one]

private lemma isEmbedding_comap_of_isLocalization {A D : Type} [CommRing A] [CommRing D]
    [Algebra A D] (M : Submonoid A) [IsLocalization M D] :
    IsEmbedding (comap (algebraMap A D)) := by
  refine IsInducing.isEmbedding ⟨le_antisymm
    (continuous_iff_le_induced.1 (continuous_comap _)) (le_generateFrom ?_)⟩
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, n⟩, hb⟩ := IsLocalization.surj M y
  refine ⟨basicOpen (a * n) (b * m), isOpen_generateFrom_of_mem ⟨_, _, rfl⟩, ?_⟩
  have hu : IsUnit (algebraMap A D (m * n)) := IsLocalization.map_units D (m * n)
  rw [comap_basicOpen]
  have hx : algebraMap A D (a * n) = x * algebraMap A D (m * n) := by
    rw [map_mul, ← ha, map_mul, mul_assoc]
  have hy : algebraMap A D (b * m) = y * algebraMap A D (m * n) := by
    rw [map_mul, ← hb, map_mul, mul_assoc, mul_comm (algebraMap A D n)]
  ext v
  let _ := v.relation
  have hv (z w : D) : v.relation.vle (z * algebraMap A D (m * n)) (w * algebraMap A D (m * n)) ↔
      v.relation.vle z w := by
    refine ⟨fun h ↦ ?_, fun h ↦ v.relation.mul_vle_mul_left h _⟩
    have := v.relation.mul_vle_mul_left h (↑hu.unit⁻¹ : D)
    rwa [mul_assoc, mul_assoc, hu.mul_val_inv, mul_one, mul_one] at this
  have h₀ := hv y 0
  rw [zero_mul] at h₀
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [hx, hy, hv, h₀]

/-- A map satisfying the fraction condition sends every point into the rational subset. -/
public theorem FractionCondition.spa_mem {P : Affine p} {T : Finset P.ring} {s : P.ring}
    {C : HuberPair} {f : RingMap P.toHuberPair C} (hf : FractionCondition p T s C f) (w : C.Space) :
    f.spa w ∈ rationalSet p P T s := by
  obtain ⟨u, hu, hf⟩ := hf
  refine ⟨?_, fun t ht ↦ ?_⟩
  · change ¬w.1.relation.vle (f.hom s) (f.hom 0)
    rw [map_zero]
    exact (HuberPair.isUnit_iff _ _).1 (hu ▸ u.isUnit) w
  · change w.1.relation.vle (f.hom t) (f.hom s)
    have := w.1.relation.mul_vle_mul_left (w.2.2 _ (hf t ht)) (u : C.ring)
    rwa [one_mul, mul_assoc, Units.inv_mul, mul_one, hu] at this

/-- An affine perfectoid of characteristic `p` has a point. -/
public theorem nonempty_space (Q : Affine p) : Nonempty (Space p Q) :=
  have := CharP.nontrivial_of_char_ne_one (R := Q.ring) (Fact.out : p.Prime).ne_one
  Q.toHuberPair.nonempty_space

open CategoryTheory in
/-- A pair with the universal property of a rational subset is isomorphic to its rational model. -/
public theorem RationalModel.exists_iso {P M : Affine p} (D : RationalModel p P) {m : M ⟶ P}
    (hf : FractionCondition p D.numerators D.denominator M.toHuberPair m)
    (hu : ∀ (C : HuberPair) (f : RingMap P.toHuberPair C),
      FractionCondition p D.numerators D.denominator C f →
      ∃! g : RingMap M.toHuberPair C, g.hom.comp m.hom = f.hom) :
    ∃ i : M ≅ D.affine, i.hom ≫ D.map = m := by
  obtain ⟨a, ha, -⟩ := D.universal _ m hf
  obtain ⟨b, hb, -⟩ := hu _ D.map D.fractions
  let α : M ⟶ D.affine := a
  let β : D.affine ⟶ M := b
  refine ⟨⟨α, β, (hu _ m hf).unique (y₁ := α ≫ β) (y₂ := 𝟙 M) ?_ (RingHom.id_comp _),
    (D.universal _ D.map D.fractions).unique (y₁ := β ≫ α) (y₂ := 𝟙 D.affine) ?_
      (RingHom.id_comp _)⟩, RingMap.ext _ _ ha⟩
  · refine (RingHom.comp_assoc _ _ _).trans ?_
    rw [show β.hom.comp m.hom = _ from hb]
    exact ha
  · refine (RingHom.comp_assoc _ _ _).trans ?_
    rw [show α.hom.comp D.map.hom = _ from ha]
    exact hb

section

variable (P : HuberPair) (T : Finset P.ring) (s : P.ring)

private abbrev Loc := Localization.Away s

private def base : Subring (Loc P s) := Subring.closure
  (algebraMap P.ring (Loc P s) '' P.plus ∪
    (fun t ↦ algebraMap P.ring (Loc P s) t * IsLocalization.Away.invSelf s) '' T)

private lemma algebraMap_mem_base {a : P.ring} (ha : a ∈ P.plus) :
    algebraMap P.ring (Loc P s) a ∈ base P T s :=
  Subring.subset_closure (.inl ⟨a, ha, rfl⟩)

private lemma fraction_mem_base {t : P.ring} (ht : t ∈ T) :
    algebraMap P.ring (Loc P s) t * IsLocalization.Away.invSelf s ∈ base P T s :=
  Subring.subset_closure (.inr ⟨t, ht, rfl⟩)

private lemma parameter_mem_base :
    algebraMap P.ring (Loc P s) P.parameter ∈ base P T s :=
  algebraMap_mem_base P T s (P.mem_plus_of_isTopologicallyNilpotent P.parameter_nilpotent)

private lemma exists_pow_mul_mem (hT : IsOpen (Ideal.span (T : Set P.ring) : Set P.ring))
    (x : Loc P s) :
    ∃ n : ℕ, algebraMap P.ring (Loc P s) P.parameter ^ n * x ∈ base P T s := by
  let ι := algebraMap P.ring (Loc P s)
  have hu : ι P.parameter ∈ base P T s := parameter_mem_base P T s
  let B : Subring (Loc P s) :=
    { carrier := {x | ∃ n : ℕ, ι P.parameter ^ n * x ∈ base P T s}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨n, hn⟩ ↦ ⟨n, by simpa using hn⟩
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have e : ι P.parameter ^ (n + m) * (x + y) = ι P.parameter ^ m * (ι P.parameter ^ n * x) +
            ι P.parameter ^ n * (ι P.parameter ^ m * y) := by ring
        rw [e]
        exact add_mem (mul_mem (pow_mem hu _) hn) (mul_mem (pow_mem hu _) hm)
      mul_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        rw [pow_add, mul_mul_mul_comm]
        exact mul_mem hn hm }
  have hB (a : P.ring) : ι a ∈ B := by
    obtain ⟨n, hn⟩ := (P.eventually_pow_mul_mem P.parameter_nilpotent a).exists
    exact ⟨n, by rw [← map_pow, ← map_mul]; exact algebraMap_mem_base P T s hn⟩
  let I : Ideal P.ring :=
    { carrier := {a | ι a * IsLocalization.Away.invSelf s ∈ B}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change ι (a + b) * _ ∈ B
        rw [map_add, add_mul]
        exact add_mem ha hb
      smul_mem' := fun a b hb ↦ by
        change ι (a * b) * _ ∈ B
        rw [map_mul, mul_assoc]
        exact mul_mem (hB a) hb }
  have hI : Ideal.span (T : Set P.ring) ≤ I :=
    Ideal.span_le.2 fun t ht ↦ ⟨0, by simpa using fraction_mem_base P T s ht⟩
  have hs : IsLocalization.Away.invSelf s ∈ B := by
    have h : ι 1 * _ ∈ B := hI ((Ideal.eq_top_iff_one _).1 (P.eq_top_of_isOpen hT))
    simpa using h
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s x
  have e : x = ι a * IsLocalization.Away.invSelf s ^ n := by
    rw [← h, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  rw [e]
  exact mul_mem (hB a) (pow_mem hs n)

private def tateSubring (hT : IsOpen (Ideal.span (T : Set P.ring) : Set P.ring)) :
    TateSubring (Loc P s) :=
  .ofSubring (base P T s) (Units.map (algebraMap P.ring (Loc P s)).toMonoidHom P.parameter)
    (parameter_mem_base P T s) (exists_pow_mul_mem P T s hT)

private lemma algebraMap_mem (hT) {a : P.ring} (ha : a ∈ P.plus) :
    algebraMap P.ring (Loc P s) a ∈ (tateSubring P T s hT).plus :=
  TateSubring.le_plus_ofSubring _ _ (algebraMap_mem_base P T s ha)

private lemma fraction_mem (hT) {t : P.ring} (ht : t ∈ T) :
    algebraMap P.ring (Loc P s) t * IsLocalization.Away.invSelf s ∈ (tateSubring P T s hT).plus :=
  TateSubring.le_plus_ofSubring _ _ (fraction_mem_base P T s ht)

private lemma plus_le (hT) {U : Subring (Loc P s)} (hU : IsIntegrallyClosedIn U (Loc P s))
    (h₁ : ∀ a ∈ P.plus, algebraMap P.ring (Loc P s) a ∈ U)
    (h₂ : ∀ t ∈ T, algebraMap P.ring (Loc P s) t * IsLocalization.Away.invSelf s ∈ U) :
    (tateSubring P T s hT).plus ≤ U := by
  refine TateSubring.plus_ofSubring_le _ _ hU (Subring.closure_le.2 ?_)
  rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
  exacts [h₁ a ha, h₂ t ht]

private lemma exists_valuation (hT) {v : P.Space} (hs : ¬v.1.relation.vle s 0)
    (ht : ∀ t ∈ T, v.1.relation.vle t s) :
    ∃ w : ValuativeRel (Loc P s), comap (algebraMap P.ring (Loc P s)) ⟨w⟩ = v.1 ∧
      (∀ a ∈ (tateSubring P T s hT).plus, w.vle a 1) ∧
      ∀ b, ¬w.vle b 0 → ∃ n : ℕ, ¬w.vle b (algebraMap P.ring (Loc P s) P.parameter ^ n) := by
  let _ := v.1.relation
  let val := ValuativeRel.valuation P.ring
  have hval (a b : P.ring) : v.1.relation.vle a b ↔ val a ≤ val b := val.vle_iff_le
  let ι := algebraMap P.ring (Loc P s)
  have hs' : val s ≠ 0 := fun h ↦ hs ((hval _ _).2 (by rw [h, map_zero]))
  have hS : Submonoid.powers s ≤ val.supp.primeCompl := by
    rintro _ ⟨n, rfl⟩ h
    exact pow_ne_zero n hs' (by rw [← map_pow]; exact h)
  let vD := val.extendToLocalization hS (Loc P s)
  have hvD (a : P.ring) : vD (ι a) = val a := val.extendToLocalization_apply_map_apply hS _ a
  have hinv : vD (IsLocalization.Away.invSelf s) = (val s)⁻¹ := by
    have := congrArg vD (IsLocalization.Away.mul_invSelf (S := Loc P s) s)
    rw [map_mul, map_one, hvD] at this
    exact eq_inv_of_mul_eq_one_right this
  have hp : (tateSubring P T s hT).plus ≤ vD.integer := by
    refine plus_le P T s hT ?_ (fun a ha ↦ ?_) fun t h ↦ ?_
    · exact Subring.isIntegrallyClosedIn_iff.2 fun _ hx ↦
        (Valuation.integer.integers vD).mem_of_integral hx
    · change vD (ι a) ≤ 1
      rw [hvD, ← map_one val, ← hval]
      exact v.2.2 a ha
    · change vD (ι t * _) ≤ 1
      rw [map_mul, hvD, hinv]
      exact mul_inv_le_one_of_le₀ ((hval _ _).1 (ht t h)) zero_le
  refine ⟨ValuativeRel.ofValuation vD, ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · apply Spectrum.ext
    apply ValuativeRel.ext
    funext a b
    have h : vD (ι a) ≤ vD (ι b) ↔ v.1.relation.vle a b := by rw [hvD, hvD, hval]
    exact propext h
  · change vD a ≤ vD 1
    rw [map_one]
    exact hp ha
  · replace hb : vD b ≠ 0 := fun h ↦ hb (show vD b ≤ vD 0 by rw [h, map_zero])
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj s b
    have ha : ¬v.1.relation.vle a 0 := by
      intro ha
      rw [hval, map_zero, le_zero_iff, ← hvD, ← h, map_mul, map_pow, hvD] at ha
      exact mul_ne_zero hb (pow_ne_zero k hs') ha
    obtain ⟨n, hn⟩ := P.parameter_nilpotent.exists_pow_mem_of_mem_nhds
      ((v.2.1 a).mem_nhds ha)
    obtain ⟨m, hm⟩ := (P.eventually_pow_mul_mem P.parameter_nilpotent (s ^ k)).exists
    refine ⟨n + m, fun h' ↦ hn ?_⟩
    change vD b ≤ vD (ι P.parameter ^ (n + m)) at h'
    have hm' : val ((P.parameter : P.ring) ^ m * s ^ k) ≤ 1 := by
      rw [← map_one val, ← hval]
      exact v.2.2 _ hm
    rw [hval, ← hvD a, ← h, map_mul, map_pow, hvD]
    calc
      vD b * val s ^ k ≤ vD (ι P.parameter ^ (n + m)) * val s ^ k := by gcongr
      _ = val ((P.parameter : P.ring) ^ n) * val ((P.parameter : P.ring) ^ m * s ^ k) := by
        rw [← map_pow, hvD, pow_add, map_mul, map_mul, map_pow val s, mul_assoc]
      _ ≤ val ((P.parameter : P.ring) ^ n) := mul_le_of_le_one_right' hm'

end

section Model

variable (P : Affine p) (T : Finset P.ring) (s : P.ring)
  (hT : IsOpen (Ideal.span (T : Set P.ring) : Set P.ring))

private def locMap : RingMap P.toHuberPair (tateSubring P.toHuberPair T s hT).completion where
  hom := (tateSubring P.toHuberPair T s hT).toCompletion.comp
    (algebraMap P.ring (Loc P.toHuberPair s))
  continuous := HuberPair.continuous_of_map_plus _
    (fun _ ha ↦ (tateSubring P.toHuberPair T s hT).toCompletion_mem_plus.2
      (algebraMap_mem P.toHuberPair T s hT ha)) P.parameter
    ((tateSubring P.toHuberPair T s hT).parameter_completion ▸
      (tateSubring P.toHuberPair T s hT).completion.parameter_nilpotent)
  plus _ ha := (tateSubring P.toHuberPair T s hT).toCompletion_mem_plus.2
    (algebraMap_mem P.toHuberPair T s hT ha)

private lemma fractionCondition : FractionCondition p T s
    (tateSubring P.toHuberPair T s hT).completion (locMap P T s hT) := by
  let e : (Loc P.toHuberPair s)ˣ :=
    ⟨algebraMap P.ring _ s, IsLocalization.Away.invSelf s, IsLocalization.Away.mul_invSelf s,
      (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf s)⟩
  refine ⟨Units.map (tateSubring P.toHuberPair T s hT).toCompletion.toMonoidHom e, rfl,
    fun t ht ↦ ?_⟩
  have := (tateSubring P.toHuberPair T s hT).toCompletion_mem_plus.2
    (fraction_mem P.toHuberPair T s hT ht)
  rwa [map_mul] at this

private lemma isEmbedding_spa : IsEmbedding (locMap P T s hT).spa := by
  refine .of_comp (locMap P T s hT).continuous_spa continuous_subtype_val ?_
  exact (isEmbedding_comap_of_isLocalization (.powers s)).comp
    (tateSubring P.toHuberPair T s hT).isEmbedding_comap

private lemma range_spa : Set.range (locMap P T s hT).spa = rationalSet p P T s := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w, rfl⟩
    exact (fractionCondition P T s hT).spa_mem w
  · intro v hv
    obtain ⟨w, hw, h₁, h₂⟩ := exists_valuation P.toHuberPair T s hT hv.1 hv.2
    obtain ⟨z, hz⟩ := (tateSubring P.toHuberPair T s hT).exists_space w h₁ h₂
    refine ⟨z, Subtype.ext ?_⟩
    rw [← hw, ← hz]
    exact comap_comp _ _ _

private lemma isOpen_rationalSet : IsOpen (rationalSet p P T s) := by
  have h : rationalSet p P T s =
      Subtype.val ⁻¹' (basicOpen 0 s ∩ ⋂ t ∈ T, basicOpen t s) := by
    ext v
    let _ := v.1.relation
    rw [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter₂]
    exact ⟨fun h ↦ ⟨⟨ValuativeRel.zero_vle s, h.1⟩, fun t ht ↦ ⟨h.2 t ht, h.1⟩⟩,
      fun h ↦ ⟨h.1.2, fun t ht ↦ (h.2 t ht).1⟩⟩
  rw [h]
  refine IsOpen.preimage continuous_subtype_val ?_
  exact IsOpen.inter (isOpen_generateFrom_of_mem ⟨0, s, rfl⟩)
    (isOpen_biInter_finset fun t _ ↦ isOpen_generateFrom_of_mem ⟨t, s, rfl⟩)

private lemma isOpenEmbedding_spa : IsOpenEmbedding (locMap P T s hT).spa :=
  ⟨isEmbedding_spa P T s hT, by rw [range_spa]; exact isOpen_rationalSet P T s⟩

private lemma existsUnique_ringMap (C : HuberPair) (f : RingMap P.toHuberPair C)
    (hf : FractionCondition p T s C f) :
    ∃! g : RingMap (tateSubring P.toHuberPair T s hT).completion C,
      g.hom.comp (locMap P T s hT).hom = f.hom := by
  obtain ⟨u, hu, hf⟩ := hf
  let L := tateSubring P.toHuberPair T s hT
  have hs : IsUnit (f.hom s) := hu ▸ u.isUnit
  let g₀ : Loc P.toHuberPair s →+* C.ring := IsLocalization.Away.lift s hs
  have h₀ : g₀.comp (algebraMap P.ring _) = f.hom := IsLocalization.Away.lift_comp s hs
  have h₀' (a : P.ring) : g₀ (algebraMap P.ring _ a) = f.hom a := DFunLike.congr_fun h₀ a
  have hinv : (↑u⁻¹ : C.ring) = g₀ (IsLocalization.Away.invSelf s) := by
    have := congrArg g₀ (IsLocalization.Away.mul_invSelf (S := Loc P.toHuberPair s) s)
    rw [map_mul, map_one, h₀', ← hu] at this
    exact Units.inv_eq_of_mul_eq_one_right this
  have hp : L.plus ≤ C.plus.comap g₀ :=
    plus_le _ _ _ hT (Subring.isIntegrallyClosedIn_iff.2 fun _ ↦
      map_mem_of_isIntegral g₀ C.plus_integral fun _ h ↦ h)
      (fun a ha ↦ by
        change g₀ _ ∈ C.plus
        rw [h₀']
        exact f.plus a ha)
      (fun t ht ↦ by
        change g₀ (_ * _) ∈ C.plus
        rw [map_mul, h₀', ← hinv]
        exact hf t ht)
  obtain ⟨g, hg, hg'⟩ := L.existsUnique_ringMap C g₀ (fun x hx ↦ hp hx) (by
    change IsTopologicallyNilpotent (g₀ (algebraMap P.ring _ P.parameter))
    rw [h₀']
    exact P.parameter_nilpotent.map f.continuous)
  refine ⟨g, ?_, fun k hk ↦ hg' k (IsLocalization.ringHom_ext (.powers s) ?_)⟩
  · change g.hom.comp (L.toCompletion.comp (algebraMap P.ring _)) = f.hom
    rw [← RingHom.comp_assoc, hg, h₀]
  · rw [h₀]
    exact hk

end Model

private lemma exists_rationalModel_denseRange (P : Affine p) (T : Finset P.ring) (s : P.ring)
    (hT : IsOpen (Ideal.span (T : Set P.ring) : Set P.ring))
    (hne : (rationalSet p P T s).Nonempty) :
    ∃ D : RationalModel p P, D.numerators = T ∧ D.denominator = s ∧
      ∃ u : D.affine.ringˣ, (u : D.affine.ring) = D.map.hom D.denominator ∧
        DenseRange fun q : P.ring × ℕ ↦ D.map.hom q.1 * (↑u⁻¹ : D.affine.ring) ^ q.2 := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw, h₁, -⟩ := exists_valuation P.toHuberPair T s hT hv.1 hv.2
  let L := tateSubring P.toHuberPair T s hT
  have hL : (↑L.unit⁻¹ : Loc P.toHuberPair s) ∉ L.plus := by
    intro h
    refine P.parameter_vlt_one v ?_
    rw [← hw]
    change w.vle (algebraMap _ _ 1) L.unit
    have := w.mul_vle_mul_left (h₁ _ h) (L.unit : Loc P.toHuberPair s)
    rwa [Units.inv_mul, one_mul, ← map_one (algebraMap P.ring _)] at this
  have : Nontrivial (Loc P.toHuberPair s) :=
    ⟨0, 1, fun h ↦ w.not_vle_one_zero (h ▸ (w.vle_total 0 0).elim id id)⟩
  have : CharP (Loc P.toHuberPair s) p := ringChar.of_eq
    (CharP.ringChar_of_prime_eq_zero Fact.out (by
      rw [← map_natCast (algebraMap P.ring _), CharP.cast_eq_zero, map_zero]))
  have := P.perfectRing
  have := perfectRing_away (p := p) (D := Loc P.toHuberPair s) s P.isReduced
  let e : (Loc P.toHuberPair s)ˣ :=
    ⟨algebraMap P.ring _ s, IsLocalization.Away.invSelf s, IsLocalization.Away.mul_invSelf s,
      (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf s)⟩
  refine ⟨{
    numerators := T
    denominator := s
    open_ideal := hT
    affine := L.perfectoid hL p
    map := locMap P T s hT
    fractions := fractionCondition P T s hT
    universal := existsUnique_ringMap P T s hT
    embedding := isOpenEmbedding_spa P T s hT
    range := range_spa P T s hT }, rfl, rfl, Units.map L.toCompletion.toMonoidHom e, rfl, ?_⟩
  refine L.denseRange_toCompletion.mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s x
  refine ⟨(a, n), ?_⟩
  change L.toCompletion (algebraMap P.ring _ a) *
    L.toCompletion (IsLocalization.Away.invSelf s) ^ n = L.toCompletion x
  rw [← map_pow, ← map_mul, ← h, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow,
    mul_one]

/-- Every nonempty rational subset of an affine perfectoid has a rational model. -/
public theorem exists_rationalModel (P : Affine p) (T : Finset P.ring) (s : P.ring)
    (hT : IsOpen (Ideal.span (T : Set P.ring) : Set P.ring))
    (hne : (rationalSet p P T s).Nonempty) :
    ∃ D : RationalModel p P, D.numerators = T ∧ D.denominator = s := by
  obtain ⟨D, h₁, h₂, -⟩ := exists_rationalModel_denseRange P T s hT hne
  exact ⟨D, h₁, h₂⟩

open CategoryTheory in
/-- Fractions with a power of the denominator below are dense in the ring of a rational model. -/
public theorem RationalModel.denseRange_fraction {P : Affine p} (D : RationalModel p P)
    (u : D.affine.ringˣ) (hu : (u : D.affine.ring) = D.map.hom D.denominator) :
    DenseRange fun q : P.ring × ℕ ↦ D.map.hom q.1 * (↑u⁻¹ : D.affine.ring) ^ q.2 := by
  obtain ⟨v⟩ := nonempty_space D.affine
  obtain ⟨D', h₁, h₂, u', hu', hd⟩ := exists_rationalModel_denseRange P D.numerators
    D.denominator D.open_ideal ⟨_, D.fractions.spa_mem v⟩
  obtain ⟨i, hi⟩ := D'.exists_iso (m := D.map) (by rw [h₁, h₂]; exact D.fractions)
    (by rw [h₁, h₂]; exact D.universal)
  have hs : Function.Surjective i.hom.hom := fun y ↦
    ⟨i.inv.hom y, congrArg (fun k : D.affine ⟶ D.affine ↦ k.hom y) i.hom_inv_id⟩
  have hi' (a : P.ring) : i.hom.hom (D'.map.hom a) = D.map.hom a :=
    congrArg (fun k : D.affine ⟶ P ↦ k.hom a) hi
  have e : (↑u⁻¹ : D.affine.ring) = i.hom.hom ↑u'⁻¹ := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hu, ← h₂, ← hi', ← hu', ← map_mul, Units.mul_inv, map_one]
  have h : (fun q : P.ring × ℕ ↦ D.map.hom q.1 * (↑u⁻¹ : D.affine.ring) ^ q.2) =
      i.hom.hom ∘ fun q : P.ring × ℕ ↦ D'.map.hom q.1 * (↑u'⁻¹ : D'.affine.ring) ^ q.2 := by
    funext q
    rw [Function.comp_apply, map_mul, map_pow, hi', e]
  rw [h]
  exact hs.denseRange.comp hd i.hom.continuous

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
