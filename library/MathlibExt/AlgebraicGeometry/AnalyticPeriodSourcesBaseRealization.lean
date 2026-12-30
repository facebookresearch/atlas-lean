/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticProperSmoothSources
import MathlibExt.AlgebraicGeometry.AnalyticAdicDiamondification
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# The analytic base of the period sheaves

The affinoid of a complete discretely valued coefficient field has its original topological
field as global sections and its norm-unit subring as integral sections.

Sources: Scholze, arXiv:1205.3463v2, Definitions 3.9, 6.1, 6.8 and 8.1;
Bhatt--Morrow--Scholze, arXiv:1602.03148v3, Section 5.1.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AnalyticPeriodSources

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology Filter
open MathlibExt.AlgebraicGeometry MathlibExt.RingTheory.CompleteHuberPairModels
open AnalyticTateAdicModels AnalyticProperSmoothSources GeneralPadicCoefficientFields
open AffineAdicSpectra

private theorem not_powerBounded {A : Type} [CommRing A] [TopologicalSpace A] [T1Space A]
    [Nontrivial A] {x y : A} (hy : IsTopologicallyNilpotent y) (h : y * x = 1) :
    ¬ IsPowerBounded A x := by
  intro hx
  obtain ⟨V, hV, hmul⟩ := hx {1}ᶜ (isOpen_compl_singleton.mem_nhds zero_ne_one)
  obtain ⟨n, hn⟩ := hy.exists_pow_mem_of_mem_nhds hV
  exact hmul _ hn _ ⟨n, rfl⟩ (by rw [← mul_pow, h, one_pow]; rfl)

private theorem inverse_nil {F : Type} [NormedField F] {x : F} (hx : ¬ ‖x‖ ≤ 1) :
    IsTopologicallyNilpotent x⁻¹ :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (not_le.mp hx))

private theorem norm_powerBounded {F : Type} [NormedField F] (x : F) :
    ‖x‖ ≤ 1 ↔ IsPowerBounded F x := by
  constructor
  · intro hx U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    apply hsub
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx))
      (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  · intro hx
    by_contra h
    exact not_powerBounded (inverse_nil h) (inv_mul_cancel₀ (by rintro rfl; simp at h)) hx

private def tateId {p : ℕ} (P : TatePair p) : TateRingMap p P P :=
  ⟨RingHom.id _, continuous_id, fun _ h => h⟩

section Field

variable (p : ℕ) [Fact p.Prime] (K : BaseField p)

local notation "F" => BaseField.carrier p K
local notation "O" => BaseField.integralRing p K

private theorem base_p_norm : ‖(p : F)‖ = ‖(p : ℚ_[p])‖ := by
  simpa only [map_natCast] using norm_algebraMap' F (p : ℚ_[p])

private theorem base_p_ne : (p : F) ≠ 0 := by
  rw [← norm_ne_zero_iff, base_p_norm, norm_ne_zero_iff]
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem base_p_nil : IsTopologicallyNilpotent (p : F) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [base_p_norm]; exact Padic.norm_p_lt_one)

private theorem integers_open : IsOpen (O : Set F) := by
  change IsOpen {x : F | ‖x‖ ≤ 1}
  simpa only [Metric.closedBall, dist_zero_right] using
    IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero

private theorem integers_adic : IsAdic (Ideal.span {(p : O)}) := by
  have balls (n : ℕ) : ((Ideal.span {(p : O)} ^ n : Ideal O) : Set O) =
      Subtype.val ⁻¹' Metric.closedBall (0 : F) ‖(p : F) ^ n‖ := by
    ext x
    rw [Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton,
      Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) y.property
    · intro hx
      have hn := pow_ne_zero n (base_p_ne p K)
      refine ⟨⟨x.val / (p : F) ^ n, ?_⟩, ?_⟩
      · change ‖x.val / (p : F) ^ n‖ ≤ 1
        rw [norm_div, div_le_one (norm_pos_iff.mpr hn)]
        exact hx
      · apply Subtype.ext
        rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
        exact (mul_div_cancel₀ x.val hn).symm
  apply isAdic_iff.mpr
  constructor
  · intro n
    rw [balls]
    exact (IsUltrametricDist.isOpen_closedBall _
      (norm_ne_zero_iff.mpr (pow_ne_zero n (base_p_ne p K)))).preimage continuous_subtype_val
  · intro s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := (base_p_nil p K).exists_pow_mem_of_mem_nhds (Metric.ball_mem_nhds _ hε)
    refine ⟨n, ?_⟩
    rw [balls]
    intro x hx
    apply hsub
    exact lt_of_le_of_lt (show dist x.val (0 : F) ≤ ‖(p : F) ^ n‖ from hx)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hn)

private theorem integers_closed : IsIntegrallyClosedIn O F := by
  let A := (NormedField.valuation (K := F)).valuationSubring
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := A) F).mp inferInstance

private def basePair : TatePair p where
  ring := CommRingCat.of F
  definition := ⟨O, integers_open p K, Ideal.span {(p : O)}, Submodule.fg_span_singleton _,
    integers_adic p K⟩
  powerbounded := O
  powerbounded_mem := @norm_powerBounded F _
  plus := O
  plus_open := integers_open p K
  plus_integral := integers_closed p K
  plus_bound := le_rfl
  parameter := Units.mk0 (p : F) (base_p_ne p K)
  parameter_nilpotent := base_p_nil p K
  p_nilpotent := base_p_nil p K

private def normPoint : Spa O := by
  refine ⟨⟨ValuativeRel.ofValuation (NormedField.valuation (K := F))⟩, ?_, ?_⟩
  · intro b
    change IsOpen {a : F | ¬ ‖(b : F)‖ ≤ ‖a‖}
    simpa only [not_le] using
      isOpen_lt (continuous_norm (E := F)) (continuous_const (y := ‖b‖))
  · intro a ha
    change ‖(a : F)‖ ≤ ‖(1 : F)‖
    rw [norm_one]
    exact ha

private theorem spa_le_one (v : Spa O) (x : F) : v.val.relation.vle x 1 ↔ ‖x‖ ≤ 1 := by
  let := v.val.relation
  refine ⟨fun h => ?_, v.property.2 x⟩
  by_contra hx
  have hne : x ≠ 0 := by rintro rfl; simp at hx
  have hge := ValuativeRel.mul_vle_mul_left h x⁻¹
  rw [mul_inv_cancel₀ hne, one_mul] at hge
  obtain ⟨n, hn⟩ := (inverse_nil hx).exists_pow_mem_of_mem_nhds
    ((v.property.1 1).mem_nhds v.val.relation.not_vle_one_zero)
  exact hn (by simpa only [one_pow] using ValuativeRel.pow_vle_pow hge n)

private theorem spa_unique (v : Spa O) : v = normPoint p K := by
  apply Subtype.ext
  apply AffineAdicSpectra.Spectrum.ext
  apply ValuativeRel.ext
  refine funext fun (a : F) => funext fun (b : F) => ?_
  change v.val.relation.vle a b = (‖a‖ ≤ ‖b‖)
  apply propext
  let : ValuativeRel F := v.val.relation
  by_cases hb : b = 0
  · subst b
    simp only [norm_zero, norm_le_zero_iff]
    constructor
    · intro h
      by_contra ha
      exact v.val.relation.not_vle_one_zero (by
        simpa only [mul_inv_cancel₀ ha, zero_mul] using ValuativeRel.mul_vle_mul_left h a⁻¹)
    · rintro rfl
      exact ValuativeRel.vle_refl _
  · rw [← div_le_one (norm_pos_iff.mpr hb), ← norm_div, ← spa_le_one p K v, div_eq_mul_inv]
    constructor
    · intro h
      simpa only [mul_inv_cancel₀ hb] using ValuativeRel.mul_vle_mul_left h b⁻¹
    · intro h
      simpa only [mul_assoc, inv_mul_cancel₀ hb, mul_one, one_mul] using
        ValuativeRel.mul_vle_mul_left h b

private theorem fraction_integral {Q : TatePair p} [Nontrivial Q.ring]
    (f : F →+* Q.ring) (hf : Continuous f) (x : F) (hx : f x ∈ Q.plus) : x ∈ O := by
  change ‖x‖ ≤ 1
  by_contra h
  have hne : x ≠ 0 := by rintro rfl; simp at h
  exact not_powerBounded ((inverse_nil h).map (φ := f) hf)
    (by rw [← map_mul, inv_mul_cancel₀ hne, map_one])
    ((Q.powerbounded_mem _).mp (Q.plus_bound hx))

private theorem rational_retraction (D : RationalTateModel p (basePair p K))
    [Nontrivial D.pair.ring] :
    ∃ g : TateRingMap p D.pair (basePair p K), g.hom.comp D.map.hom = RingHom.id _ := by
  let f : F →+* D.pair.ring := D.map.hom
  let d : F := D.denominator
  obtain ⟨u, hu, hnum⟩ := D.fraction
  have hd : d ≠ 0 := by
    intro h
    exact u.ne_zero (hu.trans ((congrArg f h).trans (map_zero f)))
  apply ExistsUnique.exists (D.universal _ (tateId _) ?_)
  refine ⟨Units.mk0 d hd, rfl, ?_⟩
  intro a ha
  let b : F := a
  apply fraction_integral p K (Q := D.pair) f D.map.continuous (b * d⁻¹)
  have hi : f d⁻¹ = ↑u⁻¹ := by
    apply (Units.mul_left_inj u).mp
    rw [Units.inv_mul, show (u : D.pair.ring) = f d from hu, ← map_mul,
      inv_mul_cancel₀ hd, map_one]
  rw [map_mul, hi]
  exact hnum a ha

end Field

section Rational

variable {p : ℕ} (P : TatePair p)

private def wholeDomain : RationalTateModel p P where
  numerators := {1}
  denominator := 1
  open_ideal := by simp
  pair := P
  map := tateId P
  fraction := ⟨1, rfl, by simp [tateId]⟩
  universal _ f _ := by
    refine ⟨f, rfl, ?_⟩
    rintro ⟨g, hg, hg'⟩ h
    change g = f.hom at h
    subst g
    rfl
  domain := ⊤
  mem_domain v := by
    simp only [Opens.mem_top, true_iff, Finset.mem_singleton, forall_eq]
    exact ⟨v.val.relation.not_vle_one_zero, (or_self_iff.mp (v.val.relation.vle_total 1 1))⟩
  point := (Homeomorph.Set.univ _).symm
  point_normalized _ := rfl

variable {P} (D : RationalTateModel p P)

private theorem rational_inverse (g : TateRingMap p D.pair P)
    (hg : g.hom.comp D.map.hom = RingHom.id _) :
    D.map.hom.comp g.hom = RingHom.id _ := by
  let j : TateRingMap p D.pair D.pair :=
    ⟨D.map.hom.comp g.hom, D.map.continuous.comp g.continuous,
      fun a ha => D.map.plus _ (g.plus a ha)⟩
  have hj : j.hom.comp D.map.hom = D.map.hom := by
    change (D.map.hom.comp g.hom).comp D.map.hom = _
    rw [RingHom.comp_assoc, hg, RingHom.comp_id]
  exact congrArg TateRingMap.hom
    ((D.universal _ D.map D.fraction).unique (y₁ := j) (y₂ := tateId D.pair) hj rfl)

end Rational

section Point

open _root_.AlgebraicGeometry

variable {p : ℕ} (P : TatePair p) [Subsingleton P.Space] [IsLocalRing P.ring] (v : P.Space)

open Classical in
private def stalkIso (y : P.Space) :
    (skyscraperPresheaf (X := TopCat.of P.Space) v P.ring).stalk y ≅ P.ring :=
  skyscraperPresheafStalkOfSpecializes (X := TopCat.of P.Space) (y := y) v P.ring (by
    rw [Subsingleton.elim y v])

open Classical in
private def fieldSpace : LocallyRingedSpace where
  carrier := TopCat.of P.Space
  presheaf := skyscraperPresheaf v P.ring
  IsSheaf := skyscraperPresheaf_isSheaf _ _
  isLocalRing y := (stalkIso P v y).symm.commRingCatIsoToRingEquiv.isLocalRing

open Classical in
private def globalIso : P.ring ≃+* (fieldSpace P v).presheaf.obj (op ⊤) :=
  (eqToIso (show (fieldSpace P v).presheaf.obj (op ⊤) = P.ring from
    ite_eq_left (show v ∈ (⊤ : Opens P.Space) from trivial))).symm.commRingCatIsoToRingEquiv

open Classical in
private def valuedPoint : ValuedSpace where
  space := fieldSpace P v
  valuation y := comapRelation (stalkIso P v y).hom.hom y.val.relation
  sectionTopology U := if h : U = ⊤ then
    h.symm ▸ TopologicalSpace.induced (globalIso P v).symm inferInstance else ⊤

private theorem top_topology : (valuedPoint P v).sectionTopology ⊤ =
    TopologicalSpace.induced (globalIso P v).symm inferInstance := by
  unfold valuedPoint
  dsimp only
  split <;> simp_all

private theorem stalk_global (y : P.Space) (a : P.ring) :
    (stalkIso P v y).hom
      ((fieldSpace P v).presheaf.germ ⊤ y (by trivial) (globalIso P v a)) = a := by
  classical
  let e : P.ring ≅ (fieldSpace P v).presheaf.obj (op ⊤) :=
    (eqToIso (ite_eq_left (show v ∈ (⊤ : Opens P.Space) from trivial))).symm
  have h : e.hom ≫ (fieldSpace P v).presheaf.germ ⊤ y (by trivial) ≫
      (stalkIso P v y).hom = 𝟙 P.ring := by
    have hy : v ⤳ y := by rw [Subsingleton.elim y v]
    exact (congrArg (e.hom ≫ ·) (germ_skyscraperPresheafStalkOfSpecializes_hom
      (X := TopCat.of P.Space) (y := y) v P.ring hy ⊤ trivial)).trans e.hom_inv_id
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

end Point

section Sections

variable {p : ℕ} {P : TatePair p} [Subsingleton P.Space]
  (X : ValuedSpace) (pt : X.space ≃ₜ P.Space)

include pt in
private theorem open_eq_top (U : Opens X.space) (x : X.space) (hx : x ∈ U) : U = ⊤ := by
  apply top_unique
  intro y _
  rwa [pt.injective (Subsingleton.elim (pt y) (pt x))]

private theorem restrict_self (U : Opens X.space) :
    ⇑(X.space.presheaf.map (homOfLE (le_refl U)).op).hom = id := by
  rw [show (homOfLE (le_refl U)).op = 𝟙 (op U) from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  rfl

private theorem empty_sections : Subsingleton (X.space.presheaf.obj (op ⊥)) :=
  CommRingCat.subsingleton_of_isTerminal X.space.sheaf.isTerminalOfEmpty

private theorem topology_eq (U : Opens X.space) : X.sectionTopology U =
    ⨅ (D : RationalTateModel p P) (V : Opens X.space) (h : V ≤ U)
      (_ : (V : Set X.space) = pt ⁻¹' (D.domain : Set P.Space)),
      (X.sectionTopology V).induced (X.space.presheaf.map (homOfLE h).op).hom := by
  have := empty_sections X
  apply le_antisymm
  · refine le_iInf fun _ => le_iInf fun V => le_iInf fun h => le_iInf fun _ => ?_
    by_cases he : V = ⊥
    · subst V
      let := X.sectionTopology U
      let := X.sectionTopology ⊥
      exact continuous_iff_le_induced.mp (continuous_of_const fun _ _ => Subsingleton.elim _ _)
    · obtain ⟨x, hx⟩ := V.ne_bot_iff_nonempty.mp he
      have e : V = U := le_antisymm h (by rw [open_eq_top X pt V x hx]; exact le_top)
      subst V
      rw [restrict_self, @induced_id _ (X.sectionTopology U)]
  · by_cases he : U = ⊥
    · subst U
      exact le_of_eq (Subsingleton.elim _ _)
    · obtain ⟨x, hx⟩ := U.ne_bot_iff_nonempty.mp he
      rw [open_eq_top X pt U x hx]
      refine iInf_le_of_le (wholeDomain P) (iInf_le_of_le ⊤ (iInf_le_of_le le_rfl
        (iInf_le_of_le rfl ?_)))
      rw [restrict_self, @induced_id _ (X.sectionTopology ⊤)]

variable (v : P.Space) (e : P.ring ≃+* X.space.presheaf.obj (op ⊤))
  (hc : @Continuous _ _ _ (X.sectionTopology ⊤) e)
  (hi : @Continuous _ _ (X.sectionTopology ⊤) _ e.symm)
  (hint : ∀ a : P.ring, a ∈ P.plus ↔ ∀ y : X.space, (X.valuation y).vle
    (X.space.presheaf.germ ⊤ y (by trivial) (e a)) 1)
  (hr : ∀ D : RationalTateModel p P, Nontrivial D.pair.ring →
    ∃ g : TateRingMap p D.pair P, g.hom.comp D.map.hom = RingHom.id _)

include v hc hi hint hr in
private theorem rational_coordinates (D : RationalTateModel p P) (U : Opens X.space)
    (h : (U : Set X.space) = pt ⁻¹' (D.domain : Set P.Space)) :
    ∃ i : D.pair.ring ≃+* X.space.presheaf.obj (op U),
      @Continuous _ _ _ (X.sectionTopology U) i ∧
      @Continuous _ _ (X.sectionTopology U) _ i.symm ∧
      (∀ a : P.ring, i (D.map.hom a) =
        X.space.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (e a)) ∧
      ∀ a : D.pair.ring, a ∈ D.pair.plus ↔ ∀ (y : X.space) (hy : y ∈ U),
        (X.valuation y).vle (X.space.presheaf.germ U y hy (i a)) 1 := by
  rcases subsingleton_or_nontrivial D.pair.ring with hs | hn
  · have hu : U = ⊥ := by
      apply bot_unique
      intro y hy
      have hmem : pt y ∈ D.domain := show y ∈ pt ⁻¹' (D.domain : Set P.Space) by rwa [← h]
      let z := D.point.symm ⟨pt y, hmem⟩
      exact False.elim (z.val.relation.not_vle_one_zero (by
        rw [Subsingleton.elim (1 : D.pair.ring) 0]
        exact or_self_iff.mp (z.val.relation.vle_total 0 0)))
    subst U
    have := empty_sections X
    let := X.sectionTopology ⊥
    let i : D.pair.ring ≃+* X.space.presheaf.obj (op ⊥) :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _ }
    refine ⟨i, continuous_of_discreteTopology, continuous_of_discreteTopology,
      fun _ => Subsingleton.elim _ _, fun a => ?_⟩
    exact ⟨fun _ _ hy => hy.elim, fun _ => Subsingleton.elim (0 : D.pair.ring) a ▸
      D.pair.plus.zero_mem⟩
  · obtain ⟨g, hg⟩ := hr D hn
    let y := D.point (g.spa p v)
    have hu : U = ⊤ := open_eq_top X pt U (pt.symm y.val) (by
      change pt.symm y.val ∈ (U : Set X.space)
      rw [h, Set.mem_preimage, pt.apply_symm_apply]
      exact y.property)
    subst U
    have hmap := rational_inverse D g hg
    let i := RingEquiv.ofRingHom g.hom D.map.hom hg hmap
    let := X.sectionTopology ⊤
    refine ⟨i.trans e, hc.comp g.continuous, D.map.continuous.comp hi, ?_, ?_⟩
    · intro a
      change e (i (i.symm a)) = (X.space.presheaf.map (homOfLE (le_refl ⊤)).op).hom (e a)
      rw [i.apply_symm_apply, restrict_self]
      rfl
    · intro a
      have he : a ∈ D.pair.plus ↔ i a ∈ P.plus := by
        refine ⟨g.plus a, fun ha => ?_⟩
        exact i.symm_apply_apply a ▸ D.map.plus (i a) ha
      rw [he, hint]
      exact ⟨fun H z _ => H z, fun H z => H z trivial⟩

end Sections

private def pointModel {p : ℕ} (P : TatePair p) [Subsingleton P.Space] [IsLocalRing P.ring]
    (v : P.Space) (hv : ∀ a, a ∈ P.plus ↔ v.val.relation.vle a 1)
    (hr : ∀ D : RationalTateModel p P, Nontrivial D.pair.ring →
      ∃ g : TateRingMap p D.pair P, g.hom.comp D.map.hom = RingHom.id _) :
    AffinoidModel p P := by
  let X := valuedPoint P v
  let pt : X.space ≃ₜ P.Space := Homeomorph.refl P.Space
  let e : P.ring ≃+* X.space.presheaf.obj (op ⊤) := globalIso P v
  have hc : @Continuous _ _ _ (X.sectionTopology ⊤) e := by
    rw [show X.sectionTopology ⊤ = _ from top_topology P v]
    apply continuous_induced_rng.mpr
    change Continuous (e.symm ∘ e)
    rw [show e.symm ∘ e = id from funext e.symm_apply_apply]
    exact continuous_id
  have hi : @Continuous _ _ (X.sectionTopology ⊤) _ e.symm := by
    rw [show X.sectionTopology ⊤ = _ from top_topology P v]
    exact continuous_induced_dom
  have hval (y : X.space) (a b : P.ring) :
      (X.valuation y).vle (X.space.presheaf.germ ⊤ y (by trivial) (e a))
        (X.space.presheaf.germ ⊤ y (by trivial) (e b)) ↔ (pt y).val.relation.vle a b := by
    change (pt y).val.relation.vle
      ((stalkIso P v (pt y)).hom ((fieldSpace P v).presheaf.germ ⊤ (pt y) (by trivial)
        (globalIso P v a)))
      ((stalkIso P v (pt y)).hom ((fieldSpace P v).presheaf.germ ⊤ (pt y) (by trivial)
        (globalIso P v b))) ↔ _
    rw [stalk_global, stalk_global]
  have hint (a : P.ring) : a ∈ P.plus ↔ ∀ y : X.space, (X.valuation y).vle
      (X.space.presheaf.germ ⊤ y (by trivial) (e a)) 1 := by
    have h (y : X.space) := hval y a 1
    simp only [map_one] at h
    refine ⟨fun ha y => (h y).mpr ((pt y).property.2 _ ha), fun ha => (hv a).mpr ?_⟩
    exact (h (pt.symm v)).mp (ha _)
  have H := rational_coordinates X pt v e hc hi hint hr
  exact {
    valued := X
    point := pt
    globalRing := e
    globalRing_continuous := hc
    globalRing_symm_continuous := hi
    valuation_normalized := hval
    rationalSections := fun D U h => (H D U h).choose
    rationalSections_continuous := fun D U h => (H D U h).choose_spec.1
    rationalSections_symm_continuous := fun D U h => (H D U h).choose_spec.2.1
    sectionTopology_eq := topology_eq X pt
    rational_constants := fun D U h => (H D U h).choose_spec.2.2.1
    rational_integral := fun D U h => (H D U h).choose_spec.2.2.2
    rational_basis := fun U y hy => ⟨wholeDomain P, trivial, by
      rw [open_eq_top X pt U y hy]; exact Set.subset_univ _⟩ }

/-- Realize the original field, integers, topology and all-rank Spa points. -/
public def baseRealization (p : ℕ) [Fact p.Prime] (K : BaseField p) : BaseRealization p K := by
  let P := basePair p K
  letI : Subsingleton P.Space := ⟨fun x y => (spa_unique p K x).trans (spa_unique p K y).symm⟩
  letI : IsLocalRing P.ring := inferInstanceAs (IsLocalRing (BaseField.carrier p K))
  let M := pointModel P (normPoint p K) (fun a => (spa_le_one p K (normPoint p K) a).symm)
    (fun D _ => rational_retraction p K D)
  exact {
    pair := P
    ring := RingEquiv.refl (BaseField.carrier p K)
    continuous := continuous_id
    inverse_continuous := continuous_id
    integers := fun _ => Iff.rfl
    model := M
    analytic := AnalyticAdicDiamondification.affineObject p M
    whole := Iso.refl M.valued }

end WantedExt.AlgebraicGeometry.AnalyticPeriodSources
