/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.CompleteHuberPairModels
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.RingTheory.UniformTatePair
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Functions on the adic spectrum of a uniform Tate pair

An element lies in the plus ring when it is at most one at every point, is a unit when it vanishes
at no point, and is zero when it vanishes at every point.
-/

noncomputable section

namespace MathlibExt.RingTheory.CompleteHuberPairModels

open Filter
open scoped Topology
open MathlibExt.AlgebraicGeometry.AffineAdicSpectra

variable {P : HuberPair}

private lemma exists_point {K : Type} [Field K] (φ : P.ring →+* K) (V : ValuationSubring K)
    (hb : ∀ a ∈ P.plus, φ a ∈ V) (hπ : φ P.parameter ∈ V.nonunits) :
    ∃ v : P.Space, (∀ a, φ a ∉ V → ¬v.1.relation.vle a 1) ∧
      ∀ a, φ a = 0 → v.1.relation.vle a 0 := by
  let v := comapRelation φ (ValuativeRel.ofValuation V.valuation)
  have hv (a b : P.ring) : v.vle a b ↔ V.valuation (φ a) ≤ V.valuation (φ b) := Iff.rfl
  have h1 (a : P.ring) : v.vle a 1 ↔ φ a ∈ V := by
    rw [hv, map_one, map_one, V.valuation_le_one_iff]
  obtain ⟨w, hw⟩ := P.exists_space_vle_iff v (fun a ha ↦ (h1 a).2 (hb a ha)) (s := P.parameter) (by
    rw [hv, map_one, map_one, not_le]
    exact V.mem_nonunits_iff.1 hπ)
  refine ⟨w, fun a ha h ↦ ha ((h1 a).1 ((hw a 1).1 h ⟨1, ?_⟩)), fun a ha ↦ (hw a 0).2 fun _ ↦ ?_⟩
  · exact (v.vle_total _ _).resolve_right fun h' ↦ ha ((h1 a).1 h')
  · rw [hv, ha, map_zero φ]

/-- The plus ring consists of the elements that are at most one at every point. -/
public theorem HuberPair.mem_plus_iff (P : HuberPair) (a : P.ring) :
    a ∈ P.plus ↔ ∀ v : P.Space, v.1.relation.vle a 1 := by
  refine ⟨fun ha v ↦ v.2.2 a ha, fun h ↦ by_contra fun ha ↦ ?_⟩
  let S : Submonoid P.ring :=
    { carrier := {x | ∃ f : Polynomial P.plus, f.Monic ∧ Polynomial.aeval a f = x}
      one_mem' := ⟨1, Polynomial.monic_one, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f * g, hf.mul hg, by simp⟩ }
  have hS : Disjoint ((⊥ : Ideal P.ring) : Set P.ring) S := by
    rw [Submodule.bot_coe, Set.disjoint_singleton_left]
    rintro ⟨f, hf, h0⟩
    exact ha (Subring.isIntegrallyClosedIn_iff.mp P.plus_integral ⟨f, hf, h0⟩)
  obtain ⟨I, hI, -, hd⟩ := Ideal.exists_le_prime_disjoint _ S hS
  let K := FractionRing (P.ring ⧸ I)
  let φ : P.ring →+* K := (algebraMap (P.ring ⧸ I) K).comp (Ideal.Quotient.mk I)
  let R := Subring.closure (P.plus.map φ : Set K)
  have hφ : φ a ∉ (integralClosure R K).toSubring := by
    rintro ⟨f, hf, h0⟩
    let ψ : P.plus →+* R := (φ.comp P.plus.subtype).codRestrict _
      fun x ↦ Subring.subset_closure ⟨x, x.2, rfl⟩
    have hψ : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      obtain ⟨b, hb, rfl⟩ := (Subring.closure_eq (P.plus.map φ)).le hy
      exact ⟨⟨b, hb⟩, rfl⟩
    obtain ⟨g, rfl, -, hg⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective ψ hψ f)) hf
    rw [Polynomial.eval₂_map] at h0
    refine Set.disjoint_left.1 hd (Ideal.Quotient.eq_zero_iff_mem.1
      (IsFractionRing.injective (P.ring ⧸ I) K ?_)) ⟨g, hg, rfl⟩
    rw [map_zero, ← h0, Polynomial.aeval_def]
    exact Polynomial.hom_eval₂ g _ φ a
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hφ
  push Not at hφ
  obtain ⟨⟨V, hV⟩, haV⟩ := hφ
  have hb : ∀ b ∈ P.plus, φ b ∈ V := fun b hb ↦ hV ⟨b, hb, rfl⟩
  obtain ⟨v, hv, -⟩ := exists_point φ V hb (by
    rw [V.mem_nonunits_iff_or]
    refine Or.inr fun h' ↦ haV ?_
    obtain ⟨n, hn⟩ := (P.eventually_pow_mul_mem P.parameter_nilpotent a).exists
    have : φ a = (φ P.parameter)⁻¹ ^ n * φ ((P.parameter : P.ring) ^ n * a) := by
      rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀, one_pow, one_mul]
      exact (P.parameter.isUnit.map φ).ne_zero
    rw [this]
    exact V.mul_mem _ _ (pow_mem h' n) (hb _ hn))
  exact hv a haV (h v)

private lemma isUnit_one_sub_parameter_mul {c : P.ring} (hc : c ∈ P.plus) :
    IsUnit (1 - (P.parameter : P.ring) * c) := by
  have hx : IsTopologicallyNilpotent ((P.parameter : P.ring) * c) := by
    intro U hU
    obtain ⟨V, hV, h⟩ := P.uniform U hU
    refine (P.parameter_nilpotent.eventually_mem hV).mono fun n hn ↦ ?_
    simpa only [mul_pow] using h _ hn _ (P.plus_bound (pow_mem hc n))
  let B := P.definition.ring
  let J := P.definition.ideal
  have hJ : Subtype.val '' (J : Set B) ∈ 𝓝 (0 : P.ring) :=
    (P.definition.open_ring.isOpenMap_subtype_val _ (by
      simpa using (isAdic_iff.1 P.definition.adic).1 1)).mem_nhds ⟨0, J.zero_mem, rfl⟩
  obtain ⟨n, y, hy, e⟩ := hx.exists_pow_mem_of_mem_nhds hJ
  have hB : CompleteSpace B :=
    (B.toAddSubgroup.isClosed_of_isOpen P.definition.open_ring).completeSpace_coe
  have : IsUniformAddGroup B := B.toAddSubgroup.isUniformAddGroup
  have := P.definition.adic.isAdicComplete_iff.2 ⟨hB, inferInstance⟩
  have hu : IsUnit (1 - y) := by
    have := Ring.mem_jacobson_iff.1 (IsAdicComplete.le_jacobson J hy) (-1)
    convert this using 1
    ring
  refine isUnit_of_dvd_unit ⟨_, (mul_neg_geom_sum _ n).symm⟩ ?_
  rw [← e]
  simpa using hu.map B.subtype

/-- An element is a unit exactly when it vanishes at no point. -/
public theorem HuberPair.isUnit_iff (P : HuberPair) (a : P.ring) :
    IsUnit a ↔ ∀ v : P.Space, ¬ v.1.relation.vle a 0 := by
  constructor
  · rintro ⟨u, rfl⟩ v h
    refine v.1.relation.not_vle_one_zero ?_
    simpa using v.1.relation.mul_vle_mul_left h (↑u⁻¹ : P.ring)
  · intro h
    by_contra ha
    obtain ⟨I, hI, haI⟩ := exists_max_ideal_of_mem_nonunits ha
    let _ := Ideal.Quotient.field I
    let φ := Ideal.Quotient.mk I
    let R : Subring (P.ring ⧸ I) := P.plus.map φ
    let t : R := ⟨φ P.parameter, _,
      P.mem_plus_of_isTopologicallyNilpotent P.parameter_nilpotent, rfl⟩
    have ht : Ideal.span {t} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
      rintro ⟨⟨_, c, hc, rfl⟩, e⟩
      refine hI.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_one_sub_parameter_mul hc))
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero]
      exact (congrArg Subtype.val e).symm
    obtain ⟨V, hV, hV'⟩ := Ideal.image_subset_nonunits_valuationSubring _ ht
    obtain ⟨v, -, hv⟩ := exists_point φ V (fun b hb ↦ hV ⟨b, hb, rfl⟩)
      (hV' ⟨t, Ideal.mem_span_singleton_self t, rfl⟩)
    exact h v (hv a (Ideal.Quotient.eq_zero_iff_mem.2 haI))

/-- An element that vanishes at every point is zero. -/
public theorem HuberPair.eq_zero_of_forall_vle (P : HuberPair) {a : P.ring}
    (h : ∀ v : P.Space, v.1.relation.vle a 0) : a = 0 := by
  refine P.eq_zero_of_forall_pow P.parameter_nilpotent fun n ↦ (P.mem_plus_iff _).2 fun v ↦
    v.1.relation.vle_trans ?_
      ((v.1.relation.vle_total 0 1).resolve_right v.1.relation.not_vle_one_zero)
  simpa [mul_comm] using v.1.relation.mul_vle_mul_left (h v) (↑(P.parameter ^ n)⁻¹ : P.ring)

/-- The ring of a uniform Tate pair is reduced. -/
public theorem HuberPair.isReduced (P : HuberPair) : IsReduced P.ring :=
  ⟨fun x ⟨n, hn⟩ ↦ P.eq_zero_of_forall_vle fun v ↦ by
    let _ := v.1.relation
    let val := ValuativeRel.valuation P.ring
    have h : val x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact val.vle_iff_le.2 ((eq_zero_of_pow_eq_zero h).trans (map_zero val).symm).le⟩

/-- The adic spectrum of a nonzero uniform Tate pair is not empty. -/
public theorem HuberPair.nonempty_space (P : HuberPair) [Nontrivial P.ring] : Nonempty P.Space := by
  by_contra h
  exact one_ne_zero (P.eq_zero_of_forall_vle (a := 1) fun v ↦ (h ⟨v⟩).elim)

end MathlibExt.RingTheory.CompleteHuberPairModels
