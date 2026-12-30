/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.HuberPairs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# The adic spectrum of a complete uniform Tate Huber pair

* `mem_plus_of_forall_space`: an element of the ring which has value at most one at every point of
  the adic spectrum lies in the plus ring.
* `isCompact_univ_space`: the adic spectrum is quasi-compact.
* `realPoint` and `exists_realPoint_of_space` compare points of the adic spectrum with valuations
  with nonnegative real values.
-/

@[expose] public noncomputable section

open Topology NNReal

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

open MathlibExt.RingTheory.CompleteHuberPairModels MathlibExt.AlgebraicGeometry.AffineAdicSpectra

section Retract
variable {A Γ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ]

/-- The relation obtained from a valuation by sending to zero all elements smaller than every power
of `t`. -/
@[instance_reducible]
private def retractRelation (v : Valuation A Γ) (t : A) (h1 : v t < 1)
    (hb : ∀ a, ∃ m : ℕ, v (t ^ m * a) ≤ 1) : ValuativeRel A where
  vle a b := v a ≤ v b ∨ ∀ n : ℕ, v a ≤ v t ^ n
  vle_total a b := (le_total (v a) (v b)).imp Or.inl Or.inl
  vle_trans := by
    rintro a b c (h | h) (h' | h')
    · exact Or.inl (h.trans h')
    · exact Or.inr fun n ↦ h.trans (h' n)
    · exact Or.inr h
    · exact Or.inr h
  vle_add := by
    intro a b c ha hb'
    by_cases hc : ∀ n : ℕ, v c ≤ v t ^ n
    · have ha' : ∀ n : ℕ, v a ≤ v t ^ n := fun n ↦ ha.elim (fun h ↦ h.trans (hc n)) fun h ↦ h n
      have hb'' : ∀ n : ℕ, v b ≤ v t ^ n := fun n ↦ hb'.elim (fun h ↦ h.trans (hc n)) fun h ↦ h n
      exact Or.inr fun n ↦ (v.map_add a b).trans (max_le (ha' n) (hb'' n))
    · push Not at hc
      obtain ⟨n, hn⟩ := hc
      have ha' : v a ≤ v c := ha.elim id fun h ↦ (h n).trans hn.le
      have hb'' : v b ≤ v c := hb'.elim id fun h ↦ (h n).trans hn.le
      exact Or.inl ((v.map_add a b).trans (max_le ha' hb''))
  mul_vle_mul_left := by
    rintro a b (h | h) c
    · left
      rw [map_mul, map_mul]
      exact mul_le_mul_left h _
    · right
      intro n
      obtain ⟨m, hm⟩ := hb c
      rw [map_mul, map_pow] at hm
      calc v (a * c) = v a * v c := map_mul _ _ _
        _ ≤ v t ^ (n + m) * v c := mul_le_mul_left (h (n + m)) _
        _ = v t ^ n * (v t ^ m * v c) := by rw [pow_add, mul_assoc]
        _ ≤ v t ^ n * 1 := mul_le_mul_right hm _
        _ = v t ^ n := mul_one _
  vle_mul_cancel := by
    intro a b c hc h
    rw [not_or, not_le, map_zero] at hc
    obtain ⟨hc0, hc1⟩ := hc
    push Not at hc1
    obtain ⟨m, hm⟩ := hc1
    rcases h with h | h
    · left
      rw [map_mul, map_mul] at h
      exact le_of_mul_le_mul_right h hc0
    · right
      intro n
      have h2 := h (n + m)
      rw [map_mul, pow_add] at h2
      exact le_of_mul_le_mul_right (h2.trans (mul_le_mul_right hm.le _)) hc0
  not_vle_one_zero := by
    rintro (h | h)
    · rw [map_one, map_zero] at h
      exact absurd h (not_le.2 zero_lt_one)
    · have := h 1
      rw [map_one, pow_one] at this
      exact absurd this (not_le.2 h1)
  vle_mul_comm := by
    intro a b
    left
    rw [mul_comm]

variable {v : Valuation A Γ} {t : A} {h1 : v t < 1}
    {hb : ∀ a, ∃ m : ℕ, v (t ^ m * a) ≤ 1}

private theorem retractRelation_vle_one {a : A} :
    (retractRelation v t h1 hb).vle a 1 ↔ v a ≤ 1 := by
  constructor
  · rintro (h | h)
    · rwa [map_one] at h
    · simpa using h 0
  · intro h
    exact Or.inl (by rwa [map_one])

private theorem exists_lt_of_not_retractRelation {b : A}
    (hb' : ¬ (retractRelation v t h1 hb).vle b 0) : ∃ n : ℕ, v t ^ n < v b := by
  by_contra h
  push Not at h
  exact hb' (Or.inr h)

private theorem retractRelation_vlt_pow {b : A}
    (hb' : ¬ (retractRelation v t h1 hb).vle b 0) :
    ∃ n : ℕ, (retractRelation v t h1 hb).vlt (t ^ n) b := by
  obtain ⟨n, hn⟩ := exists_lt_of_not_retractRelation hb'
  refine ⟨n, ?_⟩
  rintro (h | h)
  · rw [map_pow] at h
    exact absurd h (not_le.2 hn)
  · exact absurd (h n) (not_le.2 hn)

private theorem le_of_retractRelation {a b : A} (hab : (retractRelation v t h1 hb).vle a b)
    (hb' : ¬ (retractRelation v t h1 hb).vle b 0) : v a ≤ v b := by
  obtain ⟨n, hn⟩ := exists_lt_of_not_retractRelation hb'
  exact hab.elim id fun h ↦ (h n).trans hn.le

end Retract

section Space
variable {P : HuberPair} {t : P.ring}

/-- Let `t` be a topologically nilpotent unit of the ring of a complete uniform Tate Huber pair `P`,
and let `s` be a point of the valuation spectrum of this ring with value at most `1` at every
element of the plus ring. Suppose that for every `b` with nonzero value at `s` there is a natural
number `n` such that `t ^ n` has smaller value at `s` than `b`. Then `s` is continuous. -/
theorem isContinuous_of_vlt_pow (hu : IsUnit t) (hn : IsTopologicallyNilpotent t)
    (s : Spectrum P.ring) (hs : ∀ a ∈ P.plus, s.relation.vle a 1)
    (hc : ∀ b, ¬ s.relation.vle b 0 → ∃ n : ℕ, s.relation.vlt (t ^ n) b) : IsContinuous s := by
  intro b
  rw [isOpen_iff_mem_nhds]
  intro a ha
  let := s.relation
  have hb : ¬ s.relation.vle b 0 := fun h ↦ ha (s.relation.vle_trans h (ValuativeRel.zero_vle a))
  obtain ⟨n, hn'⟩ := hc b hb
  have h1 : (fun x ↦ x - a) ⁻¹' (scaled P.plus t n : Set P.ring) ∈ 𝓝 a := by
    have h2 : Filter.Tendsto (fun x ↦ x - a) (𝓝 a) (𝓝 0) := by
      have := (by fun_prop : Continuous fun x : P.ring ↦ x - a).tendsto a
      rwa [sub_self] at this
    exact h2 ((hasTateBasis_plus hu hn).scaled_mem n)
  refine Filter.mem_of_superset h1 ?_
  rintro x ⟨d, hd, hdx⟩
  have h3 : x = a + t ^ n * d := by
    have : t ^ n * d = x - a := hdx
    rw [this]; ring
  have h4 : s.relation.vlt (t ^ n * d) b := by
    refine ValuativeRel.vle.trans_vlt ?_ hn'
    have := ValuativeRel.mul_vle_mul_right (hs d hd) (t ^ n)
    rwa [mul_one] at this
  change s.relation.vlt x b
  rw [h3]
  rcases ValuativeRel.vle_add_cases a (t ^ n * d) with h | h
  · exact h.trans_vlt ha
  · exact h.trans_vlt h4

/-- A topologically nilpotent element of the ring of a complete uniform Tate Huber pair has value
less than `1` at every point of the adic spectrum. -/
theorem vlt_one_of_space (hn : IsTopologicallyNilpotent t) (y : P.Space) :
    y.1.relation.vlt t 1 := by
  let := y.1.relation
  have h1 : IsOpen {a : P.ring | y.1.relation.vlt a 1} := y.2.1 1
  obtain ⟨n, hn'⟩ := (Filter.Tendsto.eventually hn
    (h1.mem_nhds (ValuativeRel.zero_vlt_one : (0 : P.ring) <ᵥ 1))).exists
  intro h
  refine hn' ?_
  clear hn'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := ValuativeRel.mul_vle_mul ih h
    rwa [one_mul] at this

private theorem not_vle_zero_of_isUnit (hu : IsUnit t) (y : P.Space) : ¬ y.1.relation.vle t 0 := by
  let := y.1.relation
  intro h
  obtain ⟨s, hs⟩ := hu.exists_right_inv
  have := ValuativeRel.mul_vle_mul_left h s
  rw [hs, zero_mul] at this
  exact ValuativeRel.not_vle_one_zero this

/-- The point of the adic spectrum attached to a valuation bounded by one on the plus ring. -/
private def retractPoint {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (hu : IsUnit t)
    (hn : IsTopologicallyNilpotent t) (v : Valuation P.ring Γ) (h1 : v t < 1)
    (hv : ∀ a ∈ P.plus, v a ≤ 1) : P.Space :=
  have hb : ∀ a, ∃ m : ℕ, v (t ^ m * a) ≤ 1 := fun a ↦
    (exists_pow_mul_mem_plus hn a).imp fun _ hm ↦ hv _ hm
  ⟨⟨retractRelation v t h1 hb⟩,
    isContinuous_of_vlt_pow hu hn _
      (fun a ha ↦ (retractRelation_vle_one (h1 := h1) (hb := hb)).2 (hv a ha))
      fun _ hb' ↦ retractRelation_vlt_pow (h1 := h1) (hb := hb) hb',
    fun a ha ↦ (retractRelation_vle_one (h1 := h1) (hb := hb)).2 (hv a ha)⟩

section RetractPoint
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (hu : IsUnit t)
    (hn : IsTopologicallyNilpotent t) (v : Valuation P.ring Γ) (h1 : v t < 1)
    (hv : ∀ a ∈ P.plus, v a ≤ 1)

private theorem retractPoint_vle_one {a : P.ring} :
    (retractPoint hu hn v h1 hv).1.relation.vle a 1 ↔ v a ≤ 1 :=
  retractRelation_vle_one (h1 := h1)
    (hb := fun a ↦ (exists_pow_mul_mem_plus hn a).imp fun _ hm ↦ hv _ hm)

private theorem exists_lt_of_not_retractPoint {b : P.ring}
    (hb : ¬ (retractPoint hu hn v h1 hv).1.relation.vle b 0) : ∃ n : ℕ, v t ^ n < v b :=
  exists_lt_of_not_retractRelation (h1 := h1)
    (hb := fun a ↦ (exists_pow_mul_mem_plus hn a).imp fun _ hm ↦ hv _ hm) hb

private theorem le_of_retractPoint {a b : P.ring}
    (hab : (retractPoint hu hn v h1 hv).1.relation.vle a b)
    (hb : ¬ (retractPoint hu hn v h1 hv).1.relation.vle b 0) : v a ≤ v b :=
  le_of_retractRelation (h1 := h1)
    (hb := fun a ↦ (exists_pow_mul_mem_plus hn a).imp fun _ hm ↦ hv _ hm) hab hb

end RetractPoint

/-- Let `P` be a complete uniform Tate Huber pair and `b` an element of its ring. If `b` has value
at most `1` at every point of the adic spectrum of `P`, then `b` lies in the plus ring of `P`. -/
theorem mem_plus_of_forall_space {b : P.ring} (hb : ∀ y : P.Space, y.1.relation.vle b 1) :
    b ∈ P.plus := by
  obtain ⟨t, ht, hu, hn⟩ := exists_uniformizer P
  by_contra hbP
  obtain ⟨K, _, φ, V, hV, hxV⟩ := exists_valuationSubring_of_not_isIntegral P.plus b
    fun h ↦ hbP (mem_plus_of_isIntegral h)
  let v : Valuation P.ring V.ValueGroup := V.valuation.comap φ
  have hv : ∀ a, v a ≤ 1 ↔ φ a ∈ V := fun a ↦ V.valuation_le_one_iff _
  have h1 : v t < 1 := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨m, hm⟩ := exists_pow_mul_mem_plus hn b
    have h2 := (hv _).2 (hV _ hm)
    rw [map_mul, map_pow] at h2
    have h3 : 1 < v b := by rw [← not_le, hv]; exact hxV
    exact absurd h2 (not_le.2 (lt_of_lt_of_le h3 (le_mul_of_one_le_left' (one_le_pow₀ hle))))
  have h2 := hb (retractPoint hu hn v h1 fun a ha ↦ (hv a).2 (hV a ha))
  exact hxV ((hv b).1 ((retractPoint_vle_one hu hn v h1 _).1 h2))

/-- The point of the adic spectrum of a complete uniform Tate Huber pair `P` defined by a valuation
in `realPoints P.plus t`, where `t` is a topologically nilpotent unit of the ring of `P`. -/
def realPoint (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) (v : Valuation P.ring ℝ≥0)
    (hv : v ∈ realPoints P.plus t) : P.Space :=
  ⟨⟨ValuativeRel.ofValuation v⟩, isContinuous_of_vlt_pow hu hn _
    (fun a ha ↦ by
      change v a ≤ v 1
      rw [map_one]
      exact hv.1 a ha)
    (fun b hb ↦ by
      have hb' : ¬ v b ≤ v 0 := hb
      rw [map_zero, not_le] at hb'
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ≥0) ^ n < v b := _root_.exists_pow_lt_of_lt_one hb'
        (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
      refine ⟨n, fun h ↦ ?_⟩
      have h' : v b ≤ v (t ^ n) := h
      rw [map_pow, hv.2] at h'
      exact absurd h' (not_le.2 hn)), fun a ha ↦ by
      change v a ≤ v 1
      rw [map_one]
      exact hv.1 a ha⟩

/-- For every point `y` of the adic spectrum of a complete uniform Tate Huber pair there is a
valuation `v` on its ring, with values in a linearly ordered commutative group with zero, such that
the value of `a` at `y` is at most the value of `b` at `y` if and only if `v a ≤ v b`. -/
theorem exists_valuation_of_space (y : P.Space) :
    ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation P.ring Γ),
      ∀ a b, y.1.relation.vle a b ↔ v a ≤ v b := by
  let := y.1.relation
  exact ⟨_, inferInstance, ValuativeRel.valuation P.ring, fun a b ↦
    Valuation.Compatible.vle_iff_le a b⟩

/-- Let `t` be a topologically nilpotent unit of the ring of a complete uniform Tate Huber pair `P`.
For every point `y` of the adic spectrum of `P` there is `v ∈ realPoints P.plus t` such that
`v a ≤ v b` whenever the value of `a` at `y` is at most the value of `b` at `y`. -/
theorem exists_realPoint_of_space (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) (y : P.Space) :
    ∃ v ∈ realPoints P.plus t, ∀ a b, y.1.relation.vle a b → v a ≤ v b := by
  let := y.1.relation
  let v := ValuativeRel.valuation P.ring
  have hv : ∀ a b, y.1.relation.vle a b ↔ v a ≤ v b := fun a b ↦
    Valuation.Compatible.vle_iff_le a b
  have h0 : v t ≠ 0 := by
    intro h
    refine not_vle_zero_of_isUnit hu y ((hv _ _).2 ?_)
    rw [h, map_zero]
  have h1 : v t < 1 := by
    rw [← map_one v, ← not_le, ← hv]
    exact vlt_one_of_space hn y
  obtain ⟨w, hwt, hw⟩ := exists_real_valuation v t h0 h1 fun a ↦ by
    obtain ⟨m, hm⟩ := exists_pow_mul_mem_plus hn a
    refine ⟨m, ?_⟩
    rw [← map_one v, ← hv]
    exact y.2.2 _ hm
  refine ⟨w, ⟨fun a ha ↦ ?_, hwt⟩, fun a b h ↦ hw a b ((hv a b).1 h)⟩
  rw [← map_one w]
  exact hw a 1 ((hv a 1).1 (y.2.2 a ha))

/-- The adic spectrum of a complete uniform Tate Huber pair is quasi-compact. -/
theorem isCompact_univ_space (P : HuberPair) : IsCompact (Set.univ : Set P.Space) := by
  obtain ⟨t, ht, hu, hn⟩ := exists_uniformizer P
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F _
  let L : ValuativeRel P.ring :=
    { vle a b := ∀ᶠ y : P.Space in (F : Filter P.Space), y.1.relation.vle a b
      vle_total a b := by
        rw [← Ultrafilter.eventually_or]
        exact Filter.Eventually.of_forall fun y ↦ y.1.relation.vle_total a b
      vle_trans h h' := by
        filter_upwards [h, h'] with y hy hy' using y.1.relation.vle_trans hy hy'
      vle_add h h' := by
        filter_upwards [h, h'] with y hy hy' using y.1.relation.vle_add hy hy'
      mul_vle_mul_left h c := by
        filter_upwards [h] with y hy using y.1.relation.mul_vle_mul_left hy c
      vle_mul_cancel := by
        intro a b c hc h
        rw [← Ultrafilter.eventually_not] at hc
        filter_upwards [hc, h] with y hy hy' using y.1.relation.vle_mul_cancel hy hy'
      not_vle_one_zero := by
        rw [← Ultrafilter.eventually_not]
        exact Filter.Eventually.of_forall fun y ↦ y.1.relation.not_vle_one_zero
      vle_mul_comm := by
        intro a b
        exact Filter.Eventually.of_forall fun y ↦ y.1.relation.vle_mul_comm }
  let v : Valuation P.ring (@ValuativeRel.ValueGroupWithZero P.ring _ L) :=
    @ValuativeRel.valuation P.ring _ L
  have hv : ∀ a b, (∀ᶠ y : P.Space in (F : Filter P.Space), y.1.relation.vle a b) ↔ v a ≤ v b :=
    fun a b ↦ @Valuation.Compatible.vle_iff_le P.ring _ _ _ v L _ a b
  have h1 : v t < 1 := by
    rw [← map_one v, ← not_le, ← hv, ← Ultrafilter.eventually_not]
    exact Filter.Eventually.of_forall fun y ↦ vlt_one_of_space hn y
  have hplus : ∀ a ∈ P.plus, v a ≤ 1 := by
    intro a ha
    rw [← map_one v, ← hv]
    exact Filter.Eventually.of_forall fun y ↦ y.2.2 a ha
  refine ⟨retractPoint hu hn v h1 hplus, trivial, ?_⟩
  rw [nhds_subtype_eq_comap, ← Filter.map_le_iff_le_comap]
  refine (TopologicalSpace.tendsto_nhds_generateFrom_iff
    (m := (Subtype.val : P.Space → Spectrum P.ring)) (f := (F : Filter P.Space))).2 ?_
  rintro _ ⟨a, b, rfl⟩ ⟨hab, hb⟩
  obtain ⟨n, hn'⟩ := exists_lt_of_not_retractPoint hu hn v h1 hplus hb
  have h2 := le_of_retractPoint hu hn v h1 hplus hab hb
  rw [← hv] at h2
  rw [← map_pow, ← not_le, ← hv, ← Ultrafilter.eventually_not] at hn'
  filter_upwards [h2, hn'] with y hy hy'
  exact ⟨hy, fun h ↦ hy' (y.1.relation.vle_trans h
    (@ValuativeRel.zero_vle P.ring _ y.1.relation _))⟩

end Space

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
