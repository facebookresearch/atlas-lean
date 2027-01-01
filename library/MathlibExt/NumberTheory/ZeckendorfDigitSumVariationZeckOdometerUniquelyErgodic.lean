/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import MathlibExt.NumberTheory.ZeckendorfOdometer
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Constructions.Projective
import MathlibExt.NumberTheory.ZeckendorfRenewal

/-!
# Unique ergodicity of the Zeckendorf odometer

The Zeckendorf odometer has exactly one invariant probability measure carried by the
Zeckendorf-adic integers. Existence follows from compactness and continuity. Uniqueness
follows from the renewal law, agreement on finite prefixes, and uniqueness of projective limits.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 15 (`jis-2024-24.3.2-prop-15`), first part.
-/

namespace MetaMathlibExt

open MeasureTheory

/-- **Continuity of the Zeckendorf odometer.** The Zeckendorf odometer $T$ is continuous on the
space $\{0,1\}^{\mathbb{N}}$ of digit sequences with the product topology. -/
public theorem continuous_zeckOdometer : Continuous zeckOdometer := by
  have bit (i : ℕ) (b : Bool) : IsClopen {x : ℕ → Bool | x i = b} :=
    (isClopen_discrete {b}).preimage (continuous_apply i)
  have stop (i : ℕ) : IsClopen {x : ℕ → Bool | 2 ≤ i ∧ x i = false ∧ x (i + 1) = false} := by
    by_cases h : 2 ≤ i
    · simpa [h, Set.ofPred_and] using (bit i false).inter (bit (i + 1) false)
    · simpa [h] using (isClopen_empty : IsClopen (∅ : Set (ℕ → Bool)))
  apply continuous_pi
  intro k
  rw [continuous_bool_rng true]
  change IsClopen {x : ℕ → Bool | zeckOdometer x k = true}
  simp_rw [zeckOdometer_apply_eq_true_iff]
  have hn : IsClopen {x : ℕ → Bool | ∀ i < k, ¬(2 ≤ i ∧ x i = false ∧ x (i + 1) = false)} := by
    convert (isClopen_biInter_finset (s := Finset.range k) fun i _ => (stop i).compl) using 1
    ext x
    simp
  have he : IsClopen {x : ℕ → Bool | ∃ i < k, 2 ≤ i ∧ x i = false ∧ x (i + 1) = false} := by
    convert (isClopen_biUnion_finset (s := Finset.range k) fun i _ => stop i) using 1
    ext x
    simp [and_assoc, and_left_comm, and_comm]
  exact ((stop k).inter hn).union ((bit k true).inter he)

/-- **The Zeckendorf-adic integers form a closed set.** The set $\mathbb{X}$ of Zeckendorf-adic
integers, the digit sequences $x$ with $x_0 = x_1 = 0$ and no two consecutive digits equal to $1$,
is closed in the space $\{0,1\}^{\mathbb{N}}$ with the product topology. -/
public theorem isClosed_zeckAdic : IsClosed zeckAdic := by
  have bit (i : ℕ) : IsClosed {x : ℕ → Bool | x i = false} :=
    isClosed_eq (continuous_apply i) continuous_const
  have h : IsClosed {x : ℕ → Bool | ∀ k, x k = false ∨ x (k + 1) = false} := by
    convert (isClosed_iInter fun k => (bit k).union (bit (k + 1))) using 1
    ext x
    simp
  simpa [zeckAdic, Set.ofPred_and, Set.inter_assoc] using ((bit 0).inter (bit 1)).inter h
private lemma mapsTo_adic : Set.MapsTo zeckOdometer zeckAdic zeckAdic := by
  intro x hx
  classical
  unfold zeckOdometer
  split
  next h =>
    have hs := Nat.find_spec h
    have h0 : 0 < Nat.find h := by omega
    have h1 : 1 < Nat.find h := by omega
    refine ⟨by simp [h0], by simp [h1], fun j => ?_⟩
    by_cases hj : j < Nat.find h
    · left
      simp [hj]
    · by_cases he : j = Nat.find h
      · right
        subst j
        simpa using hs.2.2
      · have hj' : Nat.find h < j := by omega
        simpa [hj'.not_gt, he, show ¬j + 1 < Nat.find h by omega,
          show ¬j + 1 = Nat.find h by omega] using hx.2.2 j
  next h => exact ⟨rfl, rfl, fun _ => Or.inl rfl⟩
private lemma exists_invariant :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ μ zeckAdicᶜ = 0 ∧
      MeasurePreserving zeckOdometer μ μ := by
  obtain ⟨μ, hT, hreg, hprob, hs⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      isClosed_zeckAdic.isCompact ⟨_, zeckAdicOfNat_mem_zeckAdic 0⟩
      continuous_zeckOdometer.continuousOn mapsTo_adic continuous_zeckOdometer.measurable
  let := hreg
  exact ⟨μ, hprob, measure_mono_null (Set.compl_subset_compl.mpr hs)
    μ.measure_compl_support_of_regular, hT⟩

private lemma low_digit_equations (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    μ.real {x | x 2 = true} + μ.real {x | x 2 = false} = 1 ∧
    μ.real {x | x 2 = false} = μ.real {x | x 2 = true} *
      (1 + μ.real {x | x 2 = false}) ∧
    ∀ a b : Bool, μ {x | x 2 = a ∧ x 3 = b} =
      if b then if a then 0 else μ {x | x 2 = true} * μ {x | x 2 = false}
      else μ {x | x 2 = true} := by
  have bit (i : ℕ) (b : Bool) : MeasurableSet {x : ℕ → Bool | x i = b} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have aeX : ∀ᵐ x ∂μ, x ∈ zeckAdic := ae_iff.mpr hX
  have ht2 (x : ℕ → Bool) : zeckOdometer x 2 = true ↔ x 2 = false ∧ x 3 = false := by
    rw [zeckOdometer_apply_eq_true_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, i, hi, h2, _⟩)
      · exact h.2
      · omega
    · intro h
      left
      refine ⟨⟨by decide, h⟩, fun i hi hstop => ?_⟩
      omega
  have ht3 (x : ℕ → Bool) : zeckOdometer x 3 = true ↔
      x 2 = true ∧ x 3 = false ∧ x 4 = false := by
    rw [zeckOdometer_apply_eq_true_iff]
    constructor
    · rintro (⟨h, hm⟩ | ⟨h, i, hi, h2, hz, hz'⟩)
      · refine ⟨?_, h.2⟩
        have hn := hm 2 (by decide)
        cases hb : x 2 <;> simp_all
      · have : i = 2 := by omega
        subst i
        simp_all
    · rintro ⟨h2, h3, h4⟩
      left
      refine ⟨⟨by decide, h3, h4⟩, fun i hi hs => ?_⟩
      have : i = 2 := by omega
      subst i
      simp_all
  have h00 : μ {x | x 2 = false ∧ x 3 = false} = μ {x | x 2 = true} := by
    convert hT.measure_preimage (bit 2 true).nullMeasurableSet using 1
    congr 1
    ext x
    exact (ht2 x).symm
  have h10 : μ {x | x 2 = true ∧ x 3 = false} = μ {x | x 2 = true} := by
    apply measure_congr
    filter_upwards [aeX] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, (hx.2.2 2).resolve_left (by simp [h])⟩⟩
  have h01 : μ {x | x 2 = false ∧ x 3 = true} = μ {x | x 3 = true} := by
    apply measure_congr
    filter_upwards [aeX] with x hx
    exact ⟨fun h => h.2, fun h => ⟨(hx.2.2 2).resolve_right (by simp [h]), h⟩⟩
  have h100 : μ {x | x 2 = true ∧ x 3 = false ∧ x 4 = false} = μ {x | x 3 = true} := by
    convert hT.measure_preimage (bit 3 true).nullMeasurableSet using 1
    congr 1
    ext x
    exact (ht3 x).symm
  have narrow (w : ℕ → Bool) (s : ℕ) :
      {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x (i + s) = w i} =
      {x | x (2 + s) = w 2} := by
    ext x
    constructor
    · intro h
      exact h 2 le_rfl le_rfl
    · intro h i hi hi'
      have : i = 2 := by omega
      simpa [this] using h
  have hr := (zeckOdometer_invariant_measure_renewal μ hX hT (k := 2) (ℓ₀ := 2)
    (by decide) (zeckAdicOfNat_mem_zeckAdic 1) (zeckAdicOfNat_mem_zeckAdic 0)).1
  have hy : zeckAdicOfNat 1 2 = true := by
    have hr : Nat.zeckendorf 1 = [2] := Nat.zeckendorf_sum_fib
      (l := [2]) (by unfold List.IsZeckendorfRep; decide)
    simp only [zeckAdicOfNat, hr, List.mem_cons, List.not_mem_nil, or_false, decide_true]
  have hz : zeckAdicOfNat 0 2 = false := by
    simp [zeckAdicOfNat]
  change ProbabilityTheory.cond μ
    {x | x (2 + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ 2 → x (i + 0) = zeckAdicOfNat 1 i}
    {x | ∀ i, 2 ≤ i → i ≤ 2 → x (i + 2) = zeckAdicOfNat 0 i} =
    μ {x | ∀ i, 2 ≤ i → i ≤ 2 → x (i + 0) = zeckAdicOfNat 0 i} at hr
  simp only [Set.ofPred_and] at hr
  rw [narrow, narrow, narrow, hy, hz] at hr
  change ProbabilityTheory.cond μ {x | x 3 = false ∧ x 2 = true} {x | x 4 = false} =
    μ {x | x 2 = false} at hr
  have hm := ProbabilityTheory.cond_mul_eq_inter
    (s := {x | x 3 = false ∧ x 2 = true}) ((bit 3 false).inter (bit 2 true))
    {x | x 4 = false} μ
  rw [hr] at hm
  have heq : {x : ℕ → Bool | x 3 = false ∧ x 2 = true} =
      {x | x 2 = true ∧ x 3 = false} := by
    ext x
    simp [and_comm]
  rw [heq, h10] at hm
  have hprod : μ {x | x 3 = true} = μ {x | x 2 = true} * μ {x | x 2 = false} := by
    rw [← h100]
    have heq' : {x : ℕ → Bool | x 2 = true ∧ x 3 = false ∧ x 4 = false} =
        {x | x 2 = true ∧ x 3 = false} ∩ {x | x 4 = false} := by
      ext x
      simp [and_assoc]
    rw [heq', ← hm, mul_comm]
  have hsplit : μ {x | x 2 = false} =
      μ {x | x 2 = false ∧ x 3 = false} + μ {x | x 2 = false ∧ x 3 = true} := by
    have hd : Disjoint {x : ℕ → Bool | x 2 = false ∧ x 3 = false}
        {x | x 2 = false ∧ x 3 = true} := by
      rw [Set.disjoint_left]
      rintro x ⟨_, h⟩ ⟨_, h'⟩
      simp [h] at h'
    have hm := measure_union (μ := μ) hd (s₁ := {x : ℕ → Bool | x 2 = false ∧ x 3 = false})
      (s₂ := {x | x 2 = false ∧ x 3 = true}) ((bit 2 false).inter (bit 3 true))
    rw [← hm]
    congr 1
    ext x
    cases hb : x 3 <;> simp [hb]
  have hsum : μ {x | x 2 = true} + μ {x | x 2 = false} = 1 := by
    have hd : Disjoint {x : ℕ → Bool | x 2 = true} {x | x 2 = false} := by
      rw [Set.disjoint_left]
      intro x h h'
      change x 2 = true at h
      change x 2 = false at h'
      exact Bool.noConfusion (h.symm.trans h')
    rw [← measure_union hd (bit 2 false)]
    have : {x : ℕ → Bool | x 2 = true} ∪ {x | x 2 = false} = Set.univ := by
      ext x
      cases hb : x 2 <;> simp [hb]
    rw [this, measure_univ]
  rw [h00, h01, hprod] at hsplit
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one, Measure.real] using congrArg ENNReal.toReal hsum
  · have hh := congrArg ENNReal.toReal hsplit
    simp only [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul] at hh
    change μ.real {x | x 2 = false} = μ.real {x | x 2 = true} +
      μ.real {x | x 2 = true} * μ.real {x | x 2 = false} at hh
    linarith
  · intro a b
    cases a <;> cases b
    · exact h00
    · exact h01.trans hprod
    · exact h10
    · apply measure_mono_null (t := zeckAdicᶜ) _ hX
      intro x hx
      change x ∉ zeckAdic
      intro h
      have ha := h.2.2 2
      change x 2 = true ∧ x 3 = true at hx
      simp [hx.1, hx.2] at ha
private lemma low_prefix_equal (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : μ zeckAdicᶜ = 0) (hTμ : MeasurePreserving zeckOdometer μ μ)
    (hXν : ν zeckAdicᶜ = 0) (hTν : MeasurePreserving zeckOdometer ν ν) :
    (∀ b : Bool, μ {x | x 2 = b} = ν {x | x 2 = b}) ∧
    ∀ a b : Bool, μ {x | x 2 = a ∧ x 3 = b} = ν {x | x 2 = a ∧ x 3 = b} := by
  obtain ⟨hμsum, hμprod, hμpair⟩ := low_digit_equations μ hXμ hTμ
  obtain ⟨hνsum, hνprod, hνpair⟩ := low_digit_equations ν hXν hTν
  have hq : μ.real {x | x 2 = false} = ν.real {x | x 2 = false} := by
    have hμ0 := measureReal_nonneg (μ := μ) (s := {x | x 2 = false})
    have hν0 := measureReal_nonneg (μ := ν) (s := {x | x 2 = false})
    nlinarith [hμsum, hμprod, hνsum, hνprod]
  have hp : μ.real {x | x 2 = true} = ν.real {x | x 2 = true} := by linarith
  have heq (b : Bool) : μ {x | x 2 = b} = ν {x | x 2 = b} := by
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := ν)]
    cases b
    · rw [hq]
    · rw [hp]
  exact ⟨heq, fun a b => by rw [hμpair, hνpair, heq true, heq false]⟩
private lemma prefix_equal (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : μ zeckAdicᶜ = 0) (hTμ : MeasurePreserving zeckOdometer μ μ)
    (hXν : ν zeckAdicᶜ = 0) (hTν : MeasurePreserving zeckOdometer ν ν)
    (n : ℕ) (w : ℕ → Bool) (hw : w ∈ zeckAdic) :
    μ {x | ∀ i, 2 ≤ i → i ≤ n → x i = w i} =
      ν {x | ∀ i, 2 ≤ i → i ≤ n → x i = w i} := by
  obtain ⟨hbit, hpair⟩ := low_prefix_equal μ ν hXμ hTμ hXν hTν
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hn : n < 2
    · have heq : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ n → x i = w i} = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x i hi hi'
        omega
      simp [heq]
    by_cases hn2 : n = 2
    · subst n
      have heq : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x i = w i} =
          {x | x 2 = w 2} := by
        ext x
        constructor
        · intro h
          exact h 2 le_rfl le_rfl
        · intro h i hi hi'
          have : i = 2 := by omega
          simpa [this] using h
      rw [heq, hbit]
    by_cases hn3 : n = 3
    · subst n
      have heq : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 3 → x i = w i} =
          {x | x 2 = w 2 ∧ x 3 = w 3} := by
        ext x
        constructor
        · intro h
          exact ⟨h 2 le_rfl (by decide), h 3 (by decide) le_rfl⟩
        · intro h i hi hi'
          have : i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl
          · exact h.1
          · exact h.2
      rw [heq, hpair]
    have hn4 : 4 ≤ n := by omega
    let s : ℕ := if w 3 then 3 else 2
    have hs : 2 ≤ s ∧ s ≤ 3 := by cases hb : w 3 <;> simp [s, hb]
    let z : ℕ → Bool := fun i => if i < 2 then false else w (i + s)
    have hz : z ∈ zeckAdic := by
      refine ⟨by simp [z], by simp [z], fun i => ?_⟩
      by_cases hi : i < 2
      · left
        simp only [z, ite_eq_left hi]
      · simpa only [z, ite_eq_right hi, ite_eq_right (show ¬i + 1 < 2 by omega),
          Nat.add_right_comm] using hw.2.2 (i + s)
    let E : Set (ℕ → Bool) := {x | x 3 = w 3 ∧ ∀ i, 2 ≤ i → i ≤ 2 → x i = w i}
    let A : Set (ℕ → Bool) := {x | ∀ i, 2 ≤ i → i ≤ n - s → x (i + s) = z i}
    have hEeq : E = {x | x 2 = w 2 ∧ x 3 = w 3} := by
      ext x
      constructor
      · rintro ⟨h3, h⟩
        exact ⟨h 2 le_rfl le_rfl, h3⟩
      · rintro ⟨h2, h3⟩
        refine ⟨h3, fun i hi hi' => ?_⟩
        have : i = 2 := by omega
        simpa [this] using h2
    have hE : MeasurableSet E := by
      rw [hEeq]
      exact (measurableSet_eq_fun (measurable_pi_apply 2) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply 3) measurable_const)
    have reset (ρ : Measure (ℕ → Bool)) [IsProbabilityMeasure ρ]
        (hXρ : ρ zeckAdicᶜ = 0) (hTρ : MeasurePreserving zeckOdometer ρ ρ) :
        ProbabilityTheory.cond ρ E A = ρ {x | ∀ i, 2 ≤ i → i ≤ n - s → x i = z i} := by
      have hr := zeckOdometer_invariant_measure_renewal ρ hXρ hTρ
        (k := 2) (ℓ₀ := n - s) le_rfl hw hz
      cases hb : w 3
      · simpa only [E, A, s, hb, Bool.false_eq_true, ite_false] using hr.1
      · have h2 := (hw.2.2 2).resolve_right (by simp [hb])
        simpa only [E, A, s, hb, ite_true] using hr.2 h2
    have hevent (ρ : Measure (ℕ → Bool)) (hXρ : ρ zeckAdicᶜ = 0) :
        {x | ∀ i, 2 ≤ i → i ≤ n → x i = w i} =ᵐ[ρ] E ∩ A := by
      filter_upwards [ae_iff.mpr hXρ] with x hx
      change (∀ i, 2 ≤ i → i ≤ n → x i = w i) ↔ (x ∈ E ∧ x ∈ A)
      constructor
      · intro h
        refine ⟨⟨h 3 (by decide) (by omega), fun i hi hi' => h i hi (by omega)⟩, ?_⟩
        intro i hi hi'
        have hin : i + s ≤ n := by omega
        simpa only [z, ite_eq_right (show ¬i < 2 by omega)] using h (i + s) (by omega) hin
      · rintro ⟨hE', hA⟩ i hi hi'
        by_cases hilow : i ≤ 3
        · have : i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl
          · exact hE'.2 2 le_rfl le_rfl
          · exact hE'.1
        by_cases hitail : s + 2 ≤ i
        · have h := hA (i - s) (by omega) (by omega)
          simpa only [z, ite_eq_right (show ¬i - s < 2 by omega),
            Nat.sub_add_cancel (by omega : s ≤ i)] using h
        · have hi4 : i = 4 := by omega
          have hs3 : s = 3 := by omega
          have hb : w 3 = true := by cases h : w 3 <;> simp [s, h] at hs3 ⊢
          subst i
          have hx3 : x 3 = true := hE'.1.trans hb
          exact ((hx.2.2 3).resolve_left (by simp [hx3])).trans
            ((hw.2.2 3).resolve_left (by simp [hb])).symm
    have hμ := ProbabilityTheory.cond_mul_eq_inter hE A μ
    have hν := ProbabilityTheory.cond_mul_eq_inter hE A ν
    rw [reset μ hXμ hTμ] at hμ
    rw [reset ν hXν hTν] at hν
    rw [measure_congr (hevent μ hXμ), measure_congr (hevent ν hXν), ← hμ, ← hν,
      ih (n - s) (by omega) z hz, hEeq, hpair]
private lemma full_prefix_equal (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : μ zeckAdicᶜ = 0) (hTμ : MeasurePreserving zeckOdometer μ μ)
    (hXν : ν zeckAdicᶜ = 0) (hTν : MeasurePreserving zeckOdometer ν ν)
    (n : ℕ) (w : ℕ → Bool) :
    μ (cylinder (Finset.range n) {(Finset.range n).restrict w}) =
      ν (cylinder (Finset.range n) {(Finset.range n).restrict w}) := by
  let C : Set (ℕ → Bool) := cylinder (Finset.range n) {(Finset.range n).restrict w}
  by_cases h : (zeckAdic ∩ C).Nonempty
  · obtain ⟨z, hz, hzC⟩ := h
    change (Finset.range n).restrict z = (Finset.range n).restrict w at hzC
    have heq (ρ : Measure (ℕ → Bool)) (hXρ : ρ zeckAdicᶜ = 0) :
        C =ᵐ[ρ] {x | ∀ i, 2 ≤ i → i ≤ n - 1 → x i = z i} := by
      filter_upwards [ae_iff.mpr hXρ] with x hx
      constructor
      · intro hxC i hi hi'
        change (Finset.range n).restrict x = (Finset.range n).restrict w at hxC
        have hin : i ∈ Finset.range n := by simp; omega
        exact (congrFun hxC ⟨i, hin⟩).trans (congrFun hzC ⟨i, hin⟩).symm
      · intro hp
        change (Finset.range n).restrict x = (Finset.range n).restrict w
        funext i
        change x i = w i
        have hwi : z i = w i := congrFun hzC i
        rw [← hwi]
        by_cases hi : 2 ≤ (i : ℕ)
        · exact hp i hi (by have := i.prop; simp only [Finset.mem_range] at this; omega)
        · have hilow : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
          rcases hilow with hi0 | hi1
          · simpa only [hi0] using hx.1.trans hz.1.symm
          · simpa only [hi1] using hx.2.1.trans hz.2.1.symm
    rw [measure_congr (heq μ hXμ), measure_congr (heq ν hXν)]
    exact prefix_equal μ ν hXμ hTμ hXν hTν (n - 1) z hz
  · have hsub : C ⊆ zeckAdicᶜ := by
      intro x hx hxX
      exact h ⟨x, hxX, hx⟩
    exact (measure_mono_null hsub hXμ).trans (measure_mono_null hsub hXν).symm
private lemma invariant_equal (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : μ zeckAdicᶜ = 0) (hTμ : MeasurePreserving zeckOdometer μ μ)
    (hXν : ν zeckAdicᶜ = 0) (hTν : MeasurePreserving zeckOdometer ν ν) : μ = ν := by
  classical
  have hrange (n : ℕ) : μ.map (Finset.range n).restrict = ν.map (Finset.range n).restrict := by
    apply Measure.ext_of_singleton
    intro v
    let w : ℕ → Bool := fun i => if hi : i ∈ Finset.range n then v ⟨i, hi⟩ else false
    have hw : (Finset.range n).restrict w = v := by
      funext i
      change w i = v i
      simp only [w, dite_eq_left i.prop]
    rw [Measure.map_apply (Finset.measurable_restrict _) (MeasurableSet.singleton _),
      Measure.map_apply (Finset.measurable_restrict _) (MeasurableSet.singleton _), ← hw]
    exact full_prefix_equal μ ν hXμ hTμ hXν hTν n w
  have hfinite (I : Finset ℕ) : μ.map I.restrict = ν.map I.restrict := by
    let n := I.sup id + 1
    have hI : I ⊆ Finset.range n := by
      intro i hi
      apply Finset.mem_range.mpr
      have h : i ≤ I.sup id := Finset.le_sup (f := id) hi
      omega
    have hcomp : (Finset.restrict₂ hI) ∘ (Finset.range n).restrict =
        (I.restrict : (ℕ → Bool) → (I → Bool)) := rfl
    have hmμ := Measure.map_map (Finset.measurable_restrict₂ hI)
      (Finset.measurable_restrict (Finset.range n)) (μ := μ)
    have hmν := Measure.map_map (Finset.measurable_restrict₂ hI)
      (Finset.measurable_restrict (Finset.range n)) (μ := ν)
    rw [hcomp] at hmμ hmν
    rw [← hmμ, ← hmν, hrange n]
  have hμ : IsProjectiveLimit μ (fun I : Finset ℕ => μ.map I.restrict) := fun _ => rfl
  have hν : IsProjectiveLimit ν (fun I : Finset ℕ => μ.map I.restrict) := fun I => (hfinite I).symm
  exact hμ.unique hν

/-- **Unique ergodicity of the Zeckendorf odometer.** Let $\mathbb{X}$ be the set of
Zeckendorf-adic integers, a subset of the space $\{0,1\}^{\mathbb{N}}$ of digit sequences with its
product $\sigma$-algebra, and let $T$ be the Zeckendorf odometer on $\{0,1\}^{\mathbb{N}}$. There
is exactly one probability measure $\mu$ on $\{0,1\}^{\mathbb{N}}$ such that
$\mu(\{0,1\}^{\mathbb{N}} \setminus \mathbb{X}) = 0$ and $T$ preserves $\mu$, that is, $T$ is
measurable and $\mu(T^{-1}(A)) = \mu(A)$ for every measurable set $A$.

In other words, $(\mathbb{X}, T)$ is uniquely ergodic.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 15 (`jis-2024-24.3.2-prop-15`), first part. -/
public theorem zeckOdometer_uniquely_ergodic :
    ∃! μ : Measure (ℕ → Bool),
      IsProbabilityMeasure μ ∧ μ zeckAdicᶜ = 0 ∧ MeasurePreserving zeckOdometer μ μ
    := by
  obtain ⟨μ, hprobμ, hXμ, hTμ⟩ := exists_invariant
  refine ⟨μ, ⟨hprobμ, hXμ, hTμ⟩, ?_⟩
  rintro ν ⟨hprobν, hXν, hTν⟩
  let := hprobμ
  let := hprobν
  exact invariant_equal ν μ hXν hTν hXμ hTμ

end MetaMathlibExt
