/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
public import MathlibExt.NumberTheory.ZeckendorfRenewal
public import MathlibExt.NumberTheory.ZeckendorfVariationOne
public import MathlibExt.Probability.MixingCoefficients
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Mixing of the Zeckendorf digits

The theorem `zeckOdometer_invariant_measure_phi_mixing` bounds the conditional-probability
mixing coefficient of the digits of the Zeckendorf odometer's invariant measure.
-/

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory

section Helpers

private abbrev Word := ℕ → Bool

private def cyl (n : ℕ) (y : Word) : Set Word :=
  {x | ∀ i < n, x (i + 2) = y (i + 2)}

private def cylinder (n : ℕ) (v : Word) : Set Word :=
  {x | ∀ i < n, x i = v i}

private def tail (n : ℕ) (x : Word) : Word := fun i => x (i + n + 2)

private def prepend (b : Bool) (x : Word) : Word
  | 0 => b
  | i + 1 => x i

private lemma measurable_tail (n : ℕ) : Measurable (tail n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private lemma measurable_prepend (b : Bool) : Measurable (prepend b) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

private lemma measurable_cyl (n : ℕ) (y : Word) : MeasurableSet (cyl n y) := by
  simp only [cyl, Set.ofPred_forall]
  exact .iInter fun i => .iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

private lemma measurable_cylinder (n : ℕ) (v : Word) : MeasurableSet (cylinder n v) := by
  simp only [cylinder, Set.ofPred_forall]
  exact .iInter fun i => .iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

private lemma cyl_indexed (n : ℕ) (y : Word) :
    cyl n y = {x | ∀ i, 2 ≤ i → i ≤ n + 1 → x i = y i} := by
  ext x
  constructor
  · intro h i hi hi'
    simpa [Nat.sub_add_cancel hi] using h (i - 2) (by omega)
  · intro h i hi
    exact h (i + 2) (by omega) (by omega)

private lemma ext_cylinders {μ ν : Measure Word} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n v, μ (cylinder n v) = ν (cylinder n v)) : μ = ν := by
  classical
  have hrange (n : ℕ) : μ.map (Finset.range n).restrict = ν.map (Finset.range n).restrict := by
    apply Measure.ext_of_singleton
    intro v
    let w : Word := fun i => if hi : i ∈ Finset.range n then v ⟨i, hi⟩ else false
    have he : ((Finset.range n).restrict : Word → (Finset.range n → Bool)) ⁻¹' {v} =
        cylinder n w := by
      ext x
      change ((Finset.range n).restrict x = v) ↔ ∀ i < n, x i = w i
      constructor
      · intro hx i hi
        have hh := congrFun hx ⟨i, Finset.mem_range.mpr hi⟩
        simpa [w, Finset.mem_range, hi] using hh
      · intro hx
        funext i
        simpa [w, Finset.mem_range, Finset.mem_range.mp i.prop] using
          hx i (Finset.mem_range.mp i.prop)
    rw [Measure.map_apply (Finset.measurable_restrict _) (MeasurableSet.singleton _),
      Measure.map_apply (Finset.measurable_restrict _) (MeasurableSet.singleton _), he]
    exact h n w
  have hfinite (I : Finset ℕ) : μ.map I.restrict = ν.map I.restrict := by
    let n := I.sup id + 1
    have hI : I ⊆ Finset.range n := by
      intro i hi
      apply Finset.mem_range.mpr
      have hh : i ≤ I.sup id := Finset.le_sup (f := id) hi
      omega
    have hcomp : (Finset.restrict₂ hI) ∘ (Finset.range n).restrict =
        (I.restrict : Word → (I → Bool)) := rfl
    have hmμ := Measure.map_map (Finset.measurable_restrict₂ hI)
      (Finset.measurable_restrict (Finset.range n)) (μ := μ)
    have hmν := Measure.map_map (Finset.measurable_restrict₂ hI)
      (Finset.measurable_restrict (Finset.range n)) (μ := ν)
    rw [hcomp] at hmμ hmν
    rw [← hmμ, ← hmν, hrange n]
  have hμ : IsProjectiveLimit μ (fun I : Finset ℕ => μ.map I.restrict) := fun _ => rfl
  have hν : IsProjectiveLimit ν (fun I : Finset ℕ => μ.map I.restrict) := fun I => (hfinite I).symm
  exact hμ.unique hν

variable {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]

private lemma cyl_mass (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) {n : ℕ} (hn : 1 ≤ n)
    {y : Word} (hy : y ∈ zeckAdic) :
    μ (cyl n y) = ENNReal.ofReal
      (Real.goldenRatio⁻¹ ^ (if y (n + 1) = true then n + 1 else n)) := by
  rw [cyl_indexed, zeckOdometer_invariant_measure_cylinder μ hX hT (by omega) hy]
  simp only [Nat.add_sub_cancel, one_div, inv_pow]

private lemma reset (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) {n : ℕ} (hn : 1 ≤ n)
    {y : Word} (hy : y ∈ zeckAdic) (hend : y (n + 1) = false) :
    (μ.restrict (cyl n y)).map (tail n) = μ (cyl n y) • μ.map (tail 0) := by
  have := (μ.map (tail 0)).smul_finite (measure_ne_top μ (cyl n y))
  apply ext_cylinders
  intro l v
  rw [Measure.map_apply (measurable_tail _) (measurable_cylinder _ _),
    Measure.restrict_apply (measurable_cylinder _ _ |>.preimage (measurable_tail _)),
    smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_tail _) (measurable_cylinder _ _)]
  cases l with
  | zero => simp [cylinder, cyl]
  | succ l =>
    by_cases hv : ∃ z ∈ zeckAdic, ∀ i < l + 1, z (i + 2) = v i
    · obtain ⟨z, hz, hv⟩ := hv
      let w : Word := fun i => if i < n + 2 then y i else z (i - n)
      have hw : w ∈ zeckAdic := by
        refine ⟨by simp [w, hy.1], by simp [w, hy.2.1], fun i => ?_⟩
        rcases lt_trichotomy (i + 1) (n + 2) with hi | hi | hi
        · simpa [w, hi, show i < n + 2 by omega] using hy.2.2 i
        · left
          simp [w, show i = n + 1 by omega, hend]
        · simpa only [w, ite_eq_right (show ¬ i < n + 2 by omega),
            ite_eq_right (show ¬ i + 1 < n + 2 by omega),
            show i + 1 - n = i - n + 1 by omega] using hz.2.2 (i - n)
      have he : tail n ⁻¹' cylinder (l + 1) v ∩ cyl n y = cyl (n + (l + 1)) w := by
        ext x
        constructor
        · rintro ⟨ht, hp⟩ i hi
          by_cases hin : i < n
          · simpa [w, show i + 2 < n + 2 by omega] using hp i hin
          · have h := ht (i - n) (by omega)
            simpa [tail, w, show ¬ i + 2 < n + 2 by omega,
              show i - n + n + 2 = i + 2 by omega,
              show i + 2 - n = i - n + 2 by omega, hv (i - n) (by omega)] using h
        · intro h
          constructor
          · intro i hi
            have hh := h (i + n) (by omega)
            simpa [tail, w, show ¬ i + n + 2 < n + 2 by omega,
              show i + n + 2 - n = i + 2 by omega, hv i hi] using hh
          · intro i hi
            simpa [w, show i + 2 < n + 2 by omega] using h i (by omega)
      have he0 : tail 0 ⁻¹' cylinder (l + 1) v = cyl (l + 1) z := by
        ext x
        exact forall_congr' fun i => forall_congr' fun hi => by simp [tail, hv i hi]
      have hwlast : w (n + (l + 1) + 1) = z (l + 2) := by
        simp [w, show ¬ n + (l + 1) + 1 < n + 2 by omega,
          show n + (l + 1) + 1 - n = l + 2 by omega]
      rw [he, he0, cyl_mass hX hT (by omega) hw, cyl_mass hX hT hn hy,
        cyl_mass hX hT (by omega) hz, hend, hwlast]
      cases z (l + 2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, pow_add] <;>
        rw [ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr Real.goldenRatio_pos).le _)]
    · have null (s : ℕ) : μ (tail s ⁻¹' cylinder (l + 1) v) = 0 := by
        apply measure_mono_null (t := zeckAdicᶜ) ?_ hX
        intro x hx hxX
        apply hv
        let z : Word := fun i => if i < 2 then false else x (i + s)
        have hz : z ∈ zeckAdic := by
          refine ⟨rfl, rfl, fun i => ?_⟩
          by_cases hi : i < 2
          · left
            exact ite_eq_left hi
          · simpa only [z, ite_eq_right hi, ite_eq_right (show ¬ i + 1 < 2 by omega),
              Nat.add_right_comm] using hxX.2.2 (i + s)
        exact ⟨z, hz, fun i hi => by simpa [z, tail, Nat.add_right_comm] using hx i hi⟩
      rw [null 0, mul_zero]
      exact measure_mono_null Set.inter_subset_left (null n)

private lemma reset_one (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) {n : ℕ} (hn : 1 ≤ n)
    {y : Word} (hy : y ∈ zeckAdic) (hend : y (n + 1) = true) :
    (μ.restrict (cyl n y)).map (tail n) =
      μ (cyl n y) • (μ.map (tail 0)).map (prepend false) := by
  have hy0 : y (n + 2) = false := by
    simpa [Nat.add_assoc] using (hy.2.2 (n + 1)).resolve_left (by simp [hend])
  have he : cyl n y =ᵐ[μ] cyl (n + 1) y := by
    filter_upwards [ae_iff.mpr hX] with x hx
    constructor
    · intro h i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
      · exact h i hi
      · subst i
        have hone : x (n + 1) = true := by
          simpa [show n - 1 + 2 = n + 1 by omega] using (h (n - 1) (by omega)).trans
            (by simpa [show n - 1 + 2 = n + 1 by omega] using hend)
        simpa [hy0, Nat.add_assoc] using (hx.2.2 (n + 1)).resolve_left (by simp [hone])
    · exact fun h i hi => h i (by omega)
  have ht : tail n =ᵐ[μ.restrict (cyl (n + 1) y)] (prepend false) ∘ tail (n + 1) := by
    apply (ae_restrict_iff' (measurable_cyl _ _)).mpr
    filter_upwards [] with x hx
    funext i
    cases i with
    | zero => simpa [tail, prepend, hy0] using hx n (by omega)
    | succ i => simp [tail, prepend, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]
  rw [Measure.restrict_congr_set he, Measure.map_congr ht,
    ← Measure.map_map (measurable_prepend _) (measurable_tail _),
    reset hX hT (by omega) hy hy0, Measure.map_smul _ (measurable_prepend _).aemeasurable,
    ← measure_congr he]

private lemma cyl_tail (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) {n : ℕ} (hn : 1 ≤ n) (y : Word) :
    (μ.restrict (cyl n y)).map (tail n) = μ (cyl n y) •
      (if y (n + 1) = true then (μ.map (tail 0)).map (prepend false) else μ.map (tail 0)) := by
  by_cases he : ∃ z ∈ zeckAdic, z ∈ cyl n y
  · obtain ⟨z, hz, he⟩ := he
    have hc : cyl n y = cyl n z := by
      ext x
      exact forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
    have hlast : y (n + 1) = z (n + 1) := by
      simpa [show n - 1 + 2 = n + 1 by omega] using (he (n - 1) (by omega)).symm
    rw [hc, hlast]
    cases hb : z (n + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact reset hX hT hn hz hb
    · simp only [↓reduceIte]
      exact reset_one hX hT hn hz hb
  · have hzero : μ (cyl n y) = 0 := by
      apply measure_mono_null (t := zeckAdicᶜ) ?_ hX
      intro x hx hxX
      exact he ⟨x, hxX, hx⟩
    rw [hzero, zero_smul, Measure.restrict_eq_zero.mpr hzero, Measure.map_zero]

private def projection (n : ℕ) (x : Word) : Fin n → Bool := fun i => x (i + 2)

private lemma measurable_projection (n : ℕ) : Measurable (projection n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private lemma measurable_digit (i : ℕ) (b : Bool) : MeasurableSet {x : Word | x i = b} :=
  measurableSet_eq_fun (measurable_pi_apply _) measurable_const

private lemma partition (n : ℕ) {U : Set Word} (hU : MeasurableSet U) :
    μ.real U = ∑ u : Fin n → Bool, μ.real (U ∩ {x | projection n x = u}) := by
  classical
  have he : U = ⋃ u : Fin n → Bool, U ∩ {x | projection n x = u} := by
    ext x
    simp
  conv_lhs => rw [he]
  apply measureReal_iUnion_fintype
  · intro u v huv
    apply Set.disjoint_left.mpr
    rintro x ⟨_, hu⟩ ⟨_, hv⟩
    exact huv (hu.symm.trans hv)
  · intro u
    exact hU.inter (measurableSet_eq_fun (measurable_projection _) measurable_const)
  · exact fun _ => measure_ne_top μ _

private lemma mixture (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) {n : ℕ} (hn : 1 ≤ n)
    {A S : Set Word}
    (hA : MeasurableSet[MeasurableSpace.comap (projection n) inferInstance] A)
    (hS : MeasurableSet S) :
    μ.real (A ∩ tail n ⁻¹' S) =
      μ.real (A ∩ {x | x (n + 1) = false}) * (μ.map (tail 0)).real S +
      μ.real (A ∩ {x | x (n + 1) = true}) * ((μ.map (tail 0)).map (prepend false)).real S := by
  classical
  have hAm : MeasurableSet A := (measurable_projection n).comap_le A hA
  obtain ⟨V, _, hV⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have dep {x y : Word} (hxy : projection n x = projection n y) : x ∈ A ↔ y ∈ A := by
    rw [← hV]
    simp only [Set.mem_preimage, hxy]
  have local_eq (u : Fin n → Bool) :
      μ.real ((A ∩ tail n ⁻¹' S) ∩ {x | projection n x = u}) =
        μ.real ((A ∩ {x | x (n + 1) = false}) ∩ {x | projection n x = u}) *
          (μ.map (tail 0)).real S +
        μ.real ((A ∩ {x | x (n + 1) = true}) ∩ {x | projection n x = u}) *
          ((μ.map (tail 0)).map (prepend false)).real S := by
    let y : Word := fun i => if hi : i - 2 < n then u ⟨i - 2, hi⟩ else false
    have hf : {x : Word | projection n x = u} = cyl n y := by
      ext x
      constructor
      · intro h i hi
        have hh := congrFun h ⟨i, hi⟩
        simpa [projection, y, hi] using hh
      · intro h
        funext i
        simpa [projection, y, i.2] using h i i.2
    have hb : ∀ x ∈ cyl n y, x (n + 1) = y (n + 1) := by
      intro x hx
      simpa [show n - 1 + 2 = n + 1 by omega] using hx (n - 1) (by omega)
    by_cases hne : (A ∩ cyl n y).Nonempty
    · obtain ⟨x, hxA, hxC⟩ := hne
      have hcA : A ∩ cyl n y = cyl n y := by
        apply Set.inter_eq_right.mpr
        intro z hz
        exact (dep (by rw [← hf] at hxC hz; exact hxC.trans hz.symm)).mp hxA
      have ht := congrArg (fun η : Measure Word => η S) (cyl_tail hX hT hn y)
      rw [Measure.map_apply (measurable_tail _) hS,
        Measure.restrict_apply (hS.preimage (measurable_tail _)), smul_apply,
        smul_eq_mul] at ht
      have htr := congrArg ENNReal.toReal ht
      simp only [ENNReal.toReal_mul] at htr
      rw [hf, Set.inter_right_comm A, hcA,
        Set.inter_right_comm A {x | x (n + 1) = false}, hcA,
        Set.inter_right_comm A {x | x (n + 1) = true}, hcA]
      cases hy : y (n + 1)
      · have h0 : cyl n y ∩ {x | x (n + 1) = false} = cyl n y :=
          Set.inter_eq_left.mpr fun x hx => (hb x hx).trans hy
        have h1 : cyl n y ∩ {x | x (n + 1) = true} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro x ⟨hx, hx1⟩
          have := (hb x hx).trans hy
          simp_all
        simpa only [hy, Bool.false_eq_true, ↓reduceIte, h0, h1, measureReal_empty,
          zero_mul, add_zero, Set.inter_comm, measureReal_def, measure_empty,
          ENNReal.toReal_zero] using htr
      · have h1 : cyl n y ∩ {x | x (n + 1) = true} = cyl n y :=
          Set.inter_eq_left.mpr fun x hx => (hb x hx).trans hy
        have h0 : cyl n y ∩ {x | x (n + 1) = false} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro x ⟨hx, hx0⟩
          have := (hb x hx).trans hy
          simp_all
        simpa only [hy, ↓reduceIte, h0, h1, measureReal_empty, zero_mul, zero_add,
          Set.inter_comm, measureReal_def, measure_empty, ENNReal.toReal_zero] using htr
    · have hcA : A ∩ cyl n y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hf, Set.inter_right_comm A, hcA,
        Set.inter_right_comm A {x | x (n + 1) = false}, hcA,
        Set.inter_right_comm A {x | x (n + 1) = true}, hcA]
      simp
  rw [partition n (hAm.inter (hS.preimage (measurable_tail _))),
    partition n (hAm.inter (measurable_digit _ false)),
    partition n (hAm.inter (measurable_digit _ true))]
  simp_rw [local_eq, Finset.sum_add_distrib, Finset.sum_mul]

private def shift (n : ℕ) (x : Word) : Word := fun i => x (i + n)

private lemma measurable_shift (n : ℕ) : Measurable (shift n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private lemma first_law (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) :
    let ν := μ.map (tail 0)
    let ρ := ν.map (prepend false)
    let q := ENNReal.ofReal Real.goldenRatio⁻¹
    let r := ENNReal.ofReal (Real.goldenRatio⁻¹ ^ 2)
    ν.map (shift 1) = q • ν + r • ρ ∧
      ν = q • ρ + r • ρ.map (prepend true) := by
  dsimp only
  let y0 : Word := fun _ => false
  let y1 : Word := fun i => decide (i = 2)
  have hy0 : y0 ∈ zeckAdic := ⟨rfl, rfl, fun _ => Or.inl rfl⟩
  have hy1 : y1 ∈ zeckAdic := by
    refine ⟨rfl, rfl, fun i => ?_⟩
    simp only [y1, decide_eq_false_iff_not]
    omega
  have hc0 : cyl 1 y0 = {x | x 2 = false} := by
    ext x
    simp [cyl, y0]
  have hc1 : cyl 1 y1 = {x | x 2 = true} := by
    ext x
    simp [cyl, y1]
  have hm0 := cyl_mass hX hT (by decide : 1 ≤ 1) hy0
  have hm1 := cyl_mass hX hT (by decide : 1 ≤ 1) hy1
  simp only [hc0, y0, Bool.false_eq_true, ↓reduceIte, pow_one] at hm0
  simp only [hc1, y1, decide_true, ↓reduceIte, Nat.reduceAdd] at hm1
  have h0 := reset hX hT (by decide : 1 ≤ 1) hy0 rfl
  have h1 := reset_one hX hT (by decide : 1 ≤ 1) hy1 (by decide)
  rw [hc0, hm0] at h0
  rw [hc1, hm1] at h1
  have hsplit : μ = μ.restrict {x | x 2 = false} + μ.restrict {x | x 2 = true} := by
    have he : ({x : Word | x 2 = false})ᶜ = {x | x 2 = true} := by ext; simp
    rw [← he]
    exact (Measure.restrict_add_restrict_compl (measurable_digit _ _)).symm
  have ht : shift 1 ∘ tail 0 = tail 1 := by
    funext x i
    simp [shift, tail, Nat.add_assoc]
  constructor
  · conv_lhs => rw [Measure.map_map (measurable_shift _) (measurable_tail _), ht,
      hsplit, Measure.map_add _ _ (measurable_tail _), h0, h1]
  · have hcons (b : Bool) :
        (μ.restrict {x | x 2 = b}).map (tail 0) =
          ((μ.restrict {x | x 2 = b}).map (tail 1)).map (prepend b) := by
      rw [Measure.map_map (measurable_prepend _) (measurable_tail _)]
      apply Measure.map_congr
      apply (ae_restrict_iff' (measurable_digit _ _)).mpr
      filter_upwards [] with x hx
      funext i
      cases i with
      | zero => simpa [tail, prepend] using hx
      | succ i => simp [tail, prepend, Nat.add_assoc]
    calc
      μ.map (tail 0) = (μ.restrict {x | x 2 = false}).map (tail 0) +
          (μ.restrict {x | x 2 = true}).map (tail 0) := by
        conv_lhs => rw [hsplit]
        rw [Measure.map_add _ _ (measurable_tail _)]
      _ = _ := by
        rw [hcons false, hcons true, h0, h1,
          Measure.map_smul _ (measurable_prepend _).aemeasurable,
          Measure.map_smul _ (measurable_prepend _).aemeasurable]

private lemma ratio_identity : Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 2 = 1 := by
  have he : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  rw [he]
  nlinarith [Real.goldenRatio_sq]

private lemma contraction (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) (j : ℕ) {S : Set Word} :
    |((μ.map (tail 0)).map (shift j)).real S -
      (((μ.map (tail 0)).map (prepend false)).map (shift j)).real S| ≤
        (Real.goldenRatio⁻¹ ^ 2) ^ (j + 1) := by
  let ν := μ.map (tail 0)
  let ρ := ν.map (prepend false)
  let q := Real.goldenRatio⁻¹
  let r := q ^ 2
  have hq : 0 < q := inv_pos.mpr Real.goldenRatio_pos
  have hr : 0 ≤ r := sq_nonneg q
  have hqr : q + r = 1 := ratio_identity
  have : IsProbabilityMeasure ν := by infer_instance
  have : IsProbabilityMeasure ρ := by infer_instance
  have := ρ.smul_finite (c := ENNReal.ofReal q) ENNReal.ofReal_ne_top
  have := (ρ.map (prepend true)).smul_finite (c := ENNReal.ofReal r) ENNReal.ofReal_ne_top
  obtain ⟨hs, hc⟩ := first_law hX hT
  change ν.map (shift 1) = ENNReal.ofReal q • ν + ENNReal.ofReal r • ρ at hs
  change ν = ENNReal.ofReal q • ρ + ENNReal.ofReal r • ρ.map (prepend true) at hc
  have hdrop : ρ.map (shift 1) = ν := by
    rw [Measure.map_map (measurable_shift _) (measurable_prepend _)]
    have he : shift 1 ∘ prepend false = (id : Word → Word) := by
      funext x i
      simp [shift, prepend]
    rw [he, Measure.map_id]
  have hshift (j : ℕ) : shift j ∘ shift 1 = shift (j + 1) := by
    funext x i
    simp [shift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have h0 : |ν.real S - ρ.real S| ≤ r := by
    have he : ν.real S = q * ρ.real S + r * (ρ.map (prepend true)).real S := by
      rw [hc, measureReal_add_apply, measureReal_ennreal_smul_apply,
        measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hr]
    have ht : IsProbabilityMeasure (ρ.map (prepend true)) :=
      by infer_instance
    have ha : |(ρ.map (prepend true)).real S - ρ.real S| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [measureReal_nonneg (μ := ρ) (s := S),
        measureReal_nonneg (μ := ρ.map (prepend true)) (s := S),
        measureReal_le_one (μ := ρ) (s := S),
        measureReal_le_one (μ := ρ.map (prepend true)) (s := S)]
    have hid : ν.real S - ρ.real S = r * ((ρ.map (prepend true)).real S - ρ.real S) := by
      rw [he, show q = 1 - r by linarith]
      ring
    rw [hid, abs_mul, abs_of_nonneg hr]
    nlinarith
  change |(ν.map (shift j)).real S - (ρ.map (shift j)).real S| ≤ r ^ (j + 1)
  induction j with
  | zero =>
    have hz : shift 0 = (id : Word → Word) := by funext x i; simp [shift]
    rw [hz, Measure.map_id, Measure.map_id]
    simpa using h0
  | succ j ih =>
    have := (ν.map (shift j)).smul_finite (c := ENNReal.ofReal q) ENNReal.ofReal_ne_top
    have := (ρ.map (shift j)).smul_finite (c := ENNReal.ofReal r) ENNReal.ofReal_ne_top
    have heν : ν.map (shift (j + 1)) =
        ENNReal.ofReal q • ν.map (shift j) + ENNReal.ofReal r • ρ.map (shift j) := by
      rw [← hshift, ← Measure.map_map (measurable_shift _) (measurable_shift _), hs,
        Measure.map_add _ _ (measurable_shift _),
        Measure.map_smul _ (measurable_shift _).aemeasurable,
        Measure.map_smul _ (measurable_shift _).aemeasurable]
    have heρ : ρ.map (shift (j + 1)) = ν.map (shift j) := by
      rw [← hshift, ← Measure.map_map (measurable_shift _) (measurable_shift _), hdrop]
    have he : (ν.map (shift (j + 1))).real S - (ρ.map (shift (j + 1))).real S =
        -r * ((ν.map (shift j)).real S - (ρ.map (shift j)).real S) := by
      rw [heν, heρ, measureReal_add_apply, measureReal_ennreal_smul_apply,
        measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hr]
      rw [show q = 1 - r by linarith]
      ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg hr, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hr]

private lemma past_comap {p : ℕ} {A : Set Word}
    (hA : MeasurableSet[⨆ j ∈ Finset.Icc 1 p,
      MeasurableSpace.comap (fun x : Word => x (j + 1)) inferInstance] A) :
    MeasurableSet[MeasurableSpace.comap (projection p) inferInstance] A := by
  apply (show (⨆ j ∈ Finset.Icc 1 p,
    MeasurableSpace.comap (fun x : Word => x (j + 1)) inferInstance) ≤
      MeasurableSpace.comap (projection p) inferInstance from ?_) A hA
  refine iSup_le fun j => iSup_le fun hj => ?_
  obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
  have he : @Measurable Word Bool (MeasurableSpace.comap (projection p) inferInstance)
      inferInstance (fun x => x (j + 1)) := by
    have h := (measurable_pi_apply (⟨j - 1, by omega⟩ : Fin p)).comp
      (comap_measurable (projection p))
    convert h using 1
    funext x
    simp [projection, show j - 1 + 2 = j + 1 by omega]
  exact he.comap_le

private lemma future_comap {p k : ℕ} (hk : 1 ≤ k) {B : Set Word}
    (hB : MeasurableSet[⨆ (j : ℕ) (_ : k + p ≤ j),
      MeasurableSpace.comap (fun x : Word => x (j + 1)) inferInstance] B) :
    MeasurableSet[MeasurableSpace.comap (tail (p + k - 1)) inferInstance] B := by
  apply (show (⨆ (j : ℕ) (_ : k + p ≤ j),
    MeasurableSpace.comap (fun x : Word => x (j + 1)) inferInstance) ≤
      MeasurableSpace.comap (tail (p + k - 1)) inferInstance from ?_) B hB
  refine iSup_le fun j => iSup_le fun hj => ?_
  have he : @Measurable Word Bool (MeasurableSpace.comap (tail (p + k - 1)) inferInstance)
      inferInstance (fun x => x (j + 1)) := by
    have h := (measurable_pi_apply (j - (p + k))).comp
      (comap_measurable (tail (p + k - 1)))
    convert h using 1
    funext x
    dsimp [tail]
    congr 1
    omega
  exact he.comap_le

private lemma split_real (A : Set Word) (i : ℕ) :
    μ.real (A ∩ {x | x i = false}) + μ.real (A ∩ {x | x i = true}) = μ.real A := by
  have he : A \ {x : Word | x i = true} = A ∩ {x | x i = false} := by
    ext x
    simp
  rw [← he]
  exact measureReal_sdiff_add_inter (measurable_digit _ _)

private lemma bound (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    {A S : Set Word}
    (hA : MeasurableSet[MeasurableSpace.comap (projection p) inferInstance] A)
    (hS : MeasurableSet S) (hA0 : μ A ≠ 0) :
    |(ProbabilityTheory.cond μ A (tail (p + k - 1) ⁻¹' S)).toReal -
        μ.real (tail (p + k - 1) ⁻¹' S)| ≤ 2 / Real.goldenRatio ^ (2 * k) := by
  let B := tail (p + k - 1) ⁻¹' S
  let U := shift (k - 1) ⁻¹' S
  let ν := μ.map (tail 0)
  let ρ := ν.map (prepend false)
  let a := μ.real A
  let a0 := μ.real (A ∩ {x | x (p + 1) = false})
  let a1 := μ.real (A ∩ {x | x (p + 1) = true})
  let t0 := μ.real {x | x (p + 1) = false}
  let t1 := μ.real {x | x (p + 1) = true}
  let u := ν.real U
  let v := ρ.real U
  let r := Real.goldenRatio⁻¹ ^ 2
  have hAm : MeasurableSet A := (measurable_projection _).comap_le A hA
  have hU : MeasurableSet U := hS.preimage (measurable_shift _)
  have he : tail p ⁻¹' U = B := by
    ext x
    change shift (k - 1) (tail p x) ∈ S ↔ tail (p + k - 1) x ∈ S
    have hx : shift (k - 1) (tail p x) = tail (p + k - 1) x := by
      funext i
      dsimp [tail, shift]
      congr 1
      omega
    rw [hx]
  have hAB : μ.real (A ∩ B) = a0 * u + a1 * v := by
    simpa only [he] using mixture hX hT hp hA hU
  have hB : μ.real B = t0 * u + t1 * v := by
    simpa only [he, Set.univ_inter] using
      mixture hX hT hp (A := Set.univ) MeasurableSet.univ hU
  have ha : a0 + a1 = a := split_real A (p + 1)
  have ht : t0 + t1 = 1 := by
    simpa only [Set.univ_inter, probReal_univ] using split_real (μ := μ) Set.univ (p + 1)
  have he1 : a1 = a - a0 := by linarith
  have he2 : t1 = 1 - t0 := by linarith
  have hid : μ.real (A ∩ B) - a * μ.real B = (a0 - a * t0) * (u - v) := by
    rw [hAB, hB, he1, he2]
    ring
  have hcoeff : |a0 - a * t0| ≤ a := by
    have ha0 : 0 ≤ a0 := measureReal_nonneg
    have ha0a : a0 ≤ a := measureReal_mono Set.inter_subset_left
    have ht0 : 0 ≤ t0 := measureReal_nonneg
    have ht01 : t0 ≤ 1 := measureReal_le_one
    have haa : 0 ≤ a := measureReal_nonneg
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg haa ht0,
      mul_le_mul_of_nonneg_left ht01 haa]
  have hdiff : |u - v| ≤ r ^ k := by
    have h := contraction hX hT (k - 1) (S := S)
    rw [Nat.sub_add_cancel hk] at h
    dsimp only [u, v, ν, ρ, U, r]
    simpa only [measureReal_def, Measure.map_apply (measurable_shift _) hS] using h
  have hjoint : |μ.real (A ∩ B) - a * μ.real B| ≤ a * r ^ k := by
    rw [hid, abs_mul]
    exact mul_le_mul hcoeff hdiff (abs_nonneg _) measureReal_nonneg
  have hmul := ProbabilityTheory.cond_mul_eq_inter hAm B μ
  have hmulr := congrArg ENNReal.toReal hmul
  simp only [ENNReal.toReal_mul] at hmulr
  have hfactor : |μ.real (A ∩ B) - a * μ.real B| =
      a * |(ProbabilityTheory.cond μ A B).toReal - μ.real B| := by
    change |(μ (A ∩ B)).toReal - (μ A).toReal * (μ B).toReal| = _
    rw [← hmulr, mul_comm _ (μ A).toReal, ← mul_sub, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
    rfl
  have hapos : 0 < a := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hfinal : |(ProbabilityTheory.cond μ A B).toReal - μ.real B| ≤ r ^ k := by
    rw [hfactor] at hjoint
    nlinarith
  have hratio : 2 / Real.goldenRatio ^ (2 * k) = 2 * r ^ k := by
    dsimp [r]
    simp only [div_eq_mul_inv, inv_pow, pow_mul]
  rw [hratio]
  exact hfinal.trans (by nlinarith [pow_nonneg (sq_nonneg Real.goldenRatio⁻¹) k])

end Helpers

/-- **Mixing of the Zeckendorf digits under the invariant measure.** Let
$\mathbb{X} \subseteq \{0,1\}^{\mathbb{N}}$ be the set of Zeckendorf-adic integers (sequences
with $x_0 = x_1 = 0$ and no two consecutive ones), let $T$ be the Zeckendorf odometer, and let
$\varphi$ be the golden ratio. Let $\mu$ be a probability measure on $\{0,1\}^{\mathbb{N}}$ with
$\mu(\mathbb{X}^c) = 0$ that is preserved by $T$, and let $k, p \ge 1$. Let $A$ be a set that is
measurable for the $\sigma$-algebra generated by the digits $x_2, \dots, x_{p+1}$, with
$\mu(A) > 0$, and let $B$ be a set that is measurable for the $\sigma$-algebra generated by the
digits $x_j$ with $j \ge k + p + 1$. Then $|\mu(B \mid A) - \mu(B)| \le 2/\varphi^{2k}$.

For the coordinate process $X_j = x_{j+1}$ ($j \ge 1$) this bounds every term in the supremum
that defines the $\phi$-mixing coefficient $\phi(k)$, so $\phi(k) \le 2/\varphi^{2k}$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 19 (`jis-2024-24.3.2-prop-19`). -/
public theorem zeckOdometer_invariant_measure_phi_mixing (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) {A B : Set (ℕ → Bool)}
    (hA : MeasurableSet[⨆ j ∈ Finset.Icc 1 p,
      MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance] A)
    (hB : MeasurableSet[⨆ (j : ℕ) (_ : k + p ≤ j),
      MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance] B)
    (hA0 : μ A ≠ 0) :
    |(ProbabilityTheory.cond μ A B).toReal - (μ B).toReal| ≤ 2 / Real.goldenRatio ^ (2 * k)
     := by
  have hAp := past_comap hA
  have hBp := future_comap hk hB
  obtain ⟨S, hS, he⟩ := MeasurableSpace.measurableSet_comap.mp hBp
  rw [← he]
  exact bound hX hT hp hk hAp hS hA0



end

end MetaMathlibExt
