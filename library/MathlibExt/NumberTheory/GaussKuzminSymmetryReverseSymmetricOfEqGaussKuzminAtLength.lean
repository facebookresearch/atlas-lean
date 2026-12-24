/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import MathlibExt.NumberTheory.GaussKuzminSymmetry
public import MathlibExt.NumberTheory.GaussKuzminFundamentalIntervals
public import MathlibExt.NumberTheory.GaussKuzminCharacterization
public import MathlibExt.NumberTheory.GaussKuzminSymmetryNontrivialSymmetryLengthThreeAndInfinite
public import MathlibExt.NumberTheory.GaussKuzminSymmetryStablePlusNontrivialSymmetry
public import MathlibExt.NumberTheory.GaussKuzminMassReversal
public import MathlibExt.NumberTheory.GaussKuzminSymmetryExistsReverseSymmetricDensityNeGaussKuzmin

import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Reversal symmetry from agreement at a fixed length

This module proves `MetaMathlibExt.reverse_symmetric_of_eq_gaussKuzmin_at_length`.
-/

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory Filter Topology Real

section Helpers

private theorem measurable_digit (n : ℕ) (k : ℝ) :
    MeasurableSet {x : ℝ | (GenContFract.of x).partDens.get? n = some k} := by
  induction n with
  | zero =>
    have heq : {x : ℝ | (GenContFract.of x).partDens.get? 0 = some k} =
        {x | Int.fract x ≠ 0} ∩ {x | ((⌊(Int.fract x)⁻¹⌋ : ℤ) : ℝ) = k} := by
      ext x
      by_cases hx : Int.fract x = 0
      · obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨⌊x⌋, by
          have h := Int.floor_add_fract x
          rw [hx] at h
          simpa using h.symm⟩
        simp [GenContFract.partDens, GenContFract.of_s_of_int,
          Stream'.Seq.map_get?, Stream'.Seq.get?_nil]
      · have h := GenContFract.of_s_head (K := ℝ) (v := x) hx
        change (GenContFract.of x).s.get? 0 = _ at h
        simp [GenContFract.partDens, Stream'.Seq.map_get?, h, hx]
    rw [heq]
    exact (measurableSet_eq_fun measurable_fract measurable_const).compl.inter
      (measurableSet_eq_fun ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (Int.measurable_floor.comp measurable_fract.inv))
        measurable_const)
  | succ n ih =>
    have heq : {x : ℝ | (GenContFract.of x).partDens.get? (n + 1) = some k} =
        (fun x : ℝ => (Int.fract x)⁻¹) ⁻¹'
          {x | (GenContFract.of x).partDens.get? n = some k} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, GenContFract.partDens,
        Stream'.Seq.map_get?, GenContFract.of_s_succ]
    rw [heq]
    exact ih.preimage measurable_fract.inv

private theorem cylinder_measurable (a : List ℕ) : MeasurableSet (cfCylinder a) := by
  have heq : cfCylinder a = Set.Ico 0 1 ∩
      ⋂ i : Fin a.length, {x : ℝ | (GenContFract.of x).partDens.get? i = some (a[i] : ℝ)} := by
    ext x
    simp [cfCylinder, Fin.forall_iff]
  rw [heq]
  exact measurableSet_Ico.inter (MeasurableSet.iInter fun i => measurable_digit i (a[i] : ℝ))

private theorem cylinder_subset (a : List ℕ) : cfCylinder a ⊆ Set.Ico 0 1 :=
  fun _ hx => hx.1

private theorem cylinder_prefix (a b : List ℕ) (hlen : a.length ≤ b.length) :
    cfCylinder b ⊆ cfCylinder a ∨ Disjoint (cfCylinder a) (cfCylinder b) := by
  by_cases htake : b.take a.length = a
  · left
    intro x hx
    refine ⟨hx.1, fun i hi => ?_⟩
    have hib : i < b.length := lt_of_lt_of_le hi hlen
    have htake_len : (b.take a.length).length = a.length := by
      simp [Nat.min_eq_left hlen]
    have hit : i < (b.take a.length).length := by omega
    have hget : (b.take a.length)[i]'hit = b[i] := List.getElem_take
    simp only [htake] at hget
    rw [hx.2 i hib, hget]
  · right
    rw [Set.disjoint_left]
    intro x hxa hxb
    apply htake
    apply List.ext_getElem
    · simp [Nat.min_eq_left hlen]
    · intro i hi hj
      have hib : i < b.length := lt_of_lt_of_le hj hlen
      have heq := (hxa.2 i hj).symm.trans (hxb.2 i hib)
      have hd : a[i] = b[i] := Nat.cast_inj.mp (Option.some.inj heq)
      simpa [List.getElem_take] using hd.symm

private theorem cylinders_disjoint (a b : List ℕ) (hlen : a.length = b.length)
    (hne : a ≠ b) : Disjoint (cfCylinder a) (cfCylinder b) := by
  rcases cylinder_prefix a b hlen.le with _ | hd
  · rw [Set.disjoint_left]
    intro x hxa hxb
    apply hne
    apply List.ext_getElem hlen
    intro i hi hj
    exact Nat.cast_inj.mp (Option.some.inj ((hxa.2 i hi).symm.trans (hxb.2 i hj)))
  · exact hd

private noncomputable def referenceMeasure : Measure ℝ :=
  (volume.restrict (Set.Ico 0 1)).withDensity
    (fun x => ENNReal.ofReal ((1 / (1 + x)) / log 2))

private theorem density_integrable :
    IntegrableOn (fun x : ℝ => (1 / (1 + x)) / log 2) (Set.Icc 0 1) := by
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.div_const
  apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
  intro x hx
  change 1 + x ≠ 0
  linarith [hx.1]

private theorem reference_apply (s : Set ℝ) (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ico 0 1) :
    referenceMeasure s = ENNReal.ofReal ((∫ x in s, 1 / (1 + x)) / log 2) := by
  rw [referenceMeasure, withDensity_apply _ hs,
    Measure.restrict_restrict_of_subset hsub]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div]
  · exact density_integrable.mono_set (hsub.trans Set.Ico_subset_Icc_self)
  · filter_upwards [ae_restrict_mem hs] with x hx
    have hx0 := (hsub hx).1
    exact div_nonneg (by positivity) (Real.log_pos one_lt_two).le

private theorem reference_probability : IsProbabilityMeasure referenceMeasure := by
  have hI : referenceMeasure (Set.Ico 0 1) = 1 := by
    rw [reference_apply _ measurableSet_Ico (fun _ h => h)]
    have hint : (∫ x in Set.Ico (0 : ℝ) 1, 1 / (1 + x)) = log 2 := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + x)) x := by
        intro x hx
        have hx0 : 0 ≤ x := (Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one) ▸ hx).1
        simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log
          (by linarith [hx0] : (1 : ℝ) + x ≠ 0)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · norm_num
      · apply ContinuousOn.intervalIntegrable
        apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
        intro x hx
        have hx0 : 0 ≤ x := (Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one) ▸ hx).1
        change 1 + x ≠ 0
        linarith [hx0]
    rw [hint, div_self (ne_of_gt (Real.log_pos one_lt_two))]
    simp
  constructor
  calc
    referenceMeasure Set.univ = referenceMeasure (Set.Ico 0 1) := by
      rw [referenceMeasure, withDensity_apply _ MeasurableSet.univ,
        withDensity_apply _ measurableSet_Ico]
      simp only [Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ico,
        Set.inter_self]
    _ = 1 := hI

private theorem reference_cylinder (a : List ℕ) :
    referenceMeasure (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a) :=
  reference_apply _ (cylinder_measurable a) (cylinder_subset a)

private theorem exists_full_string (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : x ∉ Set.range (fun q : ℚ => (q : ℝ))) (N : ℕ) :
    ∃ a : List ℕ, (∀ t ∈ a, 0 < t) ∧ a.length = N ∧ x ∈ cfCylinder a := by
  have hd (i : ℕ) : ∃ t : ℕ, 0 < t ∧
      (GenContFract.of x).partDens.get? i = some (t : ℝ) := by
    have hnone : (GenContFract.of x).partDens.get? i ≠ none := by
      intro hn
      have ht : (GenContFract.of x).Terminates :=
        ⟨i, (GenContFract.terminatedAt_iff_partDen_none).2 hn⟩
      obtain ⟨q, hq⟩ := GenContFract.exists_rat_eq_of_terminates ht
      exact hirr ⟨q, hq.symm⟩
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hnone
    obtain ⟨z, hz⟩ := GenContFract.exists_int_eq_of_partDen hr
    have hz1 : (1 : ℝ) ≤ z := hz ▸ GenContFract.of_one_le_get?_partDen hr
    have hzpos : 0 < z := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hz1)
    refine ⟨z.toNat, by omega, ?_⟩
    have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have hzreal : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hzn
    rw [hr, hz, hzreal]
  choose d hpos hdig using hd
  refine ⟨List.ofFn (fun i : Fin N => d i), ?_, by simp, hx, ?_⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact hpos i
  · intro i hi
    simpa using hdig i

private theorem reference_full (N : ℕ) :
    (⋃ a : {a : List ℕ // (∀ t ∈ a, 0 < t) ∧ a.length = N}, cfCylinder a.val)
      ∈ ae referenceMeasure := by
  have hrat : volume (Set.range (fun q : ℚ => (q : ℝ))) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hac := withDensity_absolutelyContinuous
    (volume.restrict (Set.Ico (0 : ℝ) 1))
    (fun x => ENNReal.ofReal ((1 / (1 + x)) / log 2))
  have hsupport : ∀ᵐ x ∂referenceMeasure, x ∈ Set.Ico (0 : ℝ) 1 :=
    hac.ae_le (ae_restrict_mem measurableSet_Ico)
  have hnonrat : ∀ᵐ x ∂referenceMeasure,
      x ∉ Set.range (fun q : ℚ => (q : ℝ)) := by
    have hv : ∀ᵐ x ∂volume, x ∉ Set.range (fun q : ℚ => (q : ℝ)) := by
      apply ae_iff.mpr
      have hset : {x : ℝ | ¬x ∉ Set.range (fun q : ℚ => (q : ℝ))} =
          Set.range (fun q : ℚ => (q : ℝ)) := by
        ext x
        simp
      rw [hset]
      exact hrat
    exact (hac.trans Measure.absolutelyContinuous_restrict).ae_le hv
  filter_upwards [hsupport, hnonrat] with x hx hxr
  obtain ⟨a, ha, hlen, hxa⟩ := exists_full_string x hx hxr N
  exact Set.mem_iUnion.mpr ⟨⟨a, ha, hlen⟩, hxa⟩

private theorem agreement_short (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ)
    (hμ : ∀ a : List ℕ, (∀ t ∈ a, 0 < t) → a.length = N →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a))
    (a : List ℕ) (hlen : a.length ≤ N) :
    μ (cfCylinder a) = referenceMeasure (cfCylinder a) := by
  let := reference_probability
  let D := {b : List ℕ // (∀ t ∈ b, 0 < t) ∧ b.length = N}
  let C : D → Set ℝ := fun b => cfCylinder b.val
  have hm (b : D) : MeasurableSet (C b) := cylinder_measurable b.val
  have hd : Pairwise (fun b c => Disjoint (C b) (C c)) := by
    intro b c hbc
    exact cylinders_disjoint b.val c.val (b.property.2.trans c.property.2.symm)
      (fun h => hbc (Subtype.ext h))
  have he (b : D) : μ (C b) = referenceMeasure (C b) :=
    (hμ b.val b.property.1 b.property.2).trans (reference_cylinder b.val).symm
  have hν : (⋃ b, C b) ∈ ae referenceMeasure := reference_full N
  have hμfull : (⋃ b, C b) ∈ ae μ := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hm)).2
    rw [measure_iUnion hd hm]
    simp_rw [he]
    rw [← measure_iUnion hd hm]
    exact (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hm)).1 hν
  have hinter (ρ : Measure ℝ) (hρ : (⋃ b, C b) ∈ ae ρ) :
      ρ (cfCylinder a) = ρ (⋃ b, C b ∩ cfCylinder a) := by
    apply measure_congr
    filter_upwards [hρ] with x hx
    simp only [Set.mem_iUnion] at hx
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => hx.imp (fun _ hb => ⟨hb, h⟩), fun ⟨_, _, h⟩ => h⟩
  rw [hinter μ hμfull, hinter referenceMeasure hν]
  rw [measure_iUnion (hd.mono fun _ _ h => h.mono Set.inter_subset_left
    Set.inter_subset_left) (fun b => (hm b).inter (cylinder_measurable a)),
    measure_iUnion (hd.mono fun _ _ h => h.mono Set.inter_subset_left
    Set.inter_subset_left) (fun b => (hm b).inter (cylinder_measurable a))]
  apply tsum_congr
  intro b
  rcases cylinder_prefix a b.val (by rw [b.property.2]; exact hlen) with hsub | hdisj
  · rw [Set.inter_eq_left.mpr hsub, he]
  · rw [hdisj.symm.inter_eq]
    simp

end Helpers

/-- **Reversal symmetry from agreement with the Gauss–Kuzmin measure.** Let $\mu$ be a probability
measure on $\mathbb{R}$ and let $N \ge 1$. For a string $a$ of positive integers write $I(a)$ for
its fundamental interval, $P_{GK}(a)$ for its Gauss–Kuzmin measure and $a^{\mathrm{rev}}$ for its
reverse. If $\mu(I(a)) = P_{GK}(a)$ for every string $a$ of exactly $N$ positive integers, then
$\mu(I(a)) = \mu(I(a^{\mathrm{rev}}))$ for every string $a$ of at most $N$ positive integers.

Source: Shreyas Singh, Zhuo Zhang and AJ Hildebrand, *An Elementary Characterization of the
Gauss-Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), Article A89,
Lemma 4.1 (`integers-2025-A89-lem-4-1`). -/
public theorem reverse_symmetric_of_eq_gaussKuzmin_at_length (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (N : ℕ) (hN : 1 ≤ N)
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = N →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length ≤ N → μ (cfCylinder a) = μ (cfCylinder a.reverse)
    := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hN))
  intro a ha hlen
  have hnr : a.reverse.length ≤ K + 1 := by simpa using hlen
  rw [agreement_short μ (K + 1) hμ a hlen, agreement_short μ (K + 1) hμ a.reverse hnr,
    reference_cylinder, reference_cylinder, gaussKuzminMass_reverse a ha]

end

end MetaMathlibExt
