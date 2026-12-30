/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCTADBoundaryScan
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.MeasureTheory.Measure.Lebesgue.AreaBySections
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.ContinuousPathConvergence
import MathlibExt.Probability.Donsker
import MathlibExt.Probability.Statistics.FunctionalDelta

/-!
# Gaussian-field limit of the maximal TAD boundary scan

For i.i.d. counts with finite positive variance, the maximal scan statistic converges in
distribution to the supremum of the Gaussian scan over the open trimmed interval.

Order the cells of the triangle by columns and by rows. In each order the sums used by the
scan are partial sums, so Donsker's theorem gives tightness of both paths. Intersection
areas determine their joint Gaussian limit. Finally, continuity away from the ends of the
unit interval lets us pass from the moving grid of admissible cuts to the supremum.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset intervalIntegral
open scoped ENNReal NNReal RealInnerProductSpace

namespace WantedExt.Biology.HiCTADBoundaryScanWanted

open Domains.Biology.Omics.HiCTADBoundaryScan

-- Bounding both coordinates gives a family of cuts closed under intersection.
-- Their normalized cardinalities will supply the covariance entries.
private def cutCells (a b : ℕ) : Finset (ℕ × ℕ) :=
  (upperTriangle b).filter (fun p => p.1 ≤ a)

private lemma mem_cutCells {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ cutCells a b ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.1 ≤ a := by
  simp only [cutCells, upperTriangle, mem_filter, mem_product, mem_Icc]
  omega

private lemma cutCells_inter (a b c d : ℕ) :
    cutCells a b ∩ cutCells c d = cutCells (min a c) (min b d) := by
  ext p
  simp only [Finset.mem_inter, mem_cutCells, le_min_iff]
  tauto

private lemma cutCells_eq_sdiff (a b : ℕ) :
    cutCells a b = upperTriangle b \ secondDomain b a := by
  ext p
  simp only [mem_cutCells, Finset.mem_sdiff, secondDomain, upperTriangle, mem_filter,
    mem_product, mem_Icc]
  omega

private lemma cutCells_card (a b : ℕ) :
    ((cutCells a b).card : ℝ) = (b * (b + 1) - ((b - a : ℕ) : ℝ) * ((b - a : ℕ) + 1)) / 2 := by
  have hsub : secondDomain b a ⊆ upperTriangle b := fun _ hp => (mem_filter.1 hp).1
  have hsum : ((upperTriangle b \ secondDomain b a).card : ℝ) + (secondDomain b a).card =
      (upperTriangle b).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  rw [← cutCells_eq_sdiff, card_upperTriangle] at hsum
  by_cases hab : a ≤ b
  · rw [card_secondDomain hab, ← Nat.cast_sub hab] at hsum
    linarith
  · have hrem : secondDomain b a = ∅ := by
      ext p
      simp only [secondDomain, upperTriangle, mem_filter, mem_product, mem_Icc,
        Finset.notMem_empty, iff_false]
      omega
    rw [hrem, Finset.card_empty, Nat.cast_zero, add_zero] at hsum
    simpa [Nat.sub_eq_zero_of_le (by omega : b ≤ a)] using hsum

private def cutRegion (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.1 ≤ a}

private lemma isClosed_cutRegion (a b : ℝ) : IsClosed (cutRegion a b) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_fst continuous_const)))

private lemma cutRegion_inter (a b c d : ℝ) :
    cutRegion a b ∩ cutRegion c d = cutRegion (min a c) (min b d) := by
  ext p
  simp only [cutRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff]
  tauto

private lemma volume_cutRegion {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (cutRegion a b) = (b ^ 2 - (max (b - a) 0) ^ 2) / 2 := by
  let c := min a b
  have hc : 0 ≤ c := le_min ha hb
  have hcb : c ≤ b := min_le_right _ _
  have hvol := volume_eq_ofReal_intervalIntegral_of_sections
    (isClosed_cutRegion a b).measurableSet continuous_id (continuous_const (y := b)) hc
    (fun x hx y hy => ⟨hx.1.le, hy.1.le, hy.2.le, hx.2.le.trans (min_le_left _ _)⟩)
    (fun x hx y hy => ⟨hy.2.1, hy.2.2.1⟩)
    (fun x hx => Set.eq_empty_iff_forall_notMem.2 fun y hy =>
      hx ⟨hy.1, le_min hy.2.2.2 (hy.2.1.trans hy.2.2.1)⟩)
  simp only [id_eq] at hvol
  have hInt : (∫ x in (0 : ℝ)..c, max (b - x) 0) = b * c - c ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => b - x) (fun x hx => by
      rw [Set.uIcc_of_le hc] at hx
      exact max_eq_left (sub_nonneg.mpr (hx.2.trans hcb)))]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => b) (g := fun x : ℝ => x)
      intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp
    ring
  have hnn : 0 ≤ b * c - c ^ 2 / 2 := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hcb), sq_nonneg c]
  rw [measureReal_def, hvol, hInt, ENNReal.toReal_ofReal hnn]
  have he : max (b - a) 0 = b - c := by
    rcases le_total a b with hab | hba
    · simp [c, min_eq_left hab, max_eq_left (sub_nonneg.mpr hab)]
    · simp [c, min_eq_right hba, max_eq_right (sub_nonpos.mpr hba)]
  rw [he]
  ring

private lemma tendsto_floor_mul_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * t⌋₊ : ℝ) / n) atTop (𝓝 t) := by
  have h := (tendsto_nat_floor_mul_div_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => (⌊t * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 t) at h
  simpa only [mul_comm t] using h

private lemma tendsto_cutCells_card
    {a b : ℕ → ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 s))
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n => ((cutCells (a n) (b n)).card : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (volume.real (cutRegion s t))) := by
  have hdiff := (hb.sub ha).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  rw [volume_cutRegion hs ht]
  have h := ((hb.mul (hb.add hi)).sub (hdiff.mul (hdiff.add hi))).div_const 2
  simp only [add_zero, ← sq] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : max ((b n : ℝ) / n - (a n : ℝ) / n) 0 =
      ((b n - a n : ℕ) : ℝ) / n := by
    by_cases hab : a n ≤ b n
    · have hab' : (a n : ℝ) ≤ b n := Nat.cast_le.mpr hab
      rw [max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right hab' hn'.le)),
        Nat.cast_sub hab, sub_div]
    · have hba : b n ≤ a n := by omega
      have hba' : (b n : ℝ) ≤ a n := Nat.cast_le.mpr hba
      rw [max_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_right hba' hn'.le)),
        Nat.sub_eq_zero_of_le hba, Nat.cast_zero, zero_div]
  change ((b n : ℝ) / n * ((b n : ℝ) / n + 1 / n) -
    max ((b n : ℝ) / n - (a n : ℝ) / n) 0 *
      (max ((b n : ℝ) / n - (a n : ℝ) / n) 0 + 1 / n)) / 2 = _
  rw [he, cutCells_card]
  field_simp

private lemma div_bounds_of_mem_grid {n k m : ℕ} (hn : 0 < n)
    (hm : m ∈ Set.Ioc k (n - k)) :
    (k : ℝ) / n < (m : ℝ) / n ∧ (m : ℝ) / n ≤ 1 - (k : ℝ) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : m + k ≤ n := by
    have hl := hm.1
    have hr := hm.2
    omega
  have hm' : (k : ℝ) < m := Nat.cast_lt.mpr hm.1
  have hle' : (m : ℝ) + k ≤ n := by exact_mod_cast hle
  exact ⟨(div_lt_div_iff_of_pos_right hn').2 hm', by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hn']
    exact hle'⟩

private lemma eventually_floor_mem_grid {ξ : ℕ → ℕ} {δ t : ℝ} (ht₀ : 0 ≤ t)
    (ht : t ∈ Set.Ioo δ (1 - δ))
    (hξ : Tendsto (fun n => (ξ n : ℝ) / n) atTop (𝓝 δ)) :
    ∀ᶠ n in atTop, ⌊(n : ℝ) * t⌋₊ ∈ Set.Ioc (ξ n) (n - ξ n) := by
  have hm := tendsto_floor_mul_div ht₀
  filter_upwards [eventually_gt_atTop (0 : ℕ), hξ.eventually_lt hm ht.1,
    hm.eventually_lt (tendsto_const_nhds.sub hξ) ht.2] with n hn hlo hhi
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo' : ξ n < ⌊(n : ℝ) * t⌋₊ :=
    Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hn').1 hlo)
  have hhi' : (⌊(n : ℝ) * t⌋₊ : ℝ) + ξ n ≤ n := by
    have h := hhi.le
    rwa [le_sub_iff_add_le, ← add_div, div_le_one hn'] at h
  have hsum : ⌊(n : ℝ) * t⌋₊ + ξ n ≤ n := by exact_mod_cast hhi'
  exact ⟨hlo', by omega⟩

-- Interior points can be rounded to grid points. Conversely, maximizers can approach
-- either endpoint, where continuity bounds their limit by the open-interval supremum.
private lemma tendsto_grid_sup {ξ : ℕ → ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hξ : Tendsto (fun n => (ξ n : ℝ) / n) atTop (𝓝 δ))
    {sizes : ℕ → ℕ} (hsize : Tendsto sizes atTop atTop)
    {F : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc δ (1 - δ)))
    (hF : ∀ (ns ms : ℕ → ℕ) {t : ℝ}, t ∈ Set.Icc δ (1 - δ) →
      Tendsto ns atTop atTop →
      Tendsto (fun j => (ms j : ℝ) / sizes (ns j)) atTop (𝓝 t) →
      (∀ᶠ j in atTop, ms j ∈ Set.Ioc (ξ (sizes (ns j))) (sizes (ns j) - ξ (sizes (ns j)))) →
      Tendsto (fun j => F (ns j) (ms j)) atTop (𝓝 (f t))) :
    Tendsto (fun n => sSup (F n '' Set.Ioc (ξ (sizes n)) (sizes n - ξ (sizes n)))) atTop
      (𝓝 (sSup (f '' Set.Ioo δ (1 - δ)))) := by
  let M := sSup (f '' Set.Ioo δ (1 - δ))
  have hab : δ < 1 - δ := by linarith
  have hfinite n : (F n '' Set.Ioc (ξ (sizes n)) (sizes n - ξ (sizes n))).Finite :=
    Set.Finite.image _ (Set.finite_Ioc _ _)
  have hbdd : BddAbove (f '' Set.Ioo δ (1 - δ)) :=
    (isCompact_Icc.image_of_continuousOn hf).bddAbove.mono
      (Set.image_mono Set.Ioo_subset_Icc_self)
  have hbnd : ∀ t ∈ Set.Icc δ (1 - δ), f t ≤ M := by
    intro t ht
    have hcl : t ∈ closure (Set.Ioo δ (1 - δ)) := by rwa [closure_Ioo hab.ne]
    obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hcl
    exact le_of_tendsto ((hf t ht).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hulim, Eventually.of_forall
        fun j => Set.Ioo_subset_Icc_self (hu j)⟩))
      (Eventually.of_forall fun j => le_csSup hbdd ⟨u j, hu j, rfl⟩)
  have hne : ∀ᶠ n in atTop, (Set.Ioc (ξ (sizes n)) (sizes n - ξ (sizes n))).Nonempty :=
    (hsize.eventually (eventually_floor_mem_grid (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by constructor <;> linarith : (1 / 2 : ℝ) ∈ Set.Ioo δ (1 - δ)) hξ)).mono
      (fun _ hn => ⟨_, hn⟩)
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := exists_lt_of_lt_csSup
      ((Set.nonempty_Ioo.2 hab).image f) hx
    have ht₀ : 0 ≤ t := hδ₀.le.trans ht.1.le
    have hmem := hsize.eventually (eventually_floor_mem_grid ht₀ ht hξ)
    have hl := hF id (fun n => ⌊(sizes n : ℝ) * t⌋₊) (Set.Ioo_subset_Icc_self ht)
      tendsto_id ((tendsto_floor_mul_div ht₀).comp hsize) hmem
    filter_upwards [hmem, hl.eventually (lt_mem_nhds hxt)] with n hn hlt
    exact hlt.trans_le (le_csSup (hfinite n).bddAbove ⟨_, hn, rfl⟩)
  · intro x hx
    by_contra! h
    have hbad : ∃ᶠ n in atTop, ∃ m ∈ Set.Ioc (ξ (sizes n)) (sizes n - ξ (sizes n)), x ≤ F n m := by
      refine (h.and_eventually hne).mono fun n ⟨hn, hn'⟩ => ?_
      obtain ⟨_, hm, he⟩ := ((hn'.image (F n)).csSup_mem (hfinite n))
      exact ⟨_, hm, he ▸ hn⟩
    have hb : ∀ k : ℕ, ∃ n ≥ k, ∃ m ∈ Set.Ioc (ξ (sizes n)) (sizes n - ξ (sizes n)),
        x ≤ F n m ∧ 0 < sizes n :=
      frequently_atTop.mp (hbad.and_eventually (hsize.eventually (eventually_gt_atTop 0)) |>.mono
        fun n ⟨⟨m, hm, hxm⟩, hn⟩ => ⟨m, hm, hxm, hn⟩)
    choose ns hns ms hms hxms hpos using hb
    let r j := (ms j : ℝ) / sizes (ns j)
    have hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨by positivity,
      (div_bounds_of_mem_grid (hpos j) (hms j)).2.trans
        (sub_le_self _ (by positivity))⟩
    obtain ⟨t, _, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hr
    have hn : Tendsto (ns ∘ φ) atTop atTop :=
      (tendsto_atTop_mono hns tendsto_id).comp hφ.tendsto_atTop
    have ht' : t ∈ Set.Icc δ (1 - δ) := by
      refine ⟨le_of_tendsto_of_tendsto (hξ.comp (hsize.comp hn)) ht
        (Eventually.of_forall fun j => (div_bounds_of_mem_grid (hpos _) (hms _)).1.le),
        le_of_tendsto_of_tendsto ht (tendsto_const_nhds.sub (hξ.comp (hsize.comp hn)))
          (Eventually.of_forall fun j => (div_bounds_of_mem_grid (hpos _) (hms _)).2)⟩
    have hl := hF (ns ∘ φ) (ms ∘ φ) ht' hn ht (Eventually.of_forall (fun j => hms (φ j)))
    have hxt := le_of_tendsto_of_tendsto tendsto_const_nhds hl
      (Eventually.of_forall fun j => hxms (φ j))
    exact (hx.trans_le hxt).not_ge (hbnd t ht')

private lemma mem_triangle {p : ℕ × ℕ} {n : ℕ} :
    p ∈ upperTriangle n ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [upperTriangle, mem_filter, mem_product, mem_Icc]
  omega

private lemma cutCells_columns {m n : ℕ} (hm : m ≤ n) :
    cutCells n m = firstDomain n m := by
  ext p
  simp only [mem_cutCells, firstDomain, mem_filter, mem_triangle]
  omega

private lemma cutCells_rows (m n : ℕ) :
    cutCells m n = firstDomain n m ∪ crossRect n m := by
  ext p
  simp only [mem_cutCells, firstDomain, crossRect, mem_union, mem_filter, mem_triangle]
  omega

private abbrev TriangleIndex := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2}

private abbrev triangleCard (n : ℕ) := (upperTriangle n).card

private lemma triangleCard_succ (n : ℕ) :
    triangleCard (n + 1) = triangleCard n + (n + 1) := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [card_upperTriangle, card_upperTriangle]
  push_cast
  ring

private lemma triangleCard_mono : Monotone triangleCard := by
  intro m n hmn
  exact Finset.card_le_card fun p hp =>
    mem_triangle.2 ⟨(mem_triangle.1 hp).1, (mem_triangle.1 hp).2.1,
      (mem_triangle.1 hp).2.2.trans hmn⟩

private lemma le_triangleCard (n : ℕ) : n ≤ triangleCard n := by
  induction n with
  | zero => omega
  | succ n ih => rw [triangleCard_succ]; omega

private def columnCode (p : ℕ × ℕ) : ℕ := triangleCard (p.2 - 1) + (p.1 - 1)

private lemma columnCode_lt {p : ℕ × ℕ} (hp : 1 ≤ p.1 ∧ p.1 ≤ p.2) {m : ℕ} :
    columnCode p < triangleCard m ↔ p.2 ≤ m := by
  have hstep : triangleCard p.2 = triangleCard (p.2 - 1) + p.2 := by
    have h := triangleCard_succ (p.2 - 1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  constructor
  · intro h
    by_contra! hm
    have hle := triangleCard_mono (show m ≤ p.2 - 1 by omega)
    unfold columnCode at h
    omega
  · intro hm
    apply lt_of_lt_of_le _ (triangleCard_mono hm)
    rw [columnCode, hstep]
    omega

private lemma columnCode_injective :
    Function.Injective (fun p : TriangleIndex => columnCode p) := by
  intro p q h
  have hs : p.1.2 = q.1.2 := by
    have hcol (a b : TriangleIndex) (he : columnCode a = columnCode b) : a.1.2 ≤ b.1.2 :=
      (columnCode_lt a.2).1 (he ▸ (columnCode_lt b.2).2 le_rfl)
    exact le_antisymm (hcol p q h) (hcol q p h.symm)
  apply Subtype.ext
  apply Prod.ext
  · have hp := p.2.1
    have hq := q.2.1
    change triangleCard (p.1.2 - 1) + (p.1.1 - 1) =
      triangleCard (q.1.2 - 1) + (q.1.1 - 1) at h
    rw [hs] at h
    omega
  · exact hs

private lemma image_columnCode (n : ℕ) :
    (upperTriangle n).image columnCode = Finset.range (triangleCard n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
    have h := mem_triangle.1 hp
    exact Finset.mem_range.2 ((columnCode_lt ⟨h.1, h.2.1⟩).2 h.2.2)
  · rw [Finset.card_range, Finset.card_image_of_injOn]
    intro p hp q hq he
    have hp' := mem_triangle.1 hp
    have hq' := mem_triangle.1 hq
    exact congrArg Subtype.val (columnCode_injective
      (a₁ := ⟨p, hp'.1, hp'.2.1⟩) (a₂ := ⟨q, hq'.1, hq'.2.1⟩) he)

private noncomputable def triangleOrder : TriangleIndex ≃ ℕ :=
  Equiv.ofBijective (fun p => columnCode p) ⟨columnCode_injective, by
    intro k
    have hk : k ∈ Finset.range (triangleCard (k + 1)) :=
      Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self k) (le_triangleCard (k + 1)))
    rw [← image_columnCode] at hk
    obtain ⟨p, hp, hcode⟩ := Finset.mem_image.1 hk
    have h := mem_triangle.1 hp
    exact ⟨⟨p, h.1, h.2.1⟩, hcode⟩⟩

private lemma mem_triangleOrder_symm {k n : ℕ} :
    (triangleOrder.symm k).1 ∈ upperTriangle n ↔ k < triangleCard n := by
  have hp := (triangleOrder.symm k).2
  have hc : columnCode (triangleOrder.symm k) = k := triangleOrder.apply_symm_apply k
  rw [mem_triangle]
  have hiff := columnCode_lt (m := n) hp
  rw [hc] at hiff
  exact ⟨fun h => hiff.2 h.2.2, fun h => ⟨hp.1, hp.2, hiff.1 h⟩⟩

private lemma norm_products_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ j ∈ s, ‖a j‖ ≤ 1) (hb : ∀ j ∈ s, ‖b j‖ ≤ 1) :
    ‖(∏ j ∈ s, a j) - ∏ j ∈ s, b j‖ ≤ ∑ j ∈ s, ‖a j - b j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have has := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    have hbs := fun k hk => hb k (Finset.mem_insert_of_mem hk)
    have hbprod : ‖∏ k ∈ s, b k‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hbs
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    calc
      _ = ‖(a j - b j) * (∏ k ∈ s, b k) + a j * ((∏ k ∈ s, a k) - ∏ k ∈ s, b k)‖ := by
        congr 1
        ring
      _ ≤ ‖a j - b j‖ + ∑ k ∈ s, ‖a k - b k‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hbprod
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (ha j (Finset.mem_insert_self _ _))).trans
            (ih has hbs)

-- Compare each characteristic function with a Gaussian of matching variance.
-- The largest coefficient controls the Taylor remainder uniformly across the sum.
private lemma tendsto_weighted_sum
    {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ι → Ω → ℝ} {base : ι} (hY : ∀ j, Measurable (Y j))
    (hind : iIndepFun Y P) (hident : ∀ j, IdentDistrib (Y j) (Y base) P P)
    (hmean : P[Y base] = 0) (hvar : P[Y base ^ 2] = 1)
    (S : ℕ → Finset ι) (a : ℕ → ι → ℝ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j ∈ S n, |a n j| < ε)
    {Z : Ω' → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hv : Tendsto (fun n => ∑ j ∈ S n, a n j ^ 2) atTop (𝓝 (v : ℝ))) :
    TendstoInDistribution (fun n ω => ∑ j ∈ S n, a n j * Y j ω) atTop Z (fun _ => P) P' := by
  let G := gaussianReal 0 1
  have hG0 : G[id] = 0 := integral_id_gaussianReal
  have hG2 : G[id ^ 2] = 1 := by
    have hg := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hg
    simpa [show (∫ x : ℝ, id x ∂gaussianReal 0 1) = 0 from hG0] using hg
  let φ := charFun (P.map (Y base))
  let ψ := charFun G
  have hφψ : (fun x : ℝ => φ x - ψ x) =o[𝓝 0] (fun x : ℝ => x ^ 2) := by
    have ht := (taylor_charFun_two (hY base).aemeasurable hmean hvar).sub
      (taylor_charFun_two aemeasurable_id hG0 hG2)
    simpa [φ, ψ, Measure.map_id, sub_sub_sub_cancel_right] using ht
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (Finset.measurable_sum _ fun j _ => (hY j).const_mul _).aemeasurable)
    hZ.aemeasurable fun t => ?_
  rw [hZ.map_eq]
  have he (n : ℕ) : charFun (P.map fun ω => ∑ j ∈ S n, a n j * Y j ω) t =
      ∏ j ∈ S n, φ (a n j * t) := by
    have hi := hind.comp (fun j x => a n j * x) (fun _ => by fun_prop)
    have hc := congrFun ((hi.restrict (S n)).charFun_map_fun_finsetSum_eq_prod
      (fun j _ => ((hY j).const_mul _).aemeasurable)) t
    simp only [Finset.prod_apply] at hc
    rw [hc]
    apply Finset.prod_congr rfl
    intro j hj
    have hm := charFun_map_mul_comp (μ := P) (hY j).aemeasurable (a n j) t
    simpa [φ, Function.comp_def, (hident j).map_eq] using hm
  simp_rw [he]
  have hEq (x : ℝ) : ψ x = Complex.exp (-(x : ℂ) ^ 2 / 2) := by
    simp [ψ, G, charFun_gaussianReal, neg_div]
  have hprod (n : ℕ) :
      (∏ j ∈ S n, ψ (a n j * t)) =
        Complex.exp (-(t : ℂ) ^ 2 / 2 * (∑ j ∈ S n, a n j ^ 2 : ℝ)) := by
    simp only [hEq, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hconv : Tendsto (fun n => ∏ j ∈ S n, ψ (a n j * t)) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
    simp_rw [hprod, charFun_gaussianReal]
    have hv' := (Complex.continuous_exp.tendsto _).comp (hv.ofReal.const_mul (-(t : ℂ) ^ 2 / 2))
    have heq : (t : ℂ) * (0 : ℝ) * Complex.I - (v : ℝ) * (t : ℂ)^2 / 2 =
        -(t : ℂ)^2 / 2 * (v : ℝ) := by push_cast; ring
    simpa only [heq, Function.comp_def] using hv'
  suffices hdiff : Tendsto (fun n => (∏ j ∈ S n, φ (a n j * t)) -
      ∏ j ∈ S n, ψ (a n j * t)) atTop (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hconv
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply Metric.tendsto_nhds.2
  intro ε hε
  let B := (1 + |(v : ℝ)|) * (1 + t ^ 2)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨r, hr, hrbound⟩ := Metric.mem_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hφψ (show 0 < ε / (2 * B) by positivity))
  have hφ n j : ‖φ (a n j * t)‖ ≤ 1 := by
    have : IsProbabilityMeasure (P.map (Y base)) :=
      ⟨by rw [Measure.map_apply (hY base) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact norm_charFun_le_one _
  filter_upwards [hsmall (r / (1 + |t|)) (by positivity),
    hv.eventually (gt_mem_nhds (show (v : ℝ) < 1 + |(v : ℝ)| by
      linarith [le_abs_self (v : ℝ)]))] with n hn hvn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ∑ j ∈ S n, ‖φ (a n j * t) - ψ (a n j * t)‖ :=
      norm_products_sub_le _ _ _ (fun j _ => hφ n j) (fun j _ => norm_charFun_le_one _)
    _ ≤ ε / (2 * B) * ((∑ j ∈ S n, a n j ^ 2) * t ^ 2) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hmem : a n j * t ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
        have hj' := (lt_div_iff₀ (show 0 < 1 + |t| by positivity)).1 (hn j hj)
        nlinarith [abs_nonneg (a n j)]
      have hb := hrbound hmem
      change ‖φ (a n j * t) - ψ (a n j * t)‖ ≤ ε / (2 * B) * ‖(a n j * t)^2‖ at hb
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow] at hb
      exact hb
    _ ≤ ε / (2 * B) * B := by
      gcongr
      dsimp [B]
      exact mul_le_mul hvn.le (by linarith) (sq_nonneg _) (by positivity)
    _ < ε := by
      calc ε / (2 * B) * B = ε / 2 := by field_simp
        _ < ε := by linarith

private def reflectCell (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p ∈ upperTriangle n then (n + 1 - p.2, n + 1 - p.1) else p

private lemma reflect_inside {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ upperTriangle n) :
    (n + 1 - p.2, n + 1 - p.1) ∈ upperTriangle n := by
  rw [mem_triangle] at hp ⊢
  omega

private lemma reflectCell_involutive (n : ℕ) : Function.Involutive (reflectCell n) := by
  intro p
  by_cases hp : p ∈ upperTriangle n
  · have hinside := reflect_inside hp
    have hbounds := mem_triangle.1 hp
    simp only [reflectCell, hp, ite_true, hinside]
    apply Prod.ext <;> omega
  · simp [reflectCell, hp]

private def reverseRank (N k : ℕ) : ℕ :=
  if k < N then N - 1 - k else k

private lemma reverseRank_involutive (N : ℕ) : Function.Involutive (reverseRank N) := by
  intro k
  by_cases h : k < N
  · have h' : N - 1 - k < N := by omega
    simp only [reverseRank, ite_eq_left h, ite_eq_left h']
    omega
  · simp [reverseRank, h]

private def orientedCut (row : Bool) (n m : ℕ) : Finset (ℕ × ℕ) :=
  if row then cutCells m n else cutCells n m

private def rankCount (row : Bool) (n m : ℕ) : ℕ :=
  if row then triangleCard n - triangleCard (n - m) else triangleCard m

-- Reversing the column order and reflecting the triangle enumerates complete rows first.
-- Both permutations fix the tail so each order still indexes an infinite i.i.d. sequence.
private noncomputable def orderedCell (n : ℕ) (row : Bool) (k : ℕ) : ℕ × ℕ :=
  if row then reflectCell n (triangleOrder.symm (reverseRank (triangleCard n) k)).1
  else (triangleOrder.symm k).1

private lemma orderedCell_injective (n : ℕ) (row : Bool) :
    Function.Injective (orderedCell n row) := by
  have h : Function.Injective (fun k => (triangleOrder.symm k).1) :=
    Subtype.val_injective.comp triangleOrder.symm.injective
  cases row
  · exact h
  · exact (reflectCell_involutive n).injective.comp
      (h.comp (reverseRank_involutive _).injective)

private lemma orderedCell_mem_cut (n m k : ℕ) (row : Bool) (hm : m ≤ n) :
    orderedCell n row k ∈ orientedCut row n m ↔ k < rankCount row n m := by
  cases row
  · have he : cutCells n m = upperTriangle m := by
      ext p
      simp only [mem_cutCells, mem_triangle]
      omega
    simpa only [orderedCell, orientedCut, rankCount, Bool.false_eq_true, ite_false, he]
      using (mem_triangleOrder_symm (k := k) (n := m))
  · simp only [orderedCell, orientedCut, rankCount, ite_true]
    by_cases hk : k < triangleCard n
    · rw [reverseRank, ite_eq_left hk]
      let l := triangleCard n - 1 - k
      let p := (triangleOrder.symm l).1
      have hl : l < triangleCard n := by dsimp [l]; omega
      have hp : p ∈ upperTriangle n := mem_triangleOrder_symm.2 hl
      have hinside := mem_triangle.1 (reflect_inside hp)
      have hp' := mem_triangle.1 hp
      change reflectCell n p ∈ cutCells m n ↔ _
      simp only [reflectCell, hp, ite_true, mem_cutCells, hinside.1, hinside.2.1, hinside.2.2,
        true_and]
      have hcut : p.2 ≤ n - m ↔ l < triangleCard (n - m) := by
        rw [← mem_triangleOrder_symm, mem_triangle]
        exact ⟨fun h => ⟨hp'.1, hp'.2.1, h⟩, fun h => h.2.2⟩
      dsimp [l] at hcut
      omega
    · rw [reverseRank, ite_eq_right hk]
      have hp : (triangleOrder.symm k).1 ∉ upperTriangle n := mt mem_triangleOrder_symm.1 hk
      rw [reflectCell, ite_eq_right hp]
      exact iff_of_false (fun h => hp (mem_filter.1 h).1) (by omega)

private lemma image_orderedCell (n m : ℕ) (row : Bool) (hm : m ≤ n) :
    (Finset.range (rankCount row n m)).image (orderedCell n row) = orientedCut row n m := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    exact (orderedCell_mem_cut n m k row hm).2 (Finset.mem_range.1 hk)
  · intro hp
    have htri : p ∈ upperTriangle n := by
      cases row
      · have hc := mem_cutCells.1 (show p ∈ cutCells n m from hp)
        exact mem_triangle.2 ⟨hc.1, hc.2.1, hc.2.2.1.trans hm⟩
      · exact (mem_filter.1 (show p ∈ cutCells m n from hp)).1
    have hex : ∃ k, orderedCell n row k = p := by
      cases row
      · have h := mem_triangle.1 htri
        exact ⟨triangleOrder ⟨p, h.1, h.2.1⟩, by simp [orderedCell]⟩
      · let q := reflectCell n p
        have hq : q ∈ upperTriangle n := by simpa [q, reflectCell, htri] using reflect_inside htri
        have h := mem_triangle.1 hq
        let k := triangleOrder ⟨q, h.1, h.2.1⟩
        exact ⟨reverseRank (triangleCard n) k, by
          change reflectCell n (triangleOrder.symm (reverseRank (triangleCard n)
            (reverseRank (triangleCard n) k))).1 = p
          rw [reverseRank_involutive _ k]
          simp only [k, Equiv.symm_apply_apply]
          exact reflectCell_involutive n p⟩
    obtain ⟨k, rfl⟩ := hex
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 ((orderedCell_mem_cut n m k row hm).1 hp), rfl⟩

private abbrev UnitInterval := Set.Icc (0 : ℝ) 1

private noncomputable abbrev unit (x : ℝ) : UnitInterval := Set.projIcc 0 1 zero_le_one x

private lemma unit_val {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (unit x).1 = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

private lemma rankCount_le (n m : ℕ) (row : Bool) (hm : m ≤ n) :
    rankCount row n m ≤ triangleCard n := by
  cases row
  · exact triangleCard_mono hm
  · exact Nat.sub_le _ _

private noncomputable def rankTime (row : Bool) (n m : ℕ) : UnitInterval :=
  unit ((rankCount row n m : ℝ) / triangleCard n)

private lemma rankTime_val (n m : ℕ) (row : Bool) (hm : m ≤ n) :
    (rankTime row n m).1 = (rankCount row n m : ℝ) / triangleCard n :=
  unit_val ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (rankCount_le n m row hm))
    (Nat.cast_nonneg _)⟩

open MathlibExt.Probability.DonskerWanted

private noncomputable def orderedWalk {Ω : Type*} (Y : ℕ × ℕ → Ω → ℝ)
    (row : Bool) (n : ℕ) (ω : Ω) : C(UnitInterval, ℝ) :=
  (Real.sqrt (triangleCard n) / n) •
    donskerProcess (triangleCard n) (fun k => Y (orderedCell n row k)) ω

private lemma orderedWalk_apply_grid {Ω : Type*} (Y : ℕ × ℕ → Ω → ℝ)
    (row : Bool) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (ω : Ω) :
    orderedWalk Y row n ω (rankTime row n m) =
      (∑ p ∈ orientedCut row n m, Y p ω) / n := by
  have hp : 0 < triangleCard n := hn.trans_le (le_triangleCard _)
  have he : (triangleCard n : ℝ) * (rankTime row n m).1 = rankCount row n m := by
    rw [rankTime_val n m row hm]
    field_simp
  rw [orderedWalk, ContinuousMap.smul_apply,
    donskerProcess_apply_eq _ _ _ _ hp.ne', he, Nat.floor_natCast]
  simp only [sub_self, mul_zero, ite_self, add_zero, smul_eq_mul]
  rw [← image_orderedCell n m row hm, Finset.sum_image
    (fun _ _ _ _ e => orderedCell_injective n row e)]
  field_simp [Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp)]

private noncomputable def gridFloor (n : ℕ) (t : UnitInterval) : ℕ := ⌊(n : ℝ) * t.1⌋₊

private lemma gridFloor_le (n : ℕ) (t : UnitInterval) : gridFloor n t ≤ n :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n))

private lemma cutCells_subset {n a b : ℕ} (hb : b ≤ n) : cutCells a b ⊆ upperTriangle n :=
  fun _ hp => let h := mem_cutCells.1 hp; mem_triangle.2 ⟨h.1, h.2.1, h.2.2.1.trans hb⟩

private lemma tendsto_cut_inter_card {a b : UnitInterval} {c d : UnitInterval} :
    Tendsto (fun n => ((cutCells (gridFloor n a) (gridFloor n b) ∩
      cutCells (gridFloor n c) (gridFloor n d)).card : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (volume.real (cutRegion a b ∩ cutRegion c d))) := by
  simp_rw [cutCells_inter, cutRegion_inter]
  refine tendsto_cutCells_card (le_min a.2.1 c.2.1) (le_min b.2.1 d.2.1) ?_ ?_
  · refine ((tendsto_floor_mul_div a.2.1).min (tendsto_floor_mul_div c.2.1)).congr ?_
    intro n
    rw [gridFloor, gridFloor, Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]
  · refine ((tendsto_floor_mul_div b.2.1).min (tendsto_floor_mul_div d.2.1)).congr ?_
    intro n
    rw [gridFloor, gridFloor, Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]

-- In a linear combination of cut sums, a cell receives one coefficient for each cut
-- containing it. Expanding the sum of squares therefore counts pairwise intersections.
private lemma finite_cut_sums
    {ι Ω Ω' : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ℕ × ℕ → Ω → ℝ} (hY : ∀ p, Measurable (Y p))
    (hind : iIndepFun Y P) (hident : ∀ p, IdentDistrib (Y p) (Y (1, 1)) P P)
    (hymean : P[Y (1, 1)] = 0) (hyvar : P[Y (1, 1) ^ 2] = 1)
    (a b : ι → UnitInterval) (Z : ι → Ω' → ℝ)
    (hZ : IsGaussianProcess Z P') (hmean : ∀ j, P'[Z j] = 0)
    (hcov : ∀ i j, covariance (Z i) (Z j) P' =
      volume.real (cutRegion (a i) (b i) ∩ cutRegion (a j) (b j))) :
    TendstoInDistribution (fun n ω j =>
      (∑ p ∈ cutCells (gridFloor n (a j)) (gridFloor n (b j)), Y p ω) / n)
      atTop (fun ω j => Z j ω) (fun _ => P) P' := by
  classical
  let fintype : Fintype ι := Fintype.ofFinite ι
  let C n j := cutCells (gridFloor n (a j)) (gridFloor n (b j))
  have hsub n j : C n j ⊆ upperTriangle n := cutCells_subset (gridFloor_le n (b j))
  have hm n j : Measurable (fun ω => (∑ p ∈ C n j, Y p ω) / n) :=
    (Finset.measurable_sum _ fun p _ => hY p).div_const _
  let e : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  have he : Continuous e := PiLp.continuous_toLp 2 (fun _ : ι => ℝ)
  have hz j : AEMeasurable (Z j) P' := (hZ.hasGaussianLaw_eval j).aemeasurable
  suffices h : TendstoInDistribution
      (fun n ω => e (fun j => (∑ p ∈ C n j, Y p ω) / n)) atTop
      (fun ω => e (fun j => Z j ω)) (fun _ => P) P' by
    simpa [e, Function.comp_def] using h.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ))
  refine TendstoInDistribution.of_inner
    (he.measurable.comp_aemeasurable (aemeasurable_pi_iff.2 hz))
    (fun n => (he.measurable.comp (Measurable.of_eval (hm n))).aemeasurable) fun c => ?_
  let d : ι → ℝ := c
  let coeff (n : ℕ) (j : ι) (p : ℕ × ℕ) := if p ∈ C n j then d j / n else 0
  let A (n : ℕ) (p : ℕ × ℕ) := ∑ j, coeff n j p
  let T (ω : Ω') := ∑ j, d j * Z j ω
  have hT : HasGaussianLaw T P' := (hZ.smul d).hasGaussianLaw_fun_sum (I := Finset.univ)
  have hL2 (j : ι) : MemLp (fun ω => d j * Z j ω) 2 P' :=
    (hZ.hasGaussianLaw_eval j).memLp_two.const_mul _
  have hT0 : P'[T] = 0 := by
    change (∫ ω, ∑ j, d j * Z j ω ∂P') = 0
    rw [integral_finsetSum _ fun j _ => (hL2 j).integrable one_le_two]
    apply Finset.sum_eq_zero
    intro j hj
    rw [MeasureTheory.integral_const_mul, hmean j, mul_zero]
  have hlaw : HasLaw T (gaussianReal 0 (variance T P').toNNReal) P' :=
    ⟨hT.aemeasurable, by rw [hT.map_eq_gaussianReal, hT0]⟩
  have hTvar : variance T P' =
      ∑ i, ∑ j, d i * d j * volume.real (cutRegion (a i) (b i) ∩ cutRegion (a j) (b j)) := by
    change variance (fun ω => ∑ j, d j * Z j ω) P' = _
    rw [variance_fun_sum hL2]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
    ring
  have hA0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ upperTriangle n, |A n p| < ε := by
    intro ε hε
    let M : ℝ := ∑ j, |d j|
    have hlim : Tendsto (fun n : ℕ => M / n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn p hp
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hn
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : p ∈ C n j
    · simp [coeff, h, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · simp [coeff, h, div_nonneg (abs_nonneg (d j)) (Nat.cast_nonneg n)]
  have hAvar : Tendsto (fun n => ∑ p ∈ upperTriangle n, A n p ^ 2) atTop
      (𝓝 ((variance T P').toNNReal : ℝ)) := by
    have hnonneg : (0 : ℝ) ≤ variance T P' := variance_nonneg _ _
    rw [Real.coe_toNNReal _ hnonneg, hTvar]
    refine (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      (tendsto_cut_inter_card (a := a i) (b := b i) (c := a j) (d := b j)).const_mul
        (d i * d j)).congr ?_
    intro n
    change (∑ i, ∑ j, d i * d j * (((C n i ∩ C n j).card : ℝ) / (n : ℝ)^2)) =
      ∑ p ∈ upperTriangle n, A n p ^ 2
    symm
    simp only [A, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have heq : (upperTriangle n).filter (fun p => p ∈ C n i ∧ p ∈ C n j) = C n i ∩ C n j := by
      ext p
      simp only [mem_filter, mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨hsub n i h.1, h⟩⟩
    have hterm (p : ℕ × ℕ) : coeff n i p * coeff n j p =
        if p ∈ C n i ∧ p ∈ C n j then d i * d j / (n : ℝ)^2 else 0 := by
      by_cases hi : p ∈ C n i <;> by_cases hj : p ∈ C n j <;>
        simp [coeff, hi, hj, div_mul_div_comm, sq]
    simp only [hterm, ← Finset.sum_filter, heq, Finset.sum_const, nsmul_eq_mul]
    ring
  have hclt := tendsto_weighted_sum hY hind hident hymean hyvar upperTriangle A hA0 hlaw hAvar
  apply hclt.congr
  · intro n
    refine Eventually.of_forall fun ω => ?_
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    change (∑ p ∈ upperTriangle n, A n p * Y p ω) =
      ∑ j, d j * ((∑ p ∈ C n j, Y p ω) / n)
    simp only [A, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_subset (hsub n j)]
    · calc
        _ = ∑ p ∈ C n j, (d j / n) * Y p ω :=
          Finset.sum_congr rfl (fun p hp => by simp [coeff, hp])
        _ = _ := by rw [← Finset.mul_sum]; ring
    · intro p hp hpc
      simp [coeff, hpc]
  · refine Eventually.of_forall fun ω => ?_
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rfl

-- The two clocks give the fractions of triangle area seen at the same boundary.
private noncomputable def clock (row : Bool) (t : UnitInterval) : UnitInterval :=
  unit (if row then 1 - (1 - t.1) ^ 2 else t.1 ^ 2)

private noncomputable def clockInv (row : Bool) (s : UnitInterval) : UnitInterval :=
  unit (if row then 1 - Real.sqrt (1 - s.1) else Real.sqrt s.1)

private lemma clock_val (row : Bool) (t : UnitInterval) :
    (clock row t).1 = if row then 1 - (1 - t.1) ^ 2 else t.1 ^ 2 := by
  refine unit_val ?_
  have hm := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true, Set.mem_Icc] <;>
    constructor <;> nlinarith [t.2.1, t.2.2, sq_nonneg t.1, sq_nonneg (1 - t.1)]

private lemma clockInv_val (row : Bool) (t : UnitInterval) :
    (clockInv row t).1 = if row then 1 - Real.sqrt (1 - t.1) else Real.sqrt t.1 := by
  apply unit_val
  have h₁ : Real.sqrt t.1 ≤ 1 := by simpa using Real.sqrt_le_sqrt t.2.2
  have h₂ : Real.sqrt (1 - t.1) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - t.1 ≤ 1 by linarith [t.2.1])
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true, Set.mem_Icc] <;>
    constructor <;> linarith [Real.sqrt_nonneg t.1, Real.sqrt_nonneg (1 - t.1)]

private lemma clock_clockInv (row : Bool) (t : UnitInterval) :
    clock row (clockInv row t) = t := by
  apply Subtype.ext
  rw [clock_val, clockInv_val]
  cases row
  · simpa only [Bool.false_eq_true, ite_false] using Real.sq_sqrt t.2.1
  · simp [Real.sq_sqrt (sub_nonneg.mpr t.2.2)]

private lemma clockInv_clock (row : Bool) (t : UnitInterval) :
    clockInv row (clock row t) = t := by
  apply Subtype.ext
  rw [clockInv_val, clock_val]
  cases row
  · simpa only [Bool.false_eq_true, ite_false] using Real.sqrt_sq t.2.1
  · simp [Real.sqrt_sq (sub_nonneg.mpr t.2.2)]

private lemma continuous_clockInv (row : Bool) : Continuous (clockInv row) := by
  cases row <;> unfold clockInv <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact continuous_projIcc.comp (Real.continuous_sqrt.comp continuous_subtype_val)
  · exact continuous_projIcc.comp (continuous_const.sub
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)))

private lemma tendsto_triangleCard_div {ι : Type*} {l : Filter ι}
    {ns ms : ι → ℕ} {t : ℝ}
    (hn : Tendsto ns l atTop) (hm : Tendsto (fun j => (ms j : ℝ) / ns j) l (𝓝 t)) :
    Tendsto (fun j => (triangleCard (ms j) : ℝ) / (ns j : ℝ)^2) l (𝓝 (t ^ 2 / 2)) := by
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hn
  have h := (hm.mul (hm.add hi)).div_const 2
  rw [add_zero, ← sq] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  change ((ms j : ℝ) / ns j * ((ms j : ℝ) / ns j + 1 / ns j)) / 2 = _
  rw [card_upperTriangle]
  have hnj : (ns j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  field_simp

private lemma tendsto_rankTime {ι : Type*} {l : Filter ι} {ns ms : ι → ℕ}
    (row : Bool) (t : UnitInterval) (hn : Tendsto ns l atTop)
    (hm : Tendsto (fun j => (ms j : ℝ) / ns j) l (𝓝 t.1))
    (hle : ∀ᶠ j in l, ms j ≤ ns j) :
    Tendsto (fun j => rankTime row (ns j) (ms j)) l (𝓝 (clock row t)) := by
  have ht : Tendsto (fun j => (ns j : ℝ) / ns j) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact (div_self (Nat.cast_ne_zero.mpr hj.ne')).symm
  have hN : Tendsto (fun j => (triangleCard (ns j) : ℝ) / (ns j : ℝ)^2) l (𝓝 (1 / 2)) := by
    simpa only [one_pow] using tendsto_triangleCard_div hn ht
  have hu : Tendsto (fun j => ((ns j - ms j : ℕ) : ℝ) / ns j) l (𝓝 (1 - t.1)) := by
    refine (ht.sub hm).congr' ?_
    filter_upwards [hle] with j hj
    rw [Nat.cast_sub hj, sub_div]
  have hc : Tendsto (fun j => (rankCount row (ns j) (ms j) : ℝ) / (ns j : ℝ)^2)
      l (𝓝 (if row then 1 / 2 - (1 - t.1)^2 / 2 else t.1^2 / 2)) := by
    cases row
    · exact tendsto_triangleCard_div hn hm
    · refine (hN.sub (tendsto_triangleCard_div hn hu)).congr ?_
      intro j
      simp [rankCount, Nat.cast_sub (triangleCard_mono (Nat.sub_le _ _)), sub_div]
  have hmain := hc.div hN (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hcalc :
      (if row then (1 / 2 : ℝ) - (1 - t.1)^2 / 2 else t.1^2 / 2) / (1 / 2) =
        if row then 1 - (1 - t.1)^2 else t.1^2 := by
    cases row <;> simp
    ring
  rw [hcalc] at hmain
  apply (continuous_projIcc.tendsto _).comp
  refine hmain.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  exact div_div_div_cancel_right₀ (a := (rankCount row (ns j) (ms j) : ℝ))
    (b := (triangleCard (ns j) : ℝ)) (by positivity : (ns j : ℝ)^2 ≠ 0)

private def orientedRegion (row : Bool) (s : ℝ) : Set (ℝ × ℝ) :=
  if row then limitFirstDomain s ∪ limitCrossRect s else limitFirstDomain s

private lemma measurable_orientedRegion (row : Bool) (s : ℝ) :
    MeasurableSet (orientedRegion row s) := by
  change MeasurableSet (if row then limitFirstDomain s ∪ limitCrossRect s else limitFirstDomain s)
  have h₁ : MeasurableSet (limitFirstDomain s) := by
    exact ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).measurableSet
  have h₂ : MeasurableSet (limitSecondDomain s) := by
    exact ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).measurableSet
  have hT : MeasurableSet limitTriangle :=
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).measurableSet
  cases row
  · exact h₁
  · exact h₁.union ((hT.diff h₁).diff h₂)

private lemma orientedRegion_subset (row : Bool) (t : UnitInterval) :
    orientedRegion row t ⊆ limitTriangle := by
  have hs : limitFirstDomain t ⊆ limitTriangle := fun _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.trans t.2.2⟩
  cases row
  · exact hs
  · exact Set.union_subset hs (fun _ hp => hp.1.1)

private lemma orientedRegion_ae (row : Bool) (t : UnitInterval) :
    orientedRegion row t =ᵐ[volume]
      cutRegion (if row then t.1 else 1) (if row then 1 else t.1) := by
  cases row
  · apply Filter.Eventually.of_forall
    intro p
    simp only [orientedRegion, Bool.false_eq_true, ite_false, cutRegion,
      limitFirstDomain, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2, (h.2.1.trans h.2.2).trans t.2.2⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  · have hnull : volume ({t.1} ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
    have hne : p.1 ≠ t.1 := by simpa using hp
    simp only [orientedRegion, ite_true, Set.mem_union, limitCrossRect, Set.mem_sdiff]
    constructor
    · rintro (h | ⟨⟨h, h₁⟩, h₂⟩)
      · exact ⟨h.1, h.2.1, h.2.2.trans t.2.2, h.2.1.trans h.2.2⟩
      · refine ⟨h.1, h.2.1, h.2.2, ?_⟩
        by_contra! hh
        exact h₂ ⟨hh.le, h.2.1, h.2.2⟩
    · intro h
      by_cases hp₂ : p.2 ≤ t.1
      · exact Or.inl ⟨h.1, h.2.1, hp₂⟩
      · exact Or.inr ⟨⟨⟨h.1, h.2.1, h.2.2.1⟩, fun hh => hp₂ hh.2.2⟩,
          fun hh => hne (le_antisymm h.2.2.2 hh.1)⟩

private lemma changing_map
    {Ω Ω' E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [MeasurableSpace F] [MetricSpace F] [BorelSpace F]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {U : ℕ → Ω → E} {V : Ω' → E} {g : ℕ → E → F} {f : E → F}
    (h : TendstoInDistribution U atTop V (fun _ => P) Q)
    (hg : ∀ x, Tendsto (fun p : ℕ × E => g p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)))
    (hm : ∀ n, Measurable (g n)) :
    TendstoInDistribution (fun n ω => g n (U n ω)) atTop (fun ω => f (V ω))
      (fun _ => P) Q := by
  have hf : Measurable f := by
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun x => ?_)
    have hprod : Tendsto (fun n : ℕ => (n, x)) atTop (atTop ×ˢ 𝓝 x) :=
      tendsto_id.prodMk tendsto_const_nhds
    exact (hg x).comp hprod
  exact h.extended_comp (D := fun _ => Set.univ) (X₀ := Set.univ)
    (fun x _ => (hg x).mono_left inf_le_left)
    (fun _ => Eventually.of_forall fun _ => Set.mem_univ _) (Eventually.of_forall Set.mem_univ)
    (fun n => (hm n).comp_aemeasurable (h.forall_aemeasurable n))
    (hf.comp_aemeasurable h.aemeasurable_limit)

open scoped MathlibExt.Probability.DonskerWanted

private lemma measurable_walk {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) (N : ℕ) :
    Measurable (donskerProcess N Y) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  by_cases h : N = 0
  · subst N
    simp [donskerProcess]
  · simp only [donskerProcess_apply_eq _ _ _ t h]
    apply Measurable.div_const
    apply Measurable.add
    · exact Finset.measurable_sum _ (fun k _ => hY k)
    · split
      · exact (hY _).mul_const _
      · exact measurable_const

private lemma measurable_orderedWalk {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ × ℕ → Ω → ℝ} (hY : ∀ p, Measurable (Y p)) (row : Bool) (n : ℕ) :
    Measurable (orderedWalk Y row n) := by
  change Measurable (fun ω => (Real.sqrt (triangleCard n) / (n : ℝ)) •
    donskerProcess (triangleCard n) (fun k => Y (orderedCell n row k)) ω)
  exact (continuous_const_smul _).measurable.comp (measurable_walk _ (fun k => hY _) _)

private lemma orderedWalk_tight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ × ℕ → Ω → ℝ} (hY : ∀ p, Measurable (Y p))
    (hind : iIndepFun Y P) (hident : ∀ p, IdentDistrib (Y p) (Y (1, 1)) P P)
    (hL2 : MemLp (Y (1, 1)) 2 P) (hmean : P[Y (1, 1)] = 0)
    (hvar : variance (Y (1, 1)) P = 1) (row : Bool) :
    IsTightMeasureSet (Set.range fun n => P.map (orderedWalk Y row n)) := by
  let R k := Y (orderedCell 0 false k)
  have hR k : Measurable (R k) := hY _
  have hrid k : IdentDistrib (R k) (R 0) P P := (hident _).trans (hident _).symm
  have hR0 := (hident (orderedCell 0 false 0))
  have hm : MemLp (R 0) 2 P := hR0.symm.memLp_iff.1 hL2
  have hv : variance (R 0) P = 1 := hR0.variance_eq.trans hvar
  have he : P[R 0] = 0 := hR0.integral_eq.trans hmean
  obtain ⟨Q, B, hB⟩ := exists_isBrownianReal
  have : IsProbabilityMeasure Q := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨V, -, hV⟩ := donsker_invariance_principle R hR
    (hind.precomp (orderedCell_injective 0 false)) hrid (hm.integrable one_le_two) hm he hv B hB
  have hN : Tendsto triangleCard atTop atTop := tendsto_atTop_mono le_triangleCard tendsto_id
  let U n := donskerProcess (triangleCard n) (fun k => Y (orderedCell n row k))
  have hU n : Measurable (U n) := measurable_walk _ (fun _ => hY _) _
  have hsame n : P.map (U n) = P.map (donskerProcess (triangleCard n) R) := by
    let S k := Y (orderedCell n row k)
    have hS k : Measurable (S k) := hY _
    have hcopy : P.map (fun ω k => S k ω) = P.map (fun ω k => R k ω) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hS).1 (hind.precomp
        (orderedCell_injective n row)), (iIndepFun_iff_map_fun_eq_infinitePi_map hR).1
        (hind.precomp (orderedCell_injective 0 false))]
      congr 1
      funext k
      exact ((hident (orderedCell n row k)).trans (hident (orderedCell 0 false k)).symm).map_eq
    let g := donskerProcess (triangleCard n) (fun (k : ℕ) (x : ℕ → ℝ) => x k)
    have hg := measurable_walk (fun (k : ℕ) (x : ℕ → ℝ) => x k) measurable_pi_apply
      (triangleCard n)
    change P.map (g ∘ (fun ω k => S k ω)) = P.map (g ∘ (fun ω k => R k ω))
    rw [← Measure.map_map hg (Measurable.of_eval hS), hcopy,
      Measure.map_map hg (Measurable.of_eval hR)]
  have hdist : TendstoInDistribution U atTop V (fun _ => P) Q := by
    refine ⟨fun n => (hU n).aemeasurable, hV.aemeasurable_limit, ?_⟩
    exact (hV.tendsto.comp hN).congr fun n => Subtype.ext (hsame n).symm
  have hscale : Tendsto (fun n : ℕ => Real.sqrt (triangleCard n) / n)
      atTop (𝓝 (Real.sqrt (1 / 2))) := by
    have hc : Tendsto (fun n : ℕ => (triangleCard n : ℝ) / (n : ℝ)^2)
        atTop (𝓝 (1 / 2)) := by
      have hs : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
      simpa only [one_pow, id_eq] using tendsto_triangleCard_div tendsto_id hs
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hc).congr ?_
    intro n
    change Real.sqrt ((triangleCard n : ℝ) / (n : ℝ)^2) = _
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hD : TendstoInDistribution (fun n ω => orderedWalk Y row n ω) atTop
      (fun ω => (Real.sqrt (1 / 2)) • V ω) (fun _ => P) Q :=
    changing_map (g := fun n f => (Real.sqrt (triangleCard n) / n) • f)
      (f := fun f => Real.sqrt (1 / 2) • f) hdist
      (fun _ => (hscale.comp tendsto_fst).smul tendsto_snd)
      (fun _ => (continuous_const_smul _).measurable)
  let μ n : ProbabilityMeasure C(UnitInterval, ℝ) :=
    ⟨P.map (orderedWalk Y row n),
      (Measure.isProbabilityMeasure_map_iff (hD.forall_aemeasurable n)).2 inferInstance⟩
  have hconv : Tendsto μ atTop (𝓝 _) := hD.tendsto
  have hcompact := hconv.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _)
  have hrange : ProbabilityMeasure.toMeasure '' Set.range μ =
      Set.range (fun n => P.map (orderedWalk Y row n)) := by
    rw [← Set.range_comp]
    rfl
  rw [← hrange]
  exact isTightMeasureSet_of_isCompact_closure hcompact

private abbrev PairedPath := C(UnitInterval, ℝ × ℝ)

private instance instMeasurableSpacePairedPath : MeasurableSpace PairedPath := borel _

private instance instBorelPairedPath : BorelSpace PairedPath := ⟨rfl⟩

private noncomputable def pairedWalk {Ω : Type*} (Y : ℕ × ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : PairedPath :=
  (orderedWalk Y false n ω).prodMk (orderedWalk Y true n ω)

private lemma measurable_pairedWalk {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ × ℕ → Ω → ℝ} (hY : ∀ p, Measurable (Y p)) (n : ℕ) :
    Measurable (pairedWalk Y n) :=
  ContinuousMap.continuous_prodMk'.measurable.comp
    ((measurable_orderedWalk hY false n).prodMk (measurable_orderedWalk hY true n))

private lemma tight_pairedWalk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ × ℕ → Ω → ℝ} (hY : ∀ p, Measurable (Y p))
    (h : ∀ r, IsTightMeasureSet (Set.range fun n => P.map (orderedWalk Y r n))) :
    IsTightMeasureSet (Set.range fun n => P.map (pairedWalk Y n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (h false) (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  obtain ⟨L, hL, hLε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (h true) (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  let J := (fun p : C(UnitInterval, ℝ) × C(UnitInterval, ℝ) => p.1.prodMk p.2) '' (K ×ˢ L)
  have hJ : IsCompact J := (hK.prod hL).image ContinuousMap.continuous_prodMk'
  refine ⟨J, hJ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub : pairedWalk Y n ⁻¹' Jᶜ ⊆
      orderedWalk Y false n ⁻¹' Kᶜ ∪ orderedWalk Y true n ⁻¹' Lᶜ := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hn
    exact hω ⟨(orderedWalk Y false n ω, orderedWalk Y true n ω), hn, rfl⟩
  calc
    _ = P (pairedWalk Y n ⁻¹' Jᶜ) :=
      Measure.map_apply (measurable_pairedWalk hY n) hJ.isClosed.measurableSet.compl
    _ ≤ P (orderedWalk Y false n ⁻¹' Kᶜ) + P (orderedWalk Y true n ⁻¹' Lᶜ) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := by
      rw [← Measure.map_apply (measurable_orderedWalk hY _ _) hK.isClosed.measurableSet.compl,
        ← Measure.map_apply (measurable_orderedWalk hY _ _) hL.isClosed.measurableSet.compl]
      exact add_le_add (hKε _ (Set.mem_range_self n)) (hLε _ (Set.mem_range_self n))
    _ = ε := ENNReal.add_halves ε

private abbrev MeasurableRegion :=
  {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle}

private noncomputable def gaussianPath {Ω : Type*} (W : Set (ℝ × ℝ) → Ω → ℝ)
    (hc₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hc₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω) (Set.Icc 0 1))
    (ω : Ω) : PairedPath :=
  ⟨fun t => (W (orientedRegion false (clockInv false t)) ω,
      W (orientedRegion true (clockInv true t)) ω),
    ((hc₁ ω).comp_continuous (continuous_subtype_val.comp (continuous_clockInv false))
      (fun t => (clockInv false t).2)).prodMk
      ((hc₂ ω).comp_continuous (continuous_subtype_val.comp (continuous_clockInv true))
        (fun t => (clockInv true t).2))⟩

private lemma aemeasurable_gaussianPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Set (ℝ × ℝ) → Ω → ℝ} (hW : IsGaussianProcess (fun D : MeasurableRegion => W D.1) P)
    (hc₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hc₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω) (Set.Icc 0 1)) :
    AEMeasurable (gaussianPath W hc₁ hc₂) P := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense UnitInterval
  let countable : Countable s := hs
  let e (f : PairedPath) (t : s) := f t.1
  have he : Continuous e := continuous_pi fun t => continuous_eval_const t.1
  have hi : Function.Injective e := by
    intro f g hfg
    apply ContinuousMap.coe_injective
    exact hd.denseRange_val.equalizer f.continuous g.continuous hfg
  apply (he.measurableEmbedding hi).aemeasurable_comp_iff.1
  apply aemeasurable_pi_iff.2
  intro t
  have hcoord r : AEMeasurable (W (orientedRegion r (clockInv r t.1))) P :=
    (hW.hasGaussianLaw_eval ⟨_, measurable_orientedRegion r _, orientedRegion_subset r _⟩)
      |>.aemeasurable
  exact (hcoord false).prodMk (hcoord true)

private noncomputable def pairedEval (I : Finset UnitInterval)
    (τ : Bool → UnitInterval → UnitInterval) (f : PairedPath) (t : I) : ℝ × ℝ :=
  ((f (τ false t.1)).1, (f (τ true t.1)).2)

private lemma continuous_pairedEval (I : Finset UnitInterval)
    (τ : Bool → UnitInterval → UnitInterval) : Continuous (pairedEval I τ) :=
  continuous_pi fun t =>
    (continuous_eval_const (τ false t.1)).fst.prodMk (continuous_eval_const (τ true t.1)).snd

private lemma tendsto_pairedEval (I : Finset UnitInterval)
    {τ : ℕ → Bool → UnitInterval → UnitInterval}
    (hτ : ∀ b t, Tendsto (fun n => τ n b t) atTop (𝓝 t)) (f : PairedPath) :
    Tendsto (fun p : ℕ × PairedPath => pairedEval I (τ p.1) p.2) (atTop ×ˢ 𝓝 f)
      (𝓝 (pairedEval I (fun _ => id) f)) := by
  apply tendsto_pi_nhds.2
  intro t
  have he r : Tendsto (fun p : ℕ × PairedPath => p.2 (τ p.1 r t.1))
        (atTop ×ˢ 𝓝 f) (𝓝 (f t.1)) :=
    (continuous_eval.tendsto (f, t.1)).comp (tendsto_snd.prodMk_nhds ((hτ r t.1).comp tendsto_fst))
  exact (continuous_fst.continuousAt.tendsto.comp (he false)).prodMk_nhds
    (continuous_snd.continuousAt.tendsto.comp (he true))

-- The exact finite sums occur at grid times that depend on the path coordinate and n.
-- On each convergent subsequence, evaluation at those times converges to ordinary evaluation.
private lemma paired_path_convergence
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {U : ℕ → Ω → PairedPath} {V : Ω' → PairedPath}
    (hm : ∀ n, Measurable (U n)) (hV : AEMeasurable V Q)
    (htight : IsTightMeasureSet (Set.range fun n => P.map (U n)))
    {τ : ℕ → Bool → UnitInterval → UnitInterval}
    (hτ : ∀ b t, Tendsto (fun n => τ n b t) atTop (𝓝 t))
    (hfd : ∀ I : Finset UnitInterval, TendstoInDistribution
      (fun n ω => pairedEval I (τ n) (U n ω)) atTop
      (fun ω => pairedEval I (fun _ => id) (V ω)) (fun _ => P) Q) :
    TendstoInDistribution U atTop V (fun _ => P) Q := by
  refine ⟨fun n => (hm n).aemeasurable, hV, ?_⟩
  let μ n : ProbabilityMeasure PairedPath := ⟨P.map (U n), by
    rw [isProbabilityMeasure_iff, Measure.map_apply (hm n) MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ⟩
  have hrange : ProbabilityMeasure.toMeasure '' Set.range μ = Set.range (fun n => P.map (U n)) :=
    Set.range_comp _ _ |>.symm
  have hcompact : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    change IsTightMeasureSet (ProbabilityMeasure.toMeasure '' Set.range μ)
    rw [hrange]
    exact htight
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, -, φ, hφ, hρ⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self (ns n)))
  let ks := ns ∘ φ
  have hks : Tendsto ks atTop atTop := hns.comp hφ.tendsto_atTop
  refine ⟨φ, ?_⟩
  have hdist : TendstoInDistribution (fun k => U (ks k)) atTop id (fun _ => P)
      (ρ : Measure PairedPath) := by
    refine ⟨fun n => (hm (ks n)).aemeasurable, aemeasurable_id, ?_⟩
    have hρ' : Tendsto (fun n => μ (ks n)) atTop (𝓝 ρ) := hρ
    have heq : ∀ (hprob : IsProbabilityMeasure ((ρ : Measure PairedPath).map id)),
        (⟨(ρ : Measure PairedPath).map id, hprob⟩ : ProbabilityMeasure PairedPath) = ρ :=
      fun _ => Subtype.ext Measure.map_id
    rw [heq]
    exact hρ'
  let ν : ProbabilityMeasure PairedPath := ⟨Q.map V, by
    rw [isProbabilityMeasure_iff, Measure.map_apply_of_aemeasurable hV MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ⟩
  have h_eq : ρ = ν := by
    open MathlibExt.Probability.ContinuousPathConvergence in
    apply continuousPath_measure_ext_of_finset_eval_metric 1
    intro I
    have hτ' r t : Tendsto (fun k => τ (ks k) r t) atTop (𝓝 t) := (hτ r t).comp hks
    have hEval := changing_map (g := fun k => pairedEval I (τ (ks k)))
      (f := pairedEval I (fun _ => id)) hdist (tendsto_pairedEval I hτ')
      (fun _ => (continuous_pairedEval I _).measurable)
    have hmap := tendsto_nhds_unique hEval.tendsto ((hfd I).tendsto.comp hks)
    apply ProbabilityMeasure.toMeasure_injective
    have hmap' := congrArg ProbabilityMeasure.toMeasure hmap
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    change (ρ : Measure PairedPath).map (pairedEval I (fun _ => id)) =
      (Q.map V).map (pairedEval I (fun _ => id))
    rw [AEMeasurable.map_map_of_aemeasurable
      (continuous_pairedEval I (fun _ => id)).measurable.aemeasurable hV]
    exact hmap'
  rw [h_eq] at hρ
  exact hρ

private lemma pairedWalk_gaussianPath
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ℕ × ℕ → Ω → ℝ} (hY : ∀ p, Measurable (Y p))
    (hind : iIndepFun Y P) (hident : ∀ p, IdentDistrib (Y p) (Y (1, 1)) P P)
    (hL2 : MemLp (Y (1, 1)) 2 P) (hymean : P[Y (1, 1)] = 0)
    (hyvar : variance (Y (1, 1)) P = 1)
    {W : Set (ℝ × ℝ) → Ω' → ℝ}
    (hW : IsGaussianProcess (fun D : MeasurableRegion => W D.1) P')
    (hmean : ∀ D, MeasurableSet D → D ⊆ limitTriangle → P'[W D] = 0)
    (hcov : ∀ D D', MeasurableSet D → D ⊆ limitTriangle → MeasurableSet D' →
      D' ⊆ limitTriangle → covariance (W D) (W D') P' = volume.real (D ∩ D'))
    (hc₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hc₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω) (Set.Icc 0 1)) :
    TendstoInDistribution (pairedWalk Y) atTop (gaussianPath W hc₁ hc₂) (fun _ => P) P' := by
  let τ n r t := rankTime r n (gridFloor n (clockInv r t))
  have hτ r t : Tendsto (fun n => τ n r t) atTop (𝓝 t) := by
    simpa only [τ, clock_clockInv, id_eq, gridFloor] using
      tendsto_rankTime r (clockInv r t) tendsto_id (tendsto_floor_mul_div (clockInv r t).2.1)
        (Eventually.of_forall fun n => gridFloor_le n (clockInv r t))
  refine paired_path_convergence (measurable_pairedWalk hY) (aemeasurable_gaussianPath hW hc₁ hc₂)
    (tight_pairedWalk hY (orderedWalk_tight hY hind hident hL2 hymean hyvar)) hτ ?_
  intro I
  let jtime (j : I × Bool) := clockInv j.2 j.1.1
  let a (j : I × Bool) := if j.2 then jtime j else unit 1
  let b (j : I × Bool) := if j.2 then unit 1 else jtime j
  let D (j : I × Bool) : MeasurableRegion :=
    ⟨orientedRegion j.2 (jtime j), measurable_orientedRegion _ _, orientedRegion_subset _ _⟩
  have hD j : (D j).1 =ᵐ[volume] cutRegion (a j) (b j) := by
    have hu : (unit 1).1 = 1 := unit_val ⟨zero_le_one, le_rfl⟩
    cases j with
    | mk t r =>
      cases r
      · simpa [D, a, b, hu] using orientedRegion_ae false (jtime (t, false))
      · simpa [D, a, b, hu] using orientedRegion_ae true (jtime (t, true))
  have hy2 : P[Y (1, 1) ^ 2] = 1 := by
    simpa [hymean] using (variance_eq_integral (hY (1, 1)).aemeasurable).symm.trans hyvar
  have hcov' i j : covariance (W (D i).1) (W (D j).1) P' =
      volume.real (cutRegion (a i) (b i) ∩ cutRegion (a j) (b j)) := by
    rw [hcov _ _ (D i).2.1 (D i).2.2 (D j).2.1 (D j).2.2, measureReal_def, measureReal_def]
    congr 1
    apply measure_congr
    filter_upwards [hD i, hD j] with p hp hq
    exact and_congr hp hq
  have hf := finite_cut_sums hY hind hident hymean hy2 a b (fun j => W (D j).1)
    (hW.comp_right D) (fun j => hmean _ (D j).2.1 (D j).2.2) hcov'
  let g (v : I × Bool → ℝ) (t : I) := (v (t, false), v (t, true))
  have hg : Continuous g := continuous_pi fun t =>
    (continuous_apply (t, false)).prodMk (continuous_apply (t, true))
  apply (hf.continuous_comp hg).congr
  · intro n
    have hone : gridFloor n (unit 1) = n := by
      simp [gridFloor]
    refine Eventually.of_forall fun ω => ?_
    by_cases hn : 0 < n
    · funext t
      apply Prod.ext
      · change (∑ p ∈ cutCells (gridFloor n (unit 1)) (gridFloor n (clockInv false t.1)),
            Y p ω) / n = _
        rw [hone]
        exact (orderedWalk_apply_grid Y false hn (gridFloor_le n (clockInv false t.1)) ω).symm
      · change (∑ p ∈ cutCells (gridFloor n (clockInv true t.1)) (gridFloor n (unit 1)),
            Y p ω) / n = _
        rw [hone]
        exact (orderedWalk_apply_grid Y true hn (gridFloor_le n (clockInv true t.1)) ω).symm
    · have hz : n = 0 := by omega
      subst n
      ext t <;> simp [g, pairedEval, pairedWalk, orderedWalk]
  · exact Eventually.of_forall fun _ => rfl

private lemma rankCount_card (row : Bool) {n m : ℕ} (hm : m ≤ n) :
    (orientedCut row n m).card = rankCount row n m := by
  rw [← image_orderedCell n m row hm,
    Finset.card_image_of_injective _ (orderedCell_injective n row), Finset.card_range]

-- Use the same two contrasts for the normalized discrete sums and the Gaussian field.
private noncomputable def scanFromSums (a b N x y z : ℝ) : ℝ :=
  (x - a / b * y)^2 / (2 * a * (1 - a/b)) +
    (y - b / N * z)^2 / (2 * b * (1 - b/N))

private noncomputable def pathScan (n m : ℕ) (f : PairedPath) : ℝ :=
  scanFromSums ((rankCount false n m : ℝ) / (n : ℝ)^2)
    ((rankCount true n m : ℝ) / (n : ℝ)^2) ((triangleCard n : ℝ) / (n : ℝ)^2)
    (f (rankTime false n m)).1 (f (rankTime true n m)).2 (f (rankTime false n n)).1

private noncomputable def limitPathScan (f : PairedPath) (t : ℝ) : ℝ :=
  scanFromSums (t^2/2) (1/2 - (1-t)^2/2) (1/2)
    (f (clock false (unit t))).1 (f (clock true (unit t))).2 (f (unit 1)).1

private lemma continuous_clock (r : Bool) : Continuous (clock r) := by
  cases r <;> unfold clock <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact continuous_projIcc.comp (continuous_subtype_val.pow 2)
  · exact continuous_projIcc.comp
      (continuous_const.sub ((continuous_const.sub continuous_subtype_val).pow 2))

private lemma tendsto_scanFromSums {ι : Type*} {l : Filter ι} {a b N x y z : ι → ℝ}
    {a₀ b₀ N₀ x₀ y₀ z₀ : ℝ} (ha₀ : 0 < a₀) (hab : a₀ < b₀) (hbN : b₀ < N₀)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hN : Tendsto N l (𝓝 N₀))
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun j => scanFromSums (a j) (b j) (N j) (x j) (y j) (z j)) l
      (𝓝 (scanFromSums a₀ b₀ N₀ x₀ y₀ z₀)) := by
  have hb₀ := ha₀.trans hab
  have hN₀ := hb₀.trans hbN
  have h₁ := ha.div hb hb₀.ne'
  have h₂ := hb.div hN hN₀.ne'
  have hp₁ := sub_pos.mpr ((div_lt_one hb₀).2 hab)
  have hp₂ := sub_pos.mpr ((div_lt_one hN₀).2 hbN)
  exact (((hx.sub (h₁.mul hy)).pow 2).div
    ((ha.const_mul 2).mul (tendsto_const_nhds.sub h₁)) (by positivity)).add
    (((hy.sub (h₂.mul hz)).pow 2).div
      ((hb.const_mul 2).mul (tendsto_const_nhds.sub h₂)) (by positivity))

private lemma continuousOn_limitPathScan (f : PairedPath) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (limitPathScan f) (Set.Icc δ (1 - δ)) := by
  intro t ht
  have ht₀ := hδ.trans_le ht.1
  have ht₁ : t < 1 := by linarith [ht.2]
  have hprod := mul_pos ht₀ (sub_pos.mpr ht₁)
  have hc r : Continuous (fun s : ℝ => f (clock r (unit s))) :=
    f.continuous.comp ((continuous_clock r).comp continuous_projIcc)
  have ha : Continuous (fun s : ℝ => s ^ 2 / 2) := by fun_prop
  have hb : Continuous (fun s : ℝ => 1 / 2 - (1 - s) ^ 2 / 2) := by fun_prop
  have hgap : t ^ 2 / 2 < 1 / 2 - (1 - t) ^ 2 / 2 := by nlinarith
  have htop : (1 / 2 : ℝ) - (1 - t) ^ 2 / 2 < 1 / 2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht₁)]
  exact tendsto_scanFromSums (by positivity) hgap htop
    ha.continuousAt.continuousWithinAt hb.continuousAt.continuousWithinAt tendsto_const_nhds
    ((hc false).fst.continuousAt.continuousWithinAt)
    ((hc true).snd.continuousAt.continuousWithinAt) tendsto_const_nhds

private lemma tendsto_pathScan {ns ms : ℕ → ℕ} {F : ℕ → PairedPath} {f : PairedPath}
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hn : Tendsto ns atTop atTop)
    (hm : Tendsto (fun j => (ms j : ℝ) / ns j) atTop (𝓝 t))
    (hle : ∀ᶠ j in atTop, ms j ≤ ns j) (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun j => pathScan (ns j) (ms j) (F j)) atTop (𝓝 (limitPathScan f t)) := by
  have htu : (unit t).1 = t := unit_val ⟨ht₀.le, ht₁.le⟩
  have hsize : Tendsto (fun j => (ns j : ℝ) / ns j) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ))] with j hj
    exact (div_self (Nat.cast_ne_zero.mpr hj.ne')).symm
  have hN : Tendsto (fun j => (triangleCard (ns j) : ℝ) / (ns j : ℝ)^2)
      atTop (𝓝 (1/2)) := by simpa only [one_pow] using tendsto_triangleCard_div hn hsize
  have hnsub : Tendsto (fun j => ((ns j - ms j : ℕ) : ℝ) / ns j) atTop (𝓝 (1 - t)) := by
    refine (hsize.sub hm).congr' ?_
    filter_upwards [hle] with j hj
    simp [Nat.cast_sub hj, sub_div]
  have hb : Tendsto (fun j => (rankCount true (ns j) (ms j) : ℝ) / (ns j : ℝ)^2)
      atTop (𝓝 (1 / 2 - (1 - t) ^ 2 / 2)) := by
    refine (hN.sub (tendsto_triangleCard_div hn hnsub)).congr fun j => ?_
    change (triangleCard (ns j) : ℝ) / (ns j : ℝ)^2 -
      (triangleCard (ns j - ms j) : ℝ) / (ns j : ℝ)^2 =
        ((triangleCard (ns j) - triangleCard (ns j - ms j) : ℕ) : ℝ) / (ns j : ℝ)^2
    rw [Nat.cast_sub (triangleCard_mono (Nat.sub_le _ _)), sub_div]
  have htm r := tendsto_rankTime r (unit t) hn (by rw [htu]; exact hm) hle
  have htotal : Tendsto (fun j => rankTime false (ns j) (ns j)) atTop (𝓝 (unit 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ))] with j hj
    simp [rankTime, rankCount, div_self
      (Nat.cast_ne_zero.mpr (hj.trans_le (le_triangleCard _)).ne' : (triangleCard (ns j) : ℝ) ≠ 0)]
  have hprod := mul_pos ht₀ (sub_pos.mpr ht₁)
  have hgap : t ^ 2 / 2 < 1 / 2 - (1 - t) ^ 2 / 2 := by nlinarith
  have htop : (1 / 2 : ℝ) - (1 - t) ^ 2 / 2 < 1 / 2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht₁)]
  have hev r : Tendsto (fun j => F j (rankTime r (ns j) (ms j))) atTop
      (𝓝 (f (clock r (unit t)))) := continuous_eval.continuousAt.tendsto.comp
        (hF.prodMk_nhds (htm r))
  have hz : Tendsto (fun j => F j (rankTime false (ns j) (ns j))) atTop
      (𝓝 (f (unit 1))) := continuous_eval.continuousAt.tendsto.comp (hF.prodMk_nhds htotal)
  exact tendsto_scanFromSums (by positivity) hgap htop (tendsto_triangleCard_div hn hm) hb hN
    (continuous_fst.continuousAt.tendsto.comp (hev false))
    (continuous_snd.continuousAt.tendsto.comp (hev true))
    (continuous_fst.continuousAt.tendsto.comp hz)

private lemma measurable_pathScan (n m : ℕ) : Measurable (pathScan n m) := by
  unfold pathScan scanFromSums
  have he t : Continuous (fun f : PairedPath => f t) := continuous_eval_const t
  refine Measurable.add ?_ ?_
  · exact (((he _).fst.measurable.sub ((he _).snd.measurable.const_mul _)).pow_const _).div_const _
  · exact (((he _).snd.measurable.sub ((he _).fst.measurable.const_mul _)).pow_const _).div_const _

private noncomputable def gridMaximum (ξ : ℕ → ℕ) (n : ℕ) (f : PairedPath) : ℝ :=
  sSup ((fun m => pathScan n m f) '' Set.Ioc (ξ n) (n - ξ n))

private noncomputable def limitMaximum (δ : ℝ) (f : PairedPath) : ℝ :=
  sSup (limitPathScan f '' Set.Ioo δ (1 - δ))

private lemma measurable_gridMaximum (ξ : ℕ → ℕ) (n : ℕ) :
    Measurable (gridMaximum ξ n) := by
  have heq (f : PairedPath) :
      gridMaximum ξ n f = ⨆ m : Set.Ioc (ξ n) (n - ξ n), pathScan n m f := by
    unfold gridMaximum
    rw [Set.image_eq_range]
    rfl
  rw [funext heq]
  exact Measurable.iSup (fun m : Set.Ioc (ξ n) (n - ξ n) => measurable_pathScan n m)

private lemma tendsto_gridMaximum {ξ : ℕ → ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hξ : Tendsto (fun n => (ξ n : ℝ) / n) atTop (𝓝 δ)) (f : PairedPath) :
    Tendsto (fun p : ℕ × PairedPath => gridMaximum ξ p.1 p.2) (atTop ×ˢ 𝓝 f)
      (𝓝 (limitMaximum δ f)) := by
  apply tendsto_iff_seq_tendsto.2
  intro u hu
  let ns j := (u j).1
  let v j := (u j).2
  have hn : Tendsto ns atTop atTop := tendsto_fst.comp hu
  have hv : Tendsto v atTop (𝓝 f) := tendsto_snd.comp hu
  refine tendsto_grid_sup hδ₀ hδ₁ hξ hn (continuousOn_limitPathScan f hδ₀)
    (F := fun j m => pathScan (ns j) m (v j)) ?_
  intro ks ms t ht hks hm hmem
  exact tendsto_pathScan (hδ₀.trans_le ht.1) (by linarith [ht.2]) (hn.comp hks) hm
    (hmem.mono fun j hj => hj.2.trans (Nat.sub_le _ _)) (hv.comp hks)

private lemma rescaled_contrast {a b σ n : ℝ} (hσ : σ ≠ 0) (hn : n ≠ 0) (hb : b ≠ 0)
    (x y μ : ℝ) :
    ((x - a * μ) / (σ * n) - (a / n^2) / (b / n^2) * ((y - b * μ) / (σ * n)))^2 /
      (2 * (a / n^2) * (1 - (a / n^2) / (b / n^2))) =
    1 / (2 * σ^2) * ((x - a/b*y)^2 / (a * (1 - a/b))) := by
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hn)]
  have he : (x - a * μ) / (σ * n) - a/b * ((y - b * μ) / (σ * n)) =
      (x - a/b*y) / (σ*n) := by field_simp; ring
  rw [he]
  by_cases hd : a * (1 - a/b) = 0
  · have hz : 2 * (a / n^2) * (1 - a/b) = 0 := by
      calc 2 * (a / n^2) * (1 - a/b) = 2 * (a * (1 - a/b)) / n^2 := by ring
      _ = 0 := by simp [hd]
    simp [hz, hd]
  · have hz : 2 * (a / n^2) * (1 - a/b) = 2 * (a * (1 - a/b)) / n^2 := by ring
    rw [hz, div_pow]
    generalize a * (1 - a/b) = q at hd ⊢
    field_simp

private lemma pathScan_eq {Ω : Type*} (X : ℕ × ℕ → Ω → ℝ) (μ σ : ℝ)
    (hσ : 0 < σ) {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (ω : Ω) :
    pathScan n m (pairedWalk (fun p ω => (X p ω - μ) / σ) n ω) =
      scanStatistic (fun p => X p ω) n m (σ^2) := by
  have hn : 0 < n := hm.trans_le hmn
  have hd : orientedCut false n n = upperTriangle n := by
    ext p
    simp only [orientedCut, Bool.false_eq_true, ite_false, mem_cutCells, mem_triangle]
    omega
  let Y p ω := (X p ω - μ) / σ
  have hsum (S : Finset (ℕ × ℕ)) :
      (∑ p ∈ S, Y p ω) / n =
        (blockSum (fun p => X p ω) S - (S.card : ℝ) * μ) / (σ * n) := by
    simp only [Y, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      blockSum, div_div]
  have hA : orientedCut false n m = firstDomain n m := cutCells_columns hmn
  have hB : orientedCut true n m = firstDomain n m ∪ crossRect n m := cutCells_rows m n
  have hB0 : (((firstDomain n m ∪ crossRect n m).card : ℕ) : ℝ) ≠ 0 := by
    rw [card_firstDomain_union_crossRect, card_firstDomain hmn, card_crossRect hmn]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    positivity
  have hN0 : (triangleCard n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (ne_of_gt (hn.trans_le (le_triangleCard _)))
  change pathScan n m (pairedWalk Y n ω) = _
  unfold pathScan scanFromSums
  rw [← rankCount_card false hmn, ← rankCount_card true hmn]
  have hproj₁ t : (pairedWalk Y n ω t).1 = orderedWalk Y false n ω t := rfl
  have hproj₂ t : (pairedWalk Y n ω t).2 = orderedWalk Y true n ω t := rfl
  simp only [hproj₁, hproj₂, orderedWalk_apply_grid Y _ hn hmn,
    orderedWalk_apply_grid Y _ hn (le_refl n), hsum, hA, hB, hd]
  rw [rescaled_contrast hσ.ne' (Nat.cast_ne_zero.mpr hn.ne') hB0,
    rescaled_contrast hσ.ne' (Nat.cast_ne_zero.mpr hn.ne') hN0]
  unfold scanStatistic
  rw [blockSum, blockSum, blockSum, blockSum, Finset.sum_union
    (disjoint_firstDomain_crossRect n m)]
  ring

private lemma limitPathScan_eq {Ω : Type*}
    (W : Set (ℝ × ℝ) → Ω → ℝ)
    (hc₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hc₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω) (Set.Icc 0 1))
    (ω : Ω) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    limitPathScan (gaussianPath W hc₁ hc₂ ω) t = limitScan (fun D => W D ω) t := by
  have hu := unit_val ⟨ht₀.le, ht₁.le⟩
  have h1 : clockInv false (unit 1) = unit 1 := by
    apply Subtype.ext
    simp [clockInv_val]
  unfold limitPathScan limitScan scanFromSums
  simp only [gaussianPath, ContinuousMap.coe_mk, clockInv_clock, h1, hu, orientedRegion,
    Bool.false_eq_true, ite_false, ite_true, unit_val (x := 1) ⟨zero_le_one, le_rfl⟩]
  have ht2 : 0 < 2 - t := by linarith
  have ht3 : 0 < 1 - t := by linarith
  have ht4 : (1 / 2 : ℝ) - (1 - t)^2/2 = t*(2-t)/2 := by ring
  rw [ht4]
  have hβ : (t^2/2) / (t*(2-t)/2) = t/(2-t) := by field_simp
  rw [hβ]
  have hd₁ : 2*(t^2/2)*(1-t/(2-t)) = 2*t^2*(1-t)/(2-t) := by field_simp; ring
  rw [hd₁]
  have hβ₂ : (t*(2-t)/2)/(1/2) = t*(2-t) := by ring
  rw [hβ₂]
  congr 2
  ring

@[expose] public section

/-- **Gaussian-field limit of the maximal scan statistic.** Let `P` be a probability measure and
`0 < δ < 1/2`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`, and
let the minimal domain sizes `ξ n` satisfy `ξ n / n → δ`. Let `W` be a random set function under
a probability measure `P'` such that `(W D)`, over measurable `D ⊆ B`, is a Gaussian process with
mean `0` and covariance `Cov(W D, W D') = |D ∩ D'|`, and such that `s ↦ W Ã₁(s)` and
`s ↦ W (Ã₁(s) ∪ R̃(s))` are continuous on `[0, 1]` for every outcome. Then the maximum `Z̃` of
`Z_m` over `ξ n < m ≤ n - ξ n`, with null variance `σ₀²`, converges in distribution to
`sup_{δ < s < 1 - δ} g_s`, where `g_s = limitScan W s`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Definition 1 with display (2) and
Theorem 2, display of `g_δ`. -/
public theorem tendstoInDistribution_maxScanStatistic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (ξ : ℕ → ℕ) (hξ : Tendsto (fun n => (ξ n : ℝ) / n) atTop (𝓝 δ))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : Set (ℝ × ℝ) → Ω' → ℝ)
    (hW : IsGaussianProcess
      (fun D : {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle} => W D.1) P')
    (hmean : ∀ D, MeasurableSet D → D ⊆ limitTriangle → ∫ ω, W D ω ∂P' = 0)
    (hcov : ∀ D D', MeasurableSet D → D ⊆ limitTriangle → MeasurableSet D' →
      D' ⊆ limitTriangle → covariance (W D) (W D') P' = volume.real (D ∩ D'))
    (hcont₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hcont₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω)
      (Set.Icc 0 1)) :
    TendstoInDistribution
      (fun n ω => maxScanStatistic (fun p => X p ω) n (ξ n) (variance (X (1, 1)) P))
      atTop (fun ω => sSup ((fun s => limitScan (fun D => W D ω) s) '' Set.Ioo δ (1 - δ)))
      (fun _ => P) P'
    := by
  let μ := P[X (1, 1)]
  let σ := Real.sqrt (variance (X (1, 1)) P)
  have hσ : 0 < σ := Real.sqrt_pos.2 hvar
  have hσ2 : σ^2 = variance (X (1, 1)) P := Real.sq_sqrt hvar.le
  let Y p ω := (X p ω - μ) / σ
  have htrans : Measurable (fun x : ℝ => (x - μ) / σ) := by fun_prop
  have hY p : Measurable (Y p) := htrans.comp (hX p)
  have hindY : iIndepFun Y P := hind.comp (fun _ x => (x - μ) / σ) (fun _ => htrans)
  have hid p : IdentDistrib (Y p) (Y (1, 1)) P P := (hident p).comp htrans
  have hY2 : MemLp (Y (1, 1)) 2 P := by
    simpa only [Y, div_eq_inv_mul, Pi.sub_apply] using
      (hL2.sub (memLp_const μ)).const_mul σ⁻¹
  have hY0 : P[Y (1, 1)] = 0 := by
    change (∫ ω, (X (1, 1) ω - μ) / σ ∂P) = 0
    rw [MeasureTheory.integral_div, integral_sub (hL2.integrable one_le_two) (integrable_const _)]
    simp [μ]
  have hYvar : variance (Y (1, 1)) P = 1 := by
    change variance (fun ω => (X (1, 1) ω - μ) / σ) P = 1
    simp only [div_eq_inv_mul]
    rw [variance_const_mul, variance_sub_const hL2.aestronglyMeasurable, ← hσ2]
    field_simp
  have hpath := pairedWalk_gaussianPath hY hindY hid hY2 hY0 hYvar hW hmean hcov hcont₁ hcont₂
  have hmax := changing_map (g := gridMaximum ξ) (f := limitMaximum δ) hpath
    (tendsto_gridMaximum hδ₀ hδ₁ hξ) (measurable_gridMaximum ξ)
  apply hmax.congr
  · intro n
    apply Eventually.of_forall
    intro ω
    change gridMaximum ξ n (pairedWalk Y n ω) = maxScanStatistic (fun p => X p ω) n (ξ n) _
    unfold gridMaximum maxScanStatistic
    apply congrArg sSup
    apply Set.image_congr
    intro m hm
    rw [← hσ2]
    exact pathScan_eq X μ σ hσ (Nat.zero_lt_of_lt hm.1) (hm.2.trans (Nat.sub_le _ _)) ω
  · apply Eventually.of_forall
    intro ω
    change limitMaximum δ (gaussianPath W hcont₁ hcont₂ ω) = _
    unfold limitMaximum
    apply congrArg sSup
    apply Set.image_congr
    intro s hs
    exact limitPathScan_eq W hcont₁ hcont₂ ω (hδ₀.trans hs.1) (by linarith [hs.2])

end

end WantedExt.Biology.HiCTADBoundaryScanWanted
