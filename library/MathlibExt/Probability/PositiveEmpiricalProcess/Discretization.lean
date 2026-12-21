/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Function.Floor
import MathlibExt.Probability.PositiveEmpiricalProcess.CheapCover
import MathlibExt.Probability.PositiveEmpiricalProcess.HalfSpace
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleLaw

/-!
# Tails of positive empirical processes

Park and Pham's theorem on positive empirical processes (Theorem 1.3, proved in Section 3.2):
quantize a finite class of essentially bounded functions into finitely many cells, cover the
large scores of the count multiset of the cells with cheap multisets, and replace each multiset
by a half-space event of the empirical process.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MathlibExt.PositiveEmpiricalProcess

/-! ### Samples of a finite-valued quantization -/

section Cells

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝕋 Ω : Type*} [MeasurableSpace 𝕋] [MeasurableSpace Ω] {ν : Measure 𝕋} {P : Measure Ω}
  {N : ℕ} {Y : Fin N → Ω → 𝕋} {π : 𝕋 → α}

/-- Expectations of functions of the quantized samples are sums over tuples of cells. -/
private lemma lintegral_cells [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) ν P) (hπ : Measurable π) (F : (Fin N → α) → ℝ≥0∞) :
    ∫⁻ ω, F (fun i ↦ π (Y i ω)) ∂P = ∑ y, F y * ∏ i, ν.map π {y i} :=
  lintegral_tuple_eq_sum (X := fun i ↦ π ∘ Y i) (μ := ν.map π)
    (fun i ↦ hπ.comp_aemeasurable (hlaw i).aemeasurable)
    (hind.comp (fun _ ↦ π) fun _ ↦ hπ) (fun i ↦ by
      rw [← (hlaw i).map_eq,
        AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable (hlaw i).aemeasurable]) F

omit [MeasurableSingletonClass α] in
/-- Sums over tuples against a finite measure, written with real weights. -/
private lemma sum_ofReal_mul_prod (m : Measure α) [IsFiniteMeasure m]
    (F : (Fin N → α) → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y, ENNReal.ofReal (F y) * ∏ i, m {y i} =
      ENNReal.ofReal (∑ y, (∏ j, (m {y j}).toReal) * F y) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
    mul_nonneg (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (hF y)]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.ofReal_mul (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, mul_comm]
  simp [ENNReal.ofReal_toReal, measure_ne_top]

/-- Averaging `N` copies of `N * a i` gives `∑ i, a i`. -/
private lemma inv_mul_sum_mul (hN : 0 < N) (a : Fin N → ℝ≥0) :
    (N : ℝ≥0)⁻¹ * ∑ i, (N : ℝ≥0) * a i = ∑ i, a i := by
  rw [← mul_sum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne')]

/-- The probability of a half-space event of the quantized samples, as a sum over tuples. -/
private lemma measure_halfSpace_le [IsProbabilityMeasure P] (hN : 0 < N)
    (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) ν P) (hπ : Measurable π)
    (h : α → ℝ≥0) (t : ℝ≥0) :
    P {ω | t ≤ (N : ℝ≥0)⁻¹ * ∑ i, (N : ℝ≥0) * h (π (Y i ω))} ≤
      ∑ y : Fin N → α, (if t ≤ ∑ i, h (y i) then 1 else 0) * ∏ i, ν.map π {y i} := by
  classical
  set F : (Fin N → α) → ℝ≥0∞ := fun y ↦ if t ≤ ∑ i, h (y i) then 1 else 0 with hF
  have hset : {ω | t ≤ (N : ℝ≥0)⁻¹ * ∑ i, (N : ℝ≥0) * h (π (Y i ω))} =
      {ω | 1 ≤ F (fun i ↦ π (Y i ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, inv_mul_sum_mul hN, hF]
    split_ifs <;> simp_all
  have hmeas : AEMeasurable (fun ω ↦ F (fun i ↦ π (Y i ω))) P :=
    (measurable_of_countable F).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hπ.comp_aemeasurable (hlaw i).aemeasurable)
  rw [hset, ← lintegral_cells hind hlaw hπ]
  simpa using mul_meas_ge_le_lintegral₀ hmeas 1

/-- Cheap covers of the quantized samples give half-space covers of the original samples: the
samples whose count multiset has a large score, or that hit a null cell `b`, lie in finitely many
half-space events of total probability at most `1/2`. -/
private lemma exists_cell_cover [DecidableEq α] [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (hN : 0 < N) (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) ν P) (hπ : Measurable π)
    (Λ : Finset (α → ℝ≥0)) {θ : ℝ} (hθ : 0 < θ)
    (hE : ∑ y : Fin N → α, (∏ j, (ν.map π {y j}).toReal) * (score Λ (count y) : ℝ) ≤ θ)
    (b : α) (hb : ν.map π {b} = 0) :
    ∃ 𝓒 : Finset ({g : 𝕋 → ℝ≥0 // Measurable g} × {t : ℝ≥0 | t > 0}),
      (∀ ω, (1024 * θ ≤ score Λ (count fun i ↦ π (Y i ω)) ∨ ∃ i, π (Y i ω) = b) →
        ∃ c ∈ 𝓒, (c.2 : ℝ≥0) ≤ (N : ℝ≥0)⁻¹ * ∑ i, (c.1 : 𝕋 → ℝ≥0) (Y i ω)) ∧
      ∑ c ∈ 𝓒, P {ω | (c.2 : ℝ≥0) ≤ (N : ℝ≥0)⁻¹ * ∑ i, (c.1 : 𝕋 → ℝ≥0) (Y i ω)} ≤ 2⁻¹ := by
  classical
  set μ : α → ℝ := fun x ↦ (ν.map π {x}).toReal with hμ
  have hμ0 : ∀ x, 0 ≤ μ x := fun _ ↦ ENNReal.toReal_nonneg
  have hμ1 : ∑ x, μ x = 1 := by
    rw [hμ, ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, sum_measure_singleton, coe_univ,
      measure_univ, ENNReal.toReal_one]
  obtain ⟨𝒢, h𝒢cov, h𝒢cost⟩ := exists_cheap_cover hμ0 hμ1 hN Λ hθ hE
  have hcost0 : ∀ G, 0 ≤ coverCost μ N G := fun G ↦ prod_nonneg fun x _ ↦
    div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le N.cast_nonneg) (hμ0 x)) _)
      (Nat.cast_nonneg _)
  have key : ∀ G : α → ℕ, ∃ h : α → ℝ≥0, ∃ t : ℝ≥0, 0 < t ∧ (G ∈ 𝒢 →
      (∀ y : Fin N → α, G ≤ count y → t ≤ ∑ j, h (y j)) ∧
      ∑ y : Fin N → α, (if t ≤ ∑ j, h (y j) then 1 else 0) * ∏ i, ν.map π {y i} ≤
        ENNReal.ofReal (coverCost μ N G)) := by
    intro G
    by_cases hG : G ∈ 𝒢
    · have hG1 : coverCost μ N G < 1 :=
        (single_le_sum (fun G _ ↦ hcost0 G) hG).trans_lt (h𝒢cost.trans_lt (by norm_num))
      obtain ⟨h, hh0, t, ht, hcov, hprob⟩ := exists_halfSpace hμ0 hμ1 hN G hG1
      have hiff : ∀ y : Fin N → α,
          (t.toNNReal ≤ ∑ j, (h (y j)).toNNReal ↔ t ≤ ∑ j, h (y j)) := fun y ↦ by
        rw [← Real.toNNReal_sum_of_nonneg fun j _ ↦ hh0 _,
          Real.toNNReal_le_toNNReal_iff (sum_nonneg fun j _ ↦ hh0 _)]
      refine ⟨fun x ↦ (h x).toNNReal, t.toNNReal, Real.toNNReal_pos.2 ht, fun _ ↦
        ⟨fun y hy ↦ (hiff y).2 (hcov y hy), ?_⟩⟩
      simp only [hiff]
      calc _ = ∑ y : Fin N → α, ENNReal.ofReal (if t ≤ ∑ j, h (y j) then 1 else 0) *
              ∏ i, ν.map π {y i} := by
            refine sum_congr rfl fun y _ ↦ ?_
            split_ifs <;> simp
        _ ≤ _ := by
          rw [sum_ofReal_mul_prod (ν.map π) _ fun y ↦ by split_ifs <;> norm_num]
          exact ENNReal.ofReal_le_ofReal hprob
    · exact ⟨0, 1, one_pos, fun h ↦ absurd h hG⟩
  choose hG tG htG hspec using key
  let pair : (α → ℝ≥0) → {t : ℝ≥0 | t > 0} →
      ({g : 𝕋 → ℝ≥0 // Measurable g} × {t : ℝ≥0 | t > 0}) :=
    fun h t ↦ (⟨fun y ↦ (N : ℝ≥0) * h (π y),
      measurable_const.mul ((measurable_of_countable h).comp hπ)⟩, t)
  let hb' : α → ℝ≥0 := fun x ↦ if x = b then 1 else 0
  let cB := pair hb' ⟨1, one_pos⟩
  let S := 𝒢.image fun G ↦ pair (hG G) ⟨tG G, htG G⟩
  set ev : ({g : 𝕋 → ℝ≥0 // Measurable g} × {t : ℝ≥0 | t > 0}) → Set Ω :=
    fun c ↦ {ω | (c.2 : ℝ≥0) ≤ (N : ℝ≥0)⁻¹ * ∑ i, (c.1 : 𝕋 → ℝ≥0) (Y i ω)} with hev
  have hevpair : ∀ h t ω, ω ∈ ev (pair h t) ↔ (t : ℝ≥0) ≤ ∑ i, h (π (Y i ω)) := fun h t ω ↦ by
    simp only [hev, pair, Set.mem_ofPred_eq]
    rw [inv_mul_sum_mul hN]
  have hPB : P (ev cB) = 0 := by
    refine le_antisymm ((measure_halfSpace_le hN hind hlaw hπ hb' 1).trans
      (le_of_eq (sum_eq_zero fun y _ ↦ ?_))) zero_le
    split_ifs with h1
    · obtain ⟨i, hi⟩ : ∃ i, y i = b := by
        by_contra hne
        push Not at hne
        simp [hb', hne] at h1
      rw [prod_eq_zero (mem_univ i) (by rw [hi, hb]), mul_zero]
    · rw [zero_mul]
  refine ⟨insert cB S, fun ω hω ↦ ?_, ?_⟩
  · rcases hω with hω | ⟨i, hi⟩
    · obtain ⟨G, hG𝒢, hGle⟩ := h𝒢cov _ hω
      refine ⟨pair (hG G) ⟨tG G, htG G⟩, mem_insert_of_mem (mem_image_of_mem _ hG𝒢), ?_⟩
      exact (hevpair _ _ ω).2 ((hspec G hG𝒢).1 _ hGle)
    · refine ⟨cB, mem_insert_self _ _, (hevpair _ _ ω).2 ?_⟩
      calc ((⟨1, one_pos⟩ : {t : ℝ≥0 | t > 0}) : ℝ≥0) = hb' (π (Y i ω)) := by simp [hb', hi]
        _ ≤ _ := single_le_sum (f := fun j ↦ hb' (π (Y j ω))) (fun _ _ ↦ zero_le) (mem_univ i)
  · calc ∑ c ∈ insert cB S, P (ev c) ≤ P (ev cB) + ∑ c ∈ S, P (ev c) := by
          by_cases hcB : cB ∈ S
          · rw [insert_eq_of_mem hcB]; exact le_add_self
          · rw [sum_insert hcB]
      _ = ∑ c ∈ S, P (ev c) := by rw [hPB, zero_add]
      _ ≤ ∑ G ∈ 𝒢, P (ev (pair (hG G) ⟨tG G, htG G⟩)) :=
          sum_image_le_of_nonneg fun _ _ ↦ zero_le
      _ ≤ ∑ G ∈ 𝒢, ENNReal.ofReal (coverCost μ N G) :=
          sum_le_sum fun G hG𝒢 ↦ (measure_halfSpace_le hN hind hlaw hπ _ _).trans
            (hspec G hG𝒢).2
      _ = ENNReal.ofReal (∑ G ∈ 𝒢, coverCost μ N G) :=
          (ENNReal.ofReal_sum_of_nonneg fun G _ ↦ hcost0 G).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h𝒢cost
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Cells

/-! ### Quantization of a finite family -/

/-- Cells of the quantization of a finite family indexed by `ι` at `K + 1` levels: the level of
every function of the family, or a null cell. -/
private def Cell (ι : Type*) (K : ℕ) : Type _ := Option (ι → Fin (K + 1))

open Classical in
private noncomputable instance (ι : Type*) [Fintype ι] (K : ℕ) : Fintype (Cell ι K) :=
  inferInstanceAs (Fintype (Option (ι → Fin (K + 1))))

open Classical in
private noncomputable instance (ι : Type*) [Fintype ι] (K : ℕ) : DecidableEq (Cell ι K) :=
  inferInstanceAs (DecidableEq (Option (ι → Fin (K + 1))))

private instance (ι : Type*) (K : ℕ) : MeasurableSpace (Cell ι K) := ⊤

private instance (ι : Type*) (K : ℕ) : MeasurableSingletonClass (Cell ι K) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-- A supremum over a finite set in `ℝ≥0` is a finite supremum. -/
private lemma biSup_eq_sup {ι : Type*} {s : Set ι} (hs : s.Finite) (g : ι → ℝ≥0) :
    ⨆ i ∈ s, g i = hs.toFinset.sup g := by
  refine le_antisymm (ciSup₂_le' fun i hi ↦ le_sup (hs.mem_toFinset.2 hi))
    (Finset.sup_le fun i hi ↦ ?_)
  refine le_ciSup₂ (f := fun i (_ : i ∈ s) ↦ g i) ⟨hs.toFinset.sup g, ?_⟩ i
    (hs.mem_toFinset.1 hi)
  rintro x hx
  obtain ⟨j, hj, rfl⟩ : ∃ j ∈ s, g j = x := by simpa using hx
  exact le_sup (hs.mem_toFinset.2 hj)

/-- The theorem for a finite family `𝓖` of measurable functions bounded almost everywhere by `C`,
with the supremum written as a finite supremum. -/
private lemma cover_of_finset {𝕋 Ω : Type*} [MeasurableSpace 𝕋] [MeasurableSpace Ω]
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {Y : Fin N → Ω → 𝕋} (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) ν P)
    (𝓖 : Finset (𝕋 → ℝ≥0)) (hmeas : ∀ f ∈ 𝓖, Measurable f) {C : ℝ≥0}
    (hC : ∀ f ∈ 𝓖, ∀ᵐ y ∂ν, f y ≤ C)
    (hpos : 0 < ∫⁻ ω, ((𝓖.sup fun f ↦ (N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω) : ℝ≥0) : ℝ≥0∞) ∂P)
    (htop : ∫⁻ ω, ((𝓖.sup fun f ↦ (N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω) : ℝ≥0) : ℝ≥0∞) ∂P < ∞) :
    ∃ 𝓒 : Finset ({g : 𝕋 → ℝ≥0 // Measurable g} × {t : ℝ≥0 | t > 0}),
      {ω | ((𝓖.sup fun f ↦ (N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω) : ℝ≥0) : ℝ≥0∞) ≥
          ((1025 : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ ω, ((𝓖.sup fun f ↦ (N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω) : ℝ≥0) : ℝ≥0∞) ∂P} ⊆
        ⋃ c ∈ 𝓒, {ω | (c.2 : ℝ≥0) ≤ (N : ℝ≥0)⁻¹ * ∑ i, (c.1 : 𝕋 → ℝ≥0) (Y i ω)} ∧
      ∑ c ∈ 𝓒, P {ω | (c.2 : ℝ≥0) ≤ (N : ℝ≥0)⁻¹ * ∑ i, (c.1 : 𝕋 → ℝ≥0) (Y i ω)} ≤ 2⁻¹ := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set S : Ω → ℝ≥0 := fun ω ↦ 𝓖.sup fun f ↦ (N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω) with hS
  set E := ∫⁻ ω, (S ω : ℝ≥0∞) ∂P
  set εn : ℝ≥0 := E.toNNReal
  have hεE : (εn : ℝ≥0∞) = E := ENNReal.coe_toNNReal htop.ne
  have hεpos : 0 < εn := by
    refine pos_iff_ne_zero.2 fun h ↦ hpos.ne' ?_
    rw [← hεE, h, ENNReal.coe_zero]
  set K := ⌊C / εn⌋₊
  let q : 𝕋 → {f // f ∈ 𝓖} → ℕ := fun y f ↦ ⌊f.1 y / εn⌋₊
  have hq : Measurable q :=
    Measurable.of_eval fun f : {f // f ∈ 𝓖} ↦ ((hmeas f.1 f.2).div_const εn).nat_floor
  let Φ : ({f // f ∈ 𝓖} → ℕ) → Cell {f // f ∈ 𝓖} K := fun k ↦
    if h : ∀ f, k f ≤ K then some fun f ↦ ⟨k f, Nat.lt_succ_of_le (h f)⟩ else none
  let π : 𝕋 → Cell {f // f ∈ 𝓖} K := Φ ∘ q
  have hπ : Measurable π := (measurable_of_countable Φ).comp hq
  let lam : {f // f ∈ 𝓖} → Cell {f // f ∈ 𝓖} K → ℝ≥0 := fun f c ↦
    Option.elim c 0 fun k ↦ ((k f : ℕ) : ℝ≥0) * εn
  have hπ_some : ∀ y (h : ∀ f, q y f ≤ K),
      π y = some fun f ↦ ⟨q y f, Nat.lt_succ_of_le (h f)⟩ := fun y h ↦ dite_eq_left h
  let b₀ : Cell {f // f ∈ 𝓖} K := none
  have hπ_none : ∀ y, ¬ (∀ f, q y f ≤ K) → π y = b₀ := fun y h ↦ dite_eq_right h
  have hlam_le : ∀ f y, lam f (π y) ≤ f.1 y := by
    intro f y
    by_cases h : ∀ f, q y f ≤ K
    · rw [hπ_some y h]
      calc ((⌊f.1 y / εn⌋₊ : ℕ) : ℝ≥0) * εn ≤ f.1 y / εn * εn := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = f.1 y := div_mul_cancel₀ _ hεpos.ne'
    · rw [hπ_none y h]
      exact bot_le (a := f.1 y)
  have hlam_lt : ∀ f y, π y ≠ b₀ → f.1 y < lam f (π y) + εn := by
    intro f y hy
    by_cases h : ∀ f, q y f ≤ K
    · rw [hπ_some y h]
      calc f.1 y = f.1 y / εn * εn := (div_mul_cancel₀ _ hεpos.ne').symm
        _ < (⌊f.1 y / εn⌋₊ + 1) * εn := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hεpos
        _ = ((⌊f.1 y / εn⌋₊ : ℕ) : ℝ≥0) * εn + εn := by ring
    · exact absurd (hπ_none y h) hy
  have hnull : ν.map π {b₀} = 0 := by
    rw [Measure.map_apply hπ (measurableSet_singleton _)]
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 ((Finset.eventually_all 𝓖).2 hC))
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hy ⊢
    intro hall
    rw [hπ_some y fun f ↦ Nat.floor_le_floor (by gcongr; exact hall f.1 f.2)] at hy
    exact Option.some_ne_none _ hy
  set Λ : Finset (Cell {f // f ∈ 𝓖} K → ℝ≥0) := univ.image lam
  have hscore_le : ∀ (x : Fin N → Cell {f // f ∈ 𝓖} K) (c : ℝ≥0),
      (∀ f, ∑ j, lam f (x j) ≤ c) → score Λ (count x) ≤ c := by
    intro x c h
    refine Finset.sup_le fun l hl ↦ ?_
    obtain ⟨f, -, rfl⟩ := mem_image.1 hl
    rw [sum_count_mul]
    exact h f
  have hle_score : ∀ (x : Fin N → Cell {f // f ∈ 𝓖} K) f,
      ∑ j, lam f (x j) ≤ score Λ (count x) := by
    intro x f
    rw [← sum_count_mul]
    exact le_sup (f := fun l : Cell {f // f ∈ 𝓖} K → ℝ≥0 ↦ ∑ c, (count x c : ℝ≥0) * l c)
      (mem_image_of_mem _ (mem_univ f))
  have hS_ge : ∀ ω, ∀ f ∈ 𝓖, ∑ i, f (Y i ω) ≤ N * S ω := by
    intro ω f hf
    calc ∑ i, f (Y i ω) = N * ((N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω)) := by
          rw [mul_inv_cancel_left₀ hN0]
      _ ≤ N * S ω := by
          gcongr
          exact le_sup (f := fun f ↦ (N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω)) hf
  have hscoreS : ∀ ω, score Λ (count fun i ↦ π (Y i ω)) ≤ N * S ω := fun ω ↦
    hscore_le _ _ fun f ↦ (sum_le_sum fun i _ ↦ hlam_le f (Y i ω)).trans (hS_ge ω f.1 f.2)
  set θ : ℝ := N * (εn : ℝ) with hθ
  have hθpos : 0 < θ := mul_pos (Nat.cast_pos.2 hN) (NNReal.coe_pos.2 hεpos)
  have hEN : ∑ y : Fin N → Cell {f // f ∈ 𝓖} K,
      (∏ j, (ν.map π {y j}).toReal) * (score Λ (count y) : ℝ) ≤ θ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hθpos.le,
      ← sum_ofReal_mul_prod _ _ fun y ↦ NNReal.coe_nonneg _]
    simp only [ENNReal.ofReal_coe_nnreal]
    rw [← lintegral_cells hind hlaw hπ (fun y ↦ (score Λ (count y) : ℝ≥0∞))]
    calc ∫⁻ ω, (score Λ (count fun i ↦ π (Y i ω)) : ℝ≥0∞) ∂P ≤ ∫⁻ ω, (N : ℝ≥0∞) * S ω ∂P :=
          lintegral_mono fun ω ↦ by
            rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
            exact ENNReal.coe_le_coe.2 (hscoreS ω)
      _ = N * E := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)
      _ = ENNReal.ofReal θ := by
          rw [hθ, ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_natCast,
            ENNReal.ofReal_coe_nnreal, hεE]
  obtain ⟨𝓒, hcov, hsum⟩ := exists_cell_cover hN hind hlaw hπ Λ hθpos hEN b₀ hnull
  refine ⟨𝓒, fun ω hω ↦ ?_, hsum⟩
  simp only [Set.mem_iUnion]
  suffices hdisj : 1024 * θ ≤ score Λ (count fun i ↦ π (Y i ω)) ∨ ∃ i, π (Y i ω) = b₀ by
    obtain ⟨c, hc, h⟩ := hcov ω hdisj
    exact ⟨c, hc, h⟩
  by_cases hb : ∃ i, π (Y i ω) = b₀
  · exact Or.inr hb
  left
  push Not at hb
  have hω' : 1025 * (εn : ℝ) ≤ S ω := by
    have hω0 : ((1025 : ℝ≥0) : ℝ≥0∞) * E ≤ S ω := hω
    have := ENNReal.toReal_mono ENNReal.coe_ne_top hω0
    rw [ENNReal.toReal_mul, ← hεE, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ENNReal.coe_toReal] at this
    exact_mod_cast this
  have hne : 𝓖.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have h0' : S ω = 0 := by simp [hS, h0]
    rw [h0'] at hω'
    have := NNReal.coe_pos.2 hεpos
    push_cast at hω'
    linarith
  obtain ⟨f₀, hf₀, hmax⟩ := exists_mem_eq_sup 𝓖 hne fun f ↦ (N : ℝ≥0)⁻¹ * ∑ i, f (Y i ω)
  have hlt : ∑ i, f₀ (Y i ω) < score Λ (count fun i ↦ π (Y i ω)) + N * εn := by
    calc ∑ i, f₀ (Y i ω) < ∑ i, (lam ⟨f₀, hf₀⟩ (π (Y i ω)) + εn) :=
          sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hlam_lt ⟨f₀, hf₀⟩ _ (hb i)
      _ = ∑ i, lam ⟨f₀, hf₀⟩ (π (Y i ω)) + N * εn := by simp [sum_add_distrib]
      _ ≤ _ := by gcongr; exact hle_score _ _
  have hSeq : (N : ℝ≥0) * S ω = ∑ i, f₀ (Y i ω) := by
    simp only [hS, hmax]
    rw [mul_inv_cancel_left₀ hN0]
  rw [← hSeq] at hlt
  have hlt' : (N : ℝ) * S ω < score Λ (count fun i ↦ π (Y i ω)) + N * εn := by
    exact_mod_cast hlt
  have := mul_le_mul_of_nonneg_left hω' (N.cast_nonneg : (0 : ℝ) ≤ N)
  rw [hθ]
  linarith

local macro "𝔼⁻[" X:term "; " P:term "]" : term => `(∫⁻ ω, ↑($X ω) ∂$P)

open Classical in
/-- **Half-space covers of large empirical suprema.** Let $N$ be a natural number, let
$Y_1, \dots, Y_N$ be independent random variables on a measure space $(\Omega, P)$ with values in
a measurable space $\mathbb{T}$, each with law $\nu$, and let $\mathcal{F}$ be a finite set of
measurable functions $\mathbb{T} \to [0, \infty)$ that are essentially bounded with respect to
$\nu$. For $f : \mathbb{T} \to [0, \infty)$ let $Z_f = \frac{1}{N} \sum_{i=1}^{N} f(Y_i)$, and
suppose $E = \mathbb{E}[\sup_{f \in \mathcal{F}} Z_f]$, computed in $[0, \infty]$, satisfies
$0 < E < \infty$. Then there is a finite set $\mathcal{C}$ of pairs $(g, t)$ with
$g : \mathbb{T} \to [0, \infty)$ measurable and $t > 0$ such that every $\omega$ with
$\sup_{f \in \mathcal{F}} Z_f(\omega) \ge 1025 E$ satisfies $Z_g(\omega) \ge t$ for some
$(g, t) \in \mathcal{C}$, and $\sum_{(g, t) \in \mathcal{C}} P(Z_g \ge t) \le 1/2$.
The condition $E > 0$ forces $N > 0$, and independence makes $P$, hence its image $\nu$, a
probability measure; the source assumes both, and this is derived here.

Source: J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a
consequence on positive empirical processes*, Ann. of Math. 199 (3) (2024), Theorem 1.3 (states it
for a Polish space $\mathbb{T}$ with its Borel $\sigma$-algebra, with some constant $L > 0$ in place
of $1025$, and with a collection $\mathcal{C}$ of pairs $(g, t)$ where $g$ is a nonnegative
function); the source does not state that $\mathcal{C}$ can be taken finite or $g$ measurable.
Dropping the Polish and Borel assumptions, the constant $1025$, the finiteness of $\mathcal{C}$ and
the measurability of $g$ are derived here. -/
public theorem exists_halfSpace_cover {N : ℕ} {𝕋 : Type*} [MeasurableSpace 𝕋]
    {ν : Measure 𝕋} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin N → Ω → 𝕋} (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) ν P)
    {𝓕 : Set {f : 𝕋 → ℝ≥0 // Measurable f ∧ MemLp f ∞ ν}} [Finite 𝓕]
    (hpos : 0 < 𝔼⁻[⨆ f ∈ 𝓕, (fun ω' ↦ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω'));
      P])
    (htop : 𝔼⁻[⨆ f ∈ 𝓕, (fun ω' ↦ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω'));
      P] < ∞) :
    ∃ 𝓒 : Finset ({g : 𝕋 → ℝ≥0 // Measurable g} × {t : ℝ≥0 | t > 0}),
      {ω | ⨆ f ∈ 𝓕, (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω) ≥
          (1025 : ℝ≥0) *
            𝔼⁻[⨆ f ∈ 𝓕, (fun ω' ↦ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω')); P]} ⊆
        ⋃ c ∈ 𝓒, {ω | c.2 ≤ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (c.1 : 𝕋 → ℝ≥0) (Y i ω)}
      ∧ ∑ c : 𝓒, P {ω | c.val.2 ≤ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (c.val.1 : 𝕋 → ℝ≥0) (Y i ω)} ≤
        2⁻¹ := by
  -- With no samples the empirical supremum is `0`, contradicting `hpos`.
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · have h0 : (⨆ f ∈ 𝓕, (0 : ℝ≥0)) = 0 :=
        le_antisymm (ciSup_le' fun _ => ciSup_le' fun _ => le_rfl) zero_le
      simp [h0] at hpos
    · exact h
  -- Independence makes `P` a probability measure, and `ν` is the law of `Y 0` under `P`.
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hlaw ⟨0, hN⟩).isProbabilityMeasure_iff.1 inferInstance
  have hfin : 𝓕.Finite := Set.toFinite 𝓕
  set F₀ := hfin.toFinset
  have key : ∀ ω, ⨆ f ∈ 𝓕, (N : ℝ≥0)⁻¹ * ∑ i, (f : 𝕋 → ℝ≥0) (Y i ω) =
      (F₀.image Subtype.val).sup fun g ↦ (N : ℝ≥0)⁻¹ * ∑ i, g (Y i ω) := fun ω ↦ by
    rw [biSup_eq_sup hfin, sup_image]
    rfl
  simp only [iSup_apply, key] at hpos htop ⊢
  have hmeas : ∀ f ∈ F₀.image Subtype.val, Measurable f := by
    simp only [mem_image]
    rintro _ ⟨g, -, rfl⟩
    exact g.2.1
  have hC : ∀ f ∈ F₀.image Subtype.val,
      ∀ᵐ y ∂ν, f y ≤ ∑ g ∈ F₀, (eLpNorm g.1 ⊤ ν).toNNReal := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
    filter_upwards [ae_le_eLpNormEssSup (μ := ν) (f := g.1)] with y hy
    have hne : eLpNorm g.1 ⊤ ν ≠ ∞ := (g.2.2 : MemLp g.1 ⊤ ν).eLpNorm_lt_top.ne
    have h1 : (g.1 y : ℝ≥0∞) ≤ eLpNorm g.1 ⊤ ν := by
      rw [eLpNorm_exponent_top (g.2.2 : MemLp g.1 ⊤ ν).aestronglyMeasurable]
      simpa using hy
    refine le_trans ?_ (single_le_sum (s := F₀)
      (f := fun g : {f : 𝕋 → ℝ≥0 // Measurable f ∧ MemLp f ⊤ ν} ↦ (eLpNorm g.1 ⊤ ν).toNNReal)
      (fun _ _ ↦ zero_le) hg)
    exact ENNReal.coe_le_coe.1 (by rwa [ENNReal.coe_toNNReal hne])
  obtain ⟨𝓒, hcov, hsum⟩ := cover_of_finset hN hind hlaw _ hmeas hC hpos htop
  exact ⟨𝓒, hcov, (sum_coe_sort 𝓒 _).trans_le hsum⟩

end MathlibExt.PositiveEmpiricalProcess
