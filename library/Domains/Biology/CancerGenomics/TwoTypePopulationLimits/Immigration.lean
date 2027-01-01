/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Limits
import Mathlib.Probability.StrongLaw

/-!
# Immigration and the first successful clone

Identify the shifted row counts with the population used in the two-type model. A single
row with a positive limit suffices to lower bound the limit of the whole population.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree hiding Noise noiseLaw

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0
local notation "Q" => Measure.infinitePi (fun _ : ℕ ↦ P)

variable {n : ℕ} {a e b d ν : ℝ} {ω : Noise} {s : ℕ → ℝ≥0∞}

/-- The joint projection of the model onto its wild tree and mutation clock preserves their
product law. -/
public theorem environment_preserving : MeasurePreserving (fun ω : Noise ↦ (ω.1, ω.2.1))
    noiseLaw environmentLaw := by
  exact measurePreserving_fst.comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc P (Measure.infinitePi fun _ : ℕ ↦
      (volume : Measure unitInterval)) Q))

/-- The original model's sequence of clone noises has the independent row law. -/
public theorem clones_preserving : MeasurePreserving (fun ω : Noise ↦ ω.2.2) noiseLaw Q := by
  unfold noiseLaw
  exact measurePreserving_snd.comp measurePreserving_snd

/-- With zero total clone rate, each mutation contributes one cell. -/
public theorem constant_clones (n : ℕ) (a e ν t : ℝ) (ω : Noise) (hg : b + d = 0) :
    mutantSize n a e b d ν t ω = mutationCount n a e ν t ω := by
  simp [mutantSize, cloneSize, hg, Nat.card_Icc]

/-- Given a positive total clone rate, locally finite births, exact immigration indices and
correct active times, the model counts precisely the cells alive in the scheduled forest. -/
public theorem mutant_rows (hg : 0 < b + d) (hf : LocallyFinite s b d (rows ω.2.2))
    {t : ℝ} (hc : roots s t = ↑(Finset.Icc 1 (mutationCount n a e ν t ω)))
    (hi : ∀ i, s i ≠ ⊤ → (s i).toReal = mutationTime n a e ν i ω) :
    mutantSize n a e b d ν t ω = (living s b d (rows ω.2.2) t).ncard := by
  rw [mutantSize, living_rows hg hf _ hc]
  refine Finset.sum_congr rfl fun i him ↦ ?_
  have hir : i ∈ roots s t := by rw [hc]; exact him
  rw [cloneSize, ite_eq_right hg.ne', hi i hir.1]

/-- With nonnegative clone rates and positive clone growth, almost surely at least one row
of positive index has a strictly positive one-founder limit and converges to it. -/
public theorem positive_row (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    ∀ᵐ y ∂Q, ∃ i : ℕ, 0 < i ∧ 0 < value 1 b d (y i) ∧
      Tendsto (fun t ↦ exp (-(b - d) * t) * popSize 1 b d t (y i)) atTop
        (𝓝 (value 1 b d (y i))) := by
  let X := fun i (y : ℕ → Ω) ↦ value 1 b d (y (i + 1))
  have hev (i : ℕ) : MeasurePreserving (fun y : ℕ → Ω ↦ y (i + 1)) Q P :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  have hm := measurable_value 1 b d
  have hI : iIndepFun X Q :=
    (iIndepFun_infinitePi (X := fun _ : ℕ ↦ value 1 b d) («P» := fun _ ↦ P)
      (fun _ ↦ hm)).precomp Nat.succ_injective
  have hl (i : ℕ) : HasLaw (X i) (wildLimitFactorLaw ((b - d) / b)) Q :=
    (single_law hb hd hr).comp (hev i).hasLaw
  obtain ⟨hi, he⟩ := value_mean 1 hb hd hr
  have hs := strong_law_ae_real X ((hev 0).integrable_comp_of_integrable hi)
    (fun _ _ h ↦ hI.indepFun h) (fun i ↦ (hl i).identDistrib (hl 0))
  have h₁ : (∫ y, X 0 y ∂Q) = 1 := by
    simpa only [Nat.cast_one, Function.comp_apply, X] using
      ((hev 0).hasLaw.integral_comp hi.aestronglyMeasurable).trans he
  rw [h₁] at hs
  filter_upwards [hs, rows_good hb hd hr] with y hy hw
  by_contra! h
  have hn : (1 : ℝ) ≤ 0 := by
    apply le_of_tendsto hy
    refine Eventually.of_forall fun n ↦ div_nonpos_of_nonpos_of_nonneg
      (Finset.sum_nonpos fun i _ ↦ ?_) (Nat.cast_nonneg _)
    exact le_of_not_gt fun hp ↦ h (i + 1) (Nat.succ_pos _) hp (hw _).2.2.1
  exact one_pos.not_ge hn

/-- With positive total event rate and a locally finite forest, if a scheduled row has a
positive normalized limit and the normalized population converges at the same rate, then the
population limit is positive. -/
public theorem positive_limit {y : ℕ → Ω} (hg : 0 < b + d) (hf : LocallyFinite s b d (rows y))
    {V : ℝ} (hV : Tendsto (fun t ↦ exp (-(b - d) * t) * size s b d (rows y) t) atTop (𝓝 V))
    {i : ℕ} (hi : s i ≠ ⊤) (hp : 0 < value 1 b d (y i))
    (hl : Tendsto (fun t ↦ exp (-(b - d) * t) * popSize 1 b d t (y i)) atTop
      (𝓝 (value 1 b d (y i)))) : 0 < V := by
  let x := (s i).toReal
  have ht : Tendsto (fun t ↦ t - x) atTop atTop := tendsto_atTop_add_const_right _ (-x) tendsto_id
  apply lt_of_lt_of_le (mul_pos (exp_pos (-(b - d) * x)) hp)
  apply le_of_tendsto_of_tendsto ((hl.comp ht).const_mul _) hV
  filter_upwards [eventually_ge_atTop x] with t htx
  have hr := hf.finite_roots t
  have hm : i ∈ hr.toFinset := hr.mem_toFinset.mpr ⟨hi, htx⟩
  have he : exp (-(b - d) * x) * exp (-(b - d) * (t - x)) = exp (-(b - d) * t) := by
    rw [← exp_add]; congr 1; ring
  simp only [Function.comp_apply, ← mul_assoc, he, size, living_rows hg hf _ hr.coe_toFinset.symm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Finset.single_le_sum (f := fun j ↦ popSize 1 b d (t - (s j).toReal) (y j))
      (fun _ _ ↦ Nat.zero_le _) hm)) (exp_pos _).le

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
