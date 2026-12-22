/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.CoalescentThinning

public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the thinning simulation of the coalescent

Degenerate samples, a deterministic run of the algorithm, the constant population size, and a
probability space on which the hypotheses of `thinningTime_coalescent` hold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess
open scoped NNReal ENNReal ProbabilityTheory

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.CoalescentThinning

open Domains.Biology.PopulationGenetics.Coalescent.CoalescentThinning

/-! ### Degenerate samples and the first stage -/

/-- A sample of one lineage has no coalescence: every time is `0`. -/
example {Ω : Type*} (Ne : ℝ → ℝ) (lam : ℝ) (E U : ℕ → ℕ → Ω → ℝ) (k : ℕ) :
    thinningTime Ne lam 1 E U k = fun _ ↦ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [thinningTime]
    simp
  · exact thinningTime_of_le Ne lam E U hk

/-- The sample is taken at time `0`. -/
example {Ω : Type*} (Ne : ℝ → ℝ) (lam : ℝ) (n : ℕ) (E U : ℕ → ℕ → Ω → ℝ) :
    thinningTime Ne lam n E U n = fun _ ↦ 0 :=
  thinningTime_of_le Ne lam E U le_rfl

/-- With two lineages, `t_1` is the first proposal kept after `0`, with the random numbers of the
stage `2`. -/
example {Ω : Type*} (Ne : ℝ → ℝ) (lam : ℝ) (E U : ℕ → ℕ → Ω → ℝ) :
    thinningTime Ne lam 2 E U 1 =
      firstAccepted (fun t ↦ (lam * Ne t)⁻¹) (fun _ ↦ 0) (E 2) (U 2) := by
  rw [show (1 : ℕ) = 2 - 1 from rfl, thinningTime_sub_one Ne lam E U (by simp),
    thinningTime_of_le Ne lam E U le_rfl]

/-! ### A deterministic run -/

/-- With `lam Ne ≡ 1` every proposal is kept; with unit increments the times of a sample of three
lineages are `t_3 = 0`, `t_2 = 1` and `t_1 = 2`. -/
example (ω : Unit) :
    thinningTime (fun _ ↦ 1) 1 3 (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) 1 ω = 2 := by
  have hstep : ∀ s : ℝ≥0, firstAccepted (fun t ↦ ((1 : ℝ) * (fun _ ↦ (1 : ℝ)) t)⁻¹)
      (fun _ ↦ (s : ℝ≥0∞)) (fun _ (_ : Unit) ↦ (1 : ℝ)) (fun _ (_ : Unit) ↦ (0 : ℝ)) ω =
      s + 1 := fun s ↦ by
    have h1 : arrivalTime (fun _ (_ : Unit) ↦ (1 : ℝ)) 1 ω = 1 := by simp [arrivalTime]
    refine le_antisymm ((iInf_le _ 0).trans (by simp [h1])) (le_iInf fun j ↦ ?_)
    simp only [one_mul, inv_one, zero_le_one, ↓reduceIte]
    gcongr
    have hj : arrivalTime (fun _ (_ : Unit) ↦ (1 : ℝ)) (j + 1) ω = j + 1 := by
      simp [arrivalTime]
    rw [hj, ENNReal.one_le_ofReal]
    linarith [j.cast_nonneg (α := ℝ)]
  have e2 : thinningTime (fun _ ↦ (1 : ℝ)) 1 3 (fun _ _ (_ : Unit) ↦ (1 : ℝ))
      (fun _ _ (_ : Unit) ↦ (0 : ℝ)) 2 = firstAccepted (fun t ↦ ((1 : ℝ) * (fun _ ↦ (1 : ℝ)) t)⁻¹)
        (thinningTime (fun _ ↦ (1 : ℝ)) 1 3 (fun _ _ (_ : Unit) ↦ (1 : ℝ))
          (fun _ _ (_ : Unit) ↦ (0 : ℝ)) 3) (fun _ (_ : Unit) ↦ (1 : ℝ))
        (fun _ (_ : Unit) ↦ (0 : ℝ)) :=
    thinningTime_sub_one (k := 3) _ _ _ _ (by simp)
  have e1 : thinningTime (fun _ ↦ (1 : ℝ)) 1 3 (fun _ _ (_ : Unit) ↦ (1 : ℝ))
      (fun _ _ (_ : Unit) ↦ (0 : ℝ)) 1 = firstAccepted (fun t ↦ ((1 : ℝ) * (fun _ ↦ (1 : ℝ)) t)⁻¹)
        (thinningTime (fun _ ↦ (1 : ℝ)) 1 3 (fun _ _ (_ : Unit) ↦ (1 : ℝ))
          (fun _ _ (_ : Unit) ↦ (0 : ℝ)) 2) (fun _ (_ : Unit) ↦ (1 : ℝ))
        (fun _ (_ : Unit) ↦ (0 : ℝ)) :=
    thinningTime_sub_one (k := 2) _ _ _ _ (by simp)
  have h2 : thinningTime (fun _ ↦ 1) 1 3 (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) 2 ω = 1 := by
    rw [e2, thinningTime_of_le _ _ _ _ le_rfl]
    simpa using hstep 0
  rw [e1]
  have h2' : thinningTime (fun _ ↦ (1 : ℝ)) 1 3 (fun _ _ (_ : Unit) ↦ (1 : ℝ))
      (fun _ _ (_ : Unit) ↦ (0 : ℝ)) 2 = fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞) := by
    funext ω'
    cases ω'
    simpa using h2
  rw [h2', hstep 1]
  norm_num

/-! ### Constant population size -/

/-- With a constant population size `N`, the bound `lam = 1 / N` and `C = C(k, 2)`, given
`t_n, …, t_k`, the next time exceeds `x ≥ t_k` with probability `exp (-(C / N) (x - t_k))`: the
holding times of Kingman's coalescent with pair coalescence rate `1 / N`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : ℝ} (hN : 0 < N) {n : ℕ}
    {E U : ℕ → ℕ → Ω → ℝ}
    (hEm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (E k i))
    (hUm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (U k i))
    (hE : ∀ k ∈ Finset.Icc 2 n, ∀ i, HasLaw (E k i) (expMeasure ((k.choose 2 : ℝ) * N⁻¹)) μ)
    (hU : ∀ k ∈ Finset.Icc 2 n, ∀ i, pdf.IsUniform (U k i) (Set.Icc 0 1) μ)
    (hind : iIndepFun (fun j : (Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ) ↦
      Sum.elim (fun j ↦ E j.1 j.2) (fun j ↦ U j.1 j.2) j) μ)
    {k : ℕ} (hk : k ∈ Finset.Icc 2 n) (x : ℝ≥0) :
    μ⟦{ω | (x : ℝ≥0∞) < thinningTime (fun _ ↦ N) N⁻¹ n E U (k - 1) ω} |
        ⨆ j ∈ Finset.Icc k n, MeasurableSpace.comap (thinningTime (fun _ ↦ N) N⁻¹ n E U j)
          inferInstance⟧ =ᵐ[μ]
      fun ω ↦ if thinningTime (fun _ ↦ N) N⁻¹ n E U k ω ≤ x then
        Real.exp (-((k.choose 2 : ℝ) / N * (x - (thinningTime (fun _ ↦ N) N⁻¹ n E U k ω).toReal)))
      else 1 := by
  have h := (thinningTime_coalescent measurable_const (fun _ _ ↦ hN) (fun _ _ ↦ le_rfl) hEm hUm hE
    hU hind).2.1 k hk x
  refine h.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  split_ifs <;> ring_nf

/-! ### The hypotheses hold on a product space -/

/-- The index type of the random numbers for a sample of `n` lineages. -/
abbrev Idx (n : ℕ) := (Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ)

/-- The laws of the random numbers with `lam = 1`: `E k i ∼ Exp(C(k, 2))` and
`U k i ∼ Uniform[0, 1]`. -/
noncomputable def law (n : ℕ) : Idx n → Measure ℝ
  | Sum.inl j => expMeasure ((j.1.1.choose 2 : ℕ) : ℝ)
  | Sum.inr _ => cond volume (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureLaw (n : ℕ) (j : Idx n) :
    IsProbabilityMeasure (law n j) := by
  rcases j with ⟨⟨k, hk⟩, i⟩ | j
  · have hk' := Finset.mem_Icc.1 hk
    exact isProbabilityMeasure_expMeasure (by exact_mod_cast Nat.choose_pos (show 2 ≤ k by omega))
  · exact cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc])

/-- The coordinate random numbers on the product space (`0` outside the stages `2, …, n`). -/
noncomputable def coordE (n : ℕ) (k i : ℕ) (ω : Idx n → ℝ) : ℝ :=
  if h : k ∈ Finset.Icc 2 n then ω (Sum.inl (⟨k, h⟩, i)) else 0

/-- See `coordE`. -/
noncomputable def coordU (n : ℕ) (k i : ℕ) (ω : Idx n → ℝ) : ℝ :=
  if h : k ∈ Finset.Icc 2 n then ω (Sum.inr (⟨k, h⟩, i)) else 0

/-- **Non-vacuity of `thinningTime_coalescent`**: with `Ne ≡ 1` and `lam = 1`, the coordinates of
the product of the laws `law n` satisfy all its hypotheses. -/
theorem thinningTime_coalescent_hyps (n : ℕ) :
    (∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (coordE n k i)) ∧
    (∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (coordU n k i)) ∧
    (∀ k ∈ Finset.Icc 2 n, ∀ i, HasLaw (coordE n k i) (expMeasure ((k.choose 2 : ℝ) * 1))
      (Measure.infinitePi (law n))) ∧
    (∀ k ∈ Finset.Icc 2 n, ∀ i, pdf.IsUniform (coordU n k i) (Set.Icc 0 1)
      (Measure.infinitePi (law n))) ∧
    iIndepFun (fun j : Idx n ↦ Sum.elim (fun j ↦ coordE n j.1 j.2) (fun j ↦ coordU n j.1 j.2) j)
      (Measure.infinitePi (law n)) := by
  have hE : ∀ k (hk : k ∈ Finset.Icc 2 n) i,
      coordE n k i = fun ω ↦ ω (Sum.inl (⟨k, hk⟩, i)) := fun k hk i ↦ by
    funext ω; simp [coordE, hk]
  have hU : ∀ k (hk : k ∈ Finset.Icc 2 n) i,
      coordU n k i = fun ω ↦ ω (Sum.inr (⟨k, hk⟩, i)) := fun k hk i ↦ by
    funext ω; simp [coordU, hk]
  refine ⟨fun k hk i ↦ ?_, fun k hk i ↦ ?_, fun k hk i ↦ ?_, fun k hk i ↦ ?_, ?_⟩
  · rw [hE k hk i]; exact measurable_pi_apply _
  · rw [hU k hk i]; exact measurable_pi_apply _
  · rw [hE k hk i, mul_one]
    exact ⟨(measurable_pi_apply _).aemeasurable, by
      simpa [law] using Measure.infinitePi_map_eval (law n) (Sum.inl (⟨k, hk⟩, i))⟩
  · rw [hU k hk i]
    exact ⟨(measurable_pi_apply _).aemeasurable, by
      simpa [law] using Measure.infinitePi_map_eval (law n) (Sum.inr (⟨k, hk⟩, i))⟩
  · have h := iIndepFun_infinitePi (P := law n) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
    convert h using 1
    funext j
    rcases j with ⟨⟨k, hk⟩, i⟩ | ⟨⟨k, hk⟩, i⟩
    · exact hE k hk i
    · exact hU k hk i

/-- Hence, on that space, a sample of three lineages coalesces as Kingman's coalescent: given
`t_3 = 0`, `t_2 > x` with probability `e^{-3 x}`. -/
example (x : ℝ≥0) :
    (Measure.infinitePi (law 3))⟦{ω | (x : ℝ≥0∞) <
        thinningTime (fun _ ↦ 1) 1 3 (coordE 3) (coordU 3) 2 ω} |
        MeasurableSpace.comap (thinningTime (fun _ ↦ 1) 1 3 (coordE 3) (coordU 3) 3)
          inferInstance⟧ =ᵐ[Measure.infinitePi (law 3)]
      fun _ ↦ Real.exp (-(3 * x)) := by
  obtain ⟨hEm, hUm, hE, hU, hind⟩ := thinningTime_coalescent_hyps 3
  have h := (thinningTime_coalescent measurable_const (fun _ _ ↦ one_pos)
    (fun _ _ ↦ by norm_num) hEm hUm hE hU hind).2.2 3 (by simp) x
  refine h.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [thinningTime_of_le _ _ _ _ le_rfl]
  simp [Nat.choose, mul_comm]

/-- Under `Ne ≡ 1`, `∫_0^x 1 = x → ∞`, so `thinningTime_coalescent_finite` concludes almost sure
finiteness and strict ordering `0 = t_3 < t_2 < t_1 < ⊤`. -/
example :
    ∀ᵐ ω ∂(Measure.infinitePi (law 3)),
      thinningTime (fun _ ↦ 1) 1 3 (coordE 3) (coordU 3) 3 ω <
        thinningTime (fun _ ↦ 1) 1 3 (coordE 3) (coordU 3) 2 ω ∧
      thinningTime (fun _ ↦ 1) 1 3 (coordE 3) (coordU 3) 2 ω <
        thinningTime (fun _ ↦ 1) 1 3 (coordE 3) (coordU 3) 1 ω ∧
      thinningTime (fun _ ↦ 1) 1 3 (coordE 3) (coordU 3) 1 ω ≠ ⊤ := by
  obtain ⟨hEm, hUm, hE, hU, hind⟩ := thinningTime_coalescent_hyps 3
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ ∫ _ in (0 : ℝ)..x, ((1 : ℝ)⁻¹))
      Filter.atTop Filter.atTop := by
    exact Filter.tendsto_id.congr fun x ↦ by simp
  have h := (thinningTime_coalescent_finite measurable_const (fun _ _ ↦ one_pos)
    (fun _ _ ↦ by norm_num) hdiv hEm hUm hE hU hind).1
  filter_upwards [h] with ω ⟨hfin, hlt⟩
  exact ⟨hlt 3 (by simp), hlt 2 (by simp), hfin 1 (by simp)⟩

end DomainsTest.Biology.PopulationGenetics.Coalescent.CoalescentThinning
