/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007

/-!
# Tests for Poisson genericity of Martin-Löf random sequences
-/

open Filter MeasureTheory Topology
open MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted

-- A prefix is read in order from position `0`.
example : IsPrefix [true, false] (· == 0) ∧ ¬ IsPrefix [false, true] (· == 0) := by
  constructor
  · rintro (_ | _ | i) h
    · rfl
    · rfl
    · simp at h
  · intro h
    simpa using h 0 (by simp)

-- The constant sequence is not Martin-Löf random: the strings `1ᵐ` form a test that catches it.
example : ¬ IsMartinLofRandom fun _ => true := by
  have hU : IsMartinLofTest fun m => {σ | σ.length = m ∧ ∀ b ∈ σ, b = true} := by
    constructor
    · apply (PrimrecPred.computablePred _).to_re
      exact .and (Primrec.eq.comp (Primrec.list_length.comp .snd) .fst)
        ((PrimrecPred.forall_mem_list (Primrec.eq.comp .id (.const true))).comp .snd)
    · intro m
      have hs : {x : ℕ → Bool | ∃ σ ∈ {σ : List Bool | σ.length = m ∧ ∀ b ∈ σ, b = true},
          IsPrefix σ x} ⊆ Set.pi (Finset.range m) fun _ => {true} := by
        rintro x ⟨σ, ⟨rfl, hσ⟩, hx⟩ i hi
        have hi' := Finset.mem_range.mp hi
        exact (hx i hi').symm.trans (hσ _ (List.getElem_mem hi'))
      refine (measure_mono hs).trans_eq ?_
      rw [coinMeasure, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _,
        Finset.prod_const, Finset.card_range, ← ofReal_measureReal, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_inv_of_pos two_pos]
      norm_num
  intro h
  obtain ⟨m, hm⟩ := h _ hU
  exact hm (List.replicate m true) ⟨by simp, by simp⟩ fun i _ => by simp

-- Some sequence is Martin-Löf random, so the theorem has instances.
example : ∃ x, IsMartinLofRandom x ∧ IsPoissonGeneric x := by
  have hT : {U : ℕ → Set (List Bool) | IsMartinLofTest U}.Countable := by
    refine (Set.countable_range fun (c : Nat.Partrec.Code) (m : ℕ) =>
      {σ : List Bool | (c.eval (Encodable.encode (m, σ))).Dom}).mono ?_
    rintro U ⟨hU, -⟩
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hU
    refine ⟨c, funext fun m => Set.ext fun σ => ?_⟩
    simp [hc, Part.assert]
  have h (U) (hU : IsMartinLofTest U) :
      ∀ᵐ x ∂coinMeasure, ∃ m, ∀ σ ∈ U m, ¬ IsPrefix σ x := by
    refine ae_iff.mpr (nonpos_iff_eq_zero.mp (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one)
      fun m => (measure_mono fun x hx => ?_).trans ((hU.2 m).trans_eq (by simp))))
    push Not at hx
    exact hx m
  have : IsProbabilityMeasure coinMeasure := by
    unfold coinMeasure
    infer_instance
  obtain ⟨x, hx⟩ := ((ae_ball_iff hT).mpr h).exists
  exact ⟨x, hx, martinLofRandomIsPoissonGeneric_holds x hx⟩

-- In every Martin-Löf random sequence, the share of the words of length `n` that are missing from
-- the first `2ⁿ` starting positions tends to `e⁻¹`.
example {x : ℕ → Bool} (hx : IsMartinLofRandom x) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter fun w : Fin n → Bool => occurrences x (2 ^ n) n w = 0).card : ℝ) /
        2 ^ n) atTop (𝓝 (Real.exp (-1))) := by
  have he (n : ℕ) : ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n := by
    norm_cast
    exact Nat.floor_natCast _
  simpa [he] using martinLofRandomIsPoissonGeneric_holds x hx 1 (by norm_num) 0
