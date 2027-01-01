/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Data.ZMod.Basic
public import CSLibExt.Coding.Hamming74
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Bounded-distance decoding over a binary symmetric channel

For a binary code of length `n` with minimum distance at least
`2t + 1`, bounded-distance decoding over a binary symmetric channel
with crossover probability `delta` fails only when more than `t`
symbols are flipped, so the decoding error probability is at most
the binomial tail `ProbabilityTheory.binomTail n (t + 1) delta`.
The Hamming (7,4) case (`t = 1`) is included. The binomial tail is
the canonical `MathlibExt.Probability.Distributions.BinomialTail`
definition, not a local copy.
-/

@[expose] public section

open ProbabilityTheory

namespace Cslib.CodingTheory.BoundedDistanceBSC

/-- Binary symmetric channel law on error words: product
(`Measure.pi`) of IID `Bernoulli(delta)` flips, where flip value `1`
has probability `delta` and `0` has probability `1 - delta`. -/
noncomputable def bscMeasure (n : ℕ) (delta : ℝ) (hdelta0 : 0 ≤ delta)
    (hdelta1 : delta ≤ 1) :
    MeasureTheory.Measure (Fin n → ZMod 2) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n =>
      ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0
        ⟨delta, Set.mem_Icc.mpr ⟨hdelta0, hdelta1⟩⟩)

/-- The BSC law is a probability measure. -/
private instance bsc_isProbabilityMeasure (n : ℕ) (delta : ℝ) (hdelta0 : 0 ≤ delta)
    (hdelta1 : delta ≤ 1) :
    MeasureTheory.IsProbabilityMeasure (bscMeasure n delta hdelta0 hdelta1) := by
  unfold bscMeasure
  infer_instance

/-- Every nonzero element of `ZMod 2` equals `1`. -/
private lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  have h : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  exact h x hx

/-- The `bscMeasure` mass of a singleton error word. -/
private lemma bsc_real_singleton (n : ℕ) (delta : ℝ) (hdelta0 : 0 ≤ delta)
    (hdelta1 : delta ≤ 1) (e : Fin n → ZMod 2) :
    (bscMeasure n delta hdelta0 hdelta1).real {e} =
      delta ^ hammingNorm e * (1 - delta) ^ (n - hammingNorm e) := by
  rw [bscMeasure, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton,
    ENNReal.toReal_prod]
  calc
    _ = ∏ i, (if e i ≠ 0 then delta else 1 - delta) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← MeasureTheory.measureReal_def]
      by_cases hi : e i = 0
      · simp [hi]
      · simp [zmod2_eq_one_of_ne_zero _ hi]
    _ = _ := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
        Finset.filter_not (p := fun i => e i ≠ 0),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
        Fintype.card_fin, hammingNorm]

/-- Error words of a given weight biject with `j`-subsets of positions. -/
private lemma card_filter_weight_eq_choose (n j : ℕ) :
    (Finset.univ.filter
      (fun e : Fin n → ZMod 2 => hammingNorm e = j)).card =
      n.choose j := by
  simpa [Hamming.sphere] using Hamming.card_sphere (0 : Fin n → ZMod 2) j

/-- A block error forces error weight at least `t + 1`, given that
every error of weight at most `t` is corrected. -/
theorem weight_gt_t_of_decode_ne (n k t : ℕ)
    (encode : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (decode : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hcorrect : ∀ (msg : Fin k → ZMod 2) (e : Fin n → ZMod 2),
      hammingNorm e ≤ t → decode (encode msg + e) = encode msg)
    (m : Fin k → ZMod 2) (e : Fin n → ZMod 2)
    (hbad : decode (encode m + e) ≠ encode m) :
    t + 1 ≤ hammingNorm e := by
  by_contra h
  have hle : hammingNorm e ≤ t := by omega
  exact hbad (hcorrect m e hle)

/-- For `0 ≤ δ ≤ 1`, the BSC law on `𝔽₂^n` gives the error words of weight at least `k`
probability `∑_{i=k}^{n} C(n, i) δ^i (1 - δ)^(n - i)`. -/
theorem bsc_real_weight_ge_eq_binomTail (n k : ℕ) (delta : ℝ)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    (bscMeasure n delta hdelta0 hdelta1).real
        {e : Fin n → ZMod 2 | k ≤ hammingNorm e} =
      binomTail n k delta := by
  have hevent : {e : Fin n → ZMod 2 | k ≤ hammingNorm e} =
      ↑(Finset.univ.filter (fun e : Fin n → ZMod 2 => hammingNorm e ∈ Finset.Icc k n)) := by
    ext e
    have hle : hammingNorm e ≤ n := hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n)
    simp [hle]
  rw [hevent, ← MeasureTheory.sum_measureReal_singleton]
  simp_rw [bsc_real_singleton]
  rw [← Finset.sum_fiberwise_eq_sum_filter' Finset.univ (Finset.Icc k n)
    (fun e : Fin n → ZMod 2 => hammingNorm e) (fun j => delta ^ j * (1 - delta) ^ (n - j))]
  simp only [Finset.sum_const, card_filter_weight_eq_choose, nsmul_eq_mul, binomTail, mul_assoc]

/-- **Bounded-distance BSC block-error bound.** A decoder correcting
every error of weight at most `t` has block-error probability under
IID `Bernoulli(delta)` flips at most `binomTail n (t + 1) delta`. -/
theorem boundedDistance_bsc_error_le_binomTail (n k t : ℕ)
    (encode : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (decode : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hcorrect : ∀ (msg : Fin k → ZMod 2) (e : Fin n → ZMod 2),
      hammingNorm e ≤ t → decode (encode msg + e) = encode msg)
    (m : Fin k → ZMod 2) (delta : ℝ) (hdelta0 : 0 ≤ delta)
    (hdelta1 : delta ≤ 1) :
    (bscMeasure n delta hdelta0 hdelta1).real
        {e : Fin n → ZMod 2 | decode (encode m + e) ≠ encode m} ≤
      binomTail n (t + 1) delta := by
  have hsub : {e : Fin n → ZMod 2 | decode (encode m + e) ≠ encode m} ⊆
      {e : Fin n → ZMod 2 | t + 1 ≤ hammingNorm e} := by
    intro e he
    exact weight_gt_t_of_decode_ne n k t encode decode hcorrect m e he
  have hle := MeasureTheory.measureReal_mono hsub
    (MeasureTheory.measure_lt_top (bscMeasure n delta hdelta0 hdelta1)
      {e : Fin n → ZMod 2 | t + 1 ≤ hammingNorm e}).ne
  rw [bsc_real_weight_ge_eq_binomTail n (t + 1) delta hdelta0 hdelta1] at hle
  exact hle

/-- If `t >= n`, every error is corrected and block-error
probability is `0`. -/
theorem boundedDistance_bsc_error_eq_zero_of_le (n k t : ℕ)
    (encode : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (decode : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hcorrect : ∀ (msg : Fin k → ZMod 2) (e : Fin n → ZMod 2),
      hammingNorm e ≤ t → decode (encode msg + e) = encode msg)
    (hnt : n ≤ t) (m : Fin k → ZMod 2) (delta : ℝ)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    (bscMeasure n delta hdelta0 hdelta1).real
        {e : Fin n → ZMod 2 | decode (encode m + e) ≠ encode m} = 0 := by
  have hsub : {e : Fin n → ZMod 2 | decode (encode m + e) ≠ encode m} ⊆ ∅ := by
    intro e he
    exact he (hcorrect m e (hammingNorm_le_card_fintype.trans (by simpa using hnt)))
  have hle := MeasureTheory.measureReal_mono hsub
    (MeasureTheory.measure_lt_top (bscMeasure n delta hdelta0 hdelta1) ∅).ne
  rw [MeasureTheory.measureReal_empty] at hle
  exact le_antisymm hle MeasureTheory.measureReal_nonneg


/-- The concrete Hamming (7,4) code of `Cslib.CodingTheory.Hamming74`
over the BSC: since its decoder corrects every error of weight at
most `1` (`Hamming74.decode_add`), the block-error probability is at
most `ProbabilityTheory.binomTail 7 2 delta`. -/
theorem hamming74_bsc_error_le (m : Fin 4 → ZMod 2) (delta : ℝ)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    (bscMeasure 7 delta hdelta0 hdelta1).real
        {e : Fin 7 → ZMod 2 | Cslib.CodingTheory.Hamming74.decode
          (Cslib.CodingTheory.Hamming74.encode m + e)
          ≠ Cslib.CodingTheory.Hamming74.encode m}
      ≤ ProbabilityTheory.binomTail 7 2 delta :=
  boundedDistance_bsc_error_le_binomTail 7 4 1
    Cslib.CodingTheory.Hamming74.encode Cslib.CodingTheory.Hamming74.decode
    (fun msg e he => Cslib.CodingTheory.Hamming74.decode_add
      (Cslib.CodingTheory.Hamming74.encode_mem_code msg) he)
    m delta hdelta0 hdelta1

end Cslib.CodingTheory.BoundedDistanceBSC
