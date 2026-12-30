/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RademacherComplexity
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Single-scale covering bound for Rademacher complexity

For a set `A` of value vectors on a sample of size `n`, the empirical Rademacher
complexity is bounded through a finite proper cover: every point of `A` is close to a
centre, so the complexity is at most the covering radius plus the complexity of the finite
centre set, which Massart's finite-class lemma bounds by the norm bound times the root of
twice the log of the cover size over `n`.

The covering number is the Mathlib proper covering number (`Metric.coveringNumber`) of the
Euclidean image of `A` at radius `α √n`, so a later chaining argument can reuse this API.
A proper cover has its centres inside the covered set.

Primary source: M. Telgarsky, *Deep learning theory* lecture notes, version 2021-10-27,
Section 15, Definition 15.1 (proper cover and covering number) and Theorem 15.1
(single-scale bound). The Atlas complexity is the unnormalized quantity divided by `n`, so
the divided bound is `r / √n + B * √(2 * log V.ncard) / n`; with empirical `L2`
radius `α`, empirical `L2` norm at most a nonnegative bound `b` (the average of
squared coordinates at most `b ^ 2`), and `N` any natural upper bound on the
empirical covering number at scale `α`, the bound is `α + b * √(2 * log N / n)`,
and with empirical `L2` norm at most one this is `α + √(2 * log N / n)`. Shalev-Shwartz
and Ben-David, Chapter 27, is a cross-check only: it states no standalone single-scale
lemma and uses improper covers.

Main results:

* `rademacherComplexity_le_of_finiteCover`: the finite-cover form.
* `rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le`: the general
  covering-number form.
* `rademacherComplexity_le_add_sqrt_log_coveringNumber`: the covering-number form, a
  corollary of the general covering-number form.
* `rademacherComplexity_sampleValues_le_of_le`: the general function-class form.
* `rademacherComplexity_sampleValues_le`: the function-class form, a corollary of the
  general function-class form.
* `sqrt_mul_empiricalL2Dist`: the empirical-distance bridge.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Rademacher

open Real
open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype (rademacherSign card_sign_vectors
  norm_rademacherSign)
open scoped NNReal

variable {n : ℕ}

/-- The empirical `L2` distance between two value vectors: the square root of the mean
squared coordinate difference. -/
noncomputable def empiricalL2Dist (a b : Fin n → ℝ) : ℝ := √((n : ℝ)⁻¹ * ∑ i, (a i - b i) ^ 2)

/-- The value vectors of a function class `F` on a fixed sample `S`: one vector
`(f (S 0), …, f (S (n - 1)))` per function `f ∈ F`. -/
def sampleValues {Z : Type*} (F : Set (Z → ℝ)) (S : Fin n → Z) : Set (Fin n → ℝ) :=
  (fun f i => f (S i)) '' F

/-- The empirical covering number of `A` at scale `α`: the Mathlib proper covering number
of the Euclidean image of `A` at radius `α √n`. The cover is proper, with centres inside
the set, matching the primary source definition. The radius `α √n` is the Euclidean form
of the empirical radius `α` by `sqrt_mul_empiricalL2Dist`. -/
noncomputable def empiricalCoveringNumber (α : ℝ≥0) (A : Set (Fin n → ℝ)) : ℕ∞ :=
  Metric.coveringNumber (α * NNReal.sqrt n) (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n)))

/-- Cauchy-Schwarz bound on one sign correlation: the correlation of the signs with a
vector is at most `√n` times the Euclidean norm of the vector. -/
private lemma signCorr_le_sqrt_mul {n : ℕ} (ε : Fin n → Bool) (d : Fin n → ℝ) :
    signCorr ε d ≤ √↑n * √(∑ i, d i ^ 2) := by
  have h (i : Fin n) : rademacherSign ℝ ε i ^ 2 = 1 := by
    rw [← sq_abs, ← Real.norm_eq_abs, norm_rademacherSign, one_pow]
  simpa [signCorr, h] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (rademacherSign ℝ ε) d

/-- **Single-scale bound, finite-cover form**: if `V ⊆ A` is finite and every point of `A`
is within Euclidean distance `r` of `V`, while every point of `A` has Euclidean norm at
most `B`, with both the radius and the norm bound nonnegative, then the complexity is at
most `r / √n` plus `B` times the root of twice the log of the size of `V`, over `n`. The
radius must be nonnegative: the empty set has complexity zero and is vacuously covered,
and since the logarithm of zero is zero the empty case then holds. -/
theorem rademacherComplexity_le_of_finiteCover {A V : Set (Fin n → ℝ)} {r B : ℝ}
    (hV : V.Finite) (hVA : V ⊆ A) (hr : 0 ≤ r)
    (hcov : ∀ a ∈ A, ∃ b ∈ V, √(∑ i, (a i - b i) ^ 2) ≤ r)
    (hB : 0 ≤ B) (hnorm : ∀ a ∈ A, ∑ i, a i ^ 2 ≤ B ^ 2) :
    rademacherComplexity A ≤ r / √n + B * √(2 * log V.ncard) / n
  := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp only [Set.subset_empty_iff.1 hVA, rademacherComplexity, supCorr, Set.image_empty,
        Real.sSup_empty, Finset.sum_const_zero, mul_zero, Set.ncard_empty, Nat.cast_zero,
        Real.log_zero, Real.sqrt_zero, zero_div, add_zero]
      positivity
    have hVne : V.Nonempty := by
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb, -⟩ := hcov a ha
      exact ⟨b, hb⟩
    have hε (ε : Fin n → Bool) : supCorr A ε ≤ supCorr V ε + √n * r := by
      refine csSup_le (hAne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hbr⟩ := hcov a ha
      rw [← add_sub_cancel b a, signCorr_add]
      exact add_le_add (le_csSup (hV.image _).bddAbove ⟨b, hb, rfl⟩)
        ((signCorr_le_sqrt_mul ε _).trans (mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)))
    have hsum := Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) => hε ε
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_sign_vectors,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hM := rademacherComplexity_le_of_finite hV hVne hB fun b hb => hnorm b (hVA hb)
    calc (n : ℝ)⁻¹ * ((2 ^ n)⁻¹ * ∑ ε, supCorr A ε)
        ≤ (n : ℝ)⁻¹ * ((2 ^ n)⁻¹ * (∑ ε, supCorr V ε + 2 ^ n * (√n * r))) := by gcongr
      _ = r / √n + rademacherComplexity V := by
          rw [mul_add (2 ^ n : ℝ)⁻¹, inv_mul_cancel_left₀ (by positivity), mul_add,
            ← mul_assoc _ √(n : ℝ), inv_mul_eq_div (n : ℝ) √n, Real.sqrt_div_self',
            rademacherComplexity]
          ring
      _ ≤ _ := by gcongr

/-- The Euclidean distance of the images is `√n` times the empirical `L2` distance, for
every sample size including zero. -/
theorem sqrt_mul_empiricalL2Dist (a b : Fin n → ℝ) :
    √n * empiricalL2Dist a b = dist (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  := by
  rw [empiricalL2Dist, EuclideanSpace.dist_eq, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [mul_inv_cancel_left₀ (by positivity)]
    simp only [Real.dist_eq, sq_abs]

/-- **Single-scale bound, general covering-number form**: for a set of empirical `L2` norm
at most `B`, with `B` nonnegative, the complexity is at most `α + B * √(2 * log N / n)`,
where `N` is any natural upper bound on the empirical covering number of the vector set
at scale `α`. Scale zero is allowed; at sample size zero the complexity is zero and the
root-log term vanishes by the division-by-zero convention, but the scale term remains, so
the bound reads zero at most the scale. -/
theorem rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le
    {A : Set (Fin n → ℝ)} {α : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hnorm : ∀ a ∈ A, (n : ℝ)⁻¹ * ∑ i, a i ^ 2 ≤ B ^ 2) {N : ℕ}
    (hN : empiricalCoveringNumber α A ≤ N) :
    rademacherComplexity A ≤ α + B * √(2 * log N / n)
  := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [rademacherComplexity]
    obtain ⟨C, hCsub, hCfin, hCcov, hCenc⟩ := Metric.exists_set_encard_eq_coveringNumber
      (ne_top_of_le_ne_top (ENat.natCast_ne_top N) hN)
    have hcard : (WithLp.ofLp '' C).ncard ≤ N := by
      refine (Set.ncard_image_le hCfin).trans ?_
      rw [Set.ncard_def, hCenc]
      exact ENat.toNat_le_toNat hN (ENat.natCast_ne_top N)
    have hlog : log (WithLp.ofLp '' C).ncard ≤ log N := by
      rcases (WithLp.ofLp '' C).ncard.eq_zero_or_pos with h0 | h0
      · simpa [h0] using Real.log_natCast_nonneg N
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hcard)
    refine (rademacherComplexity_le_of_finiteCover (r := α * √n) (B := B * √n)
      (hCfin.image WithLp.ofLp) ?_ (by positivity) (fun a ha => ?_) (by positivity)
      fun a ha => ?_).trans (add_le_add (mul_div_cancel_right₀ _ (by positivity)).le ?_)
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hCsub hc
      exact ha
    · obtain ⟨c, hcC, hc⟩ := Set.mem_iUnion₂.1
        (Metric.isCover_iff_subset_iUnion_closedBall.1 hCcov ⟨a, ha, rfl⟩)
      exact ⟨_, ⟨c, hcC, rfl⟩, by simpa [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs] using hc⟩
    · rw [mul_pow, Real.sq_sqrt n.cast_nonneg, mul_comm]
      exact (inv_mul_le_iff₀ (by positivity)).1 (hnorm a ha)
    · calc
        _ ≤ B * √n * √(2 * log N) / n := by gcongr
        _ = _ := by
          rw [Real.sqrt_div' _ n.cast_nonneg, mul_right_comm, mul_div_assoc, Real.sqrt_div_self',
            mul_one_div, mul_div_assoc]

/-- **Single-scale bound, covering-number form**: for a set of empirical `L2` norm at most
one, the complexity is at most `α` plus the root of twice the log covering number over `n`.
The covering number must not be infinite, since the extended-natural `toNat` function sends
infinity to zero and the claim would otherwise be false. Scale zero is allowed and reduces
to Massart's lemma; at sample size zero the complexity is zero and the root-log term
vanishes by the division-by-zero convention, but the scale term remains, so the bound reads
zero at most the scale. -/
theorem rademacherComplexity_le_add_sqrt_log_coveringNumber {A : Set (Fin n → ℝ)} {α : ℝ≥0}
    (hnorm : ∀ a ∈ A, (n : ℝ)⁻¹ * ∑ i, a i ^ 2 ≤ 1)
    (hN : empiricalCoveringNumber α A ≠ ⊤) :
    rademacherComplexity A ≤ α + √(2 * log (empiricalCoveringNumber α A).toNat / n)
  := by
    have h := rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le (B := 1)
      (N := (empiricalCoveringNumber α A).toNat) (by norm_num)
      (fun a ha => by simpa using hnorm a ha) (by rw [ENat.natCast_toNat hN])
    simpa using h

/-- **Single-scale bound for function classes, general form**: the general covering-number
form applied to the value vectors of a class of functions bounded by `B` in absolute value
on the sample, with `B` nonnegative. The complexity is at most `α + B * √(2 * log N / n)`,
where `N` is any natural upper bound on the empirical covering number of the sample-value
set at scale `α`. -/
theorem rademacherComplexity_sampleValues_le_of_le {Z : Type*} {F : Set (Z → ℝ)}
    {S : Fin n → Z} {α : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ f ∈ F, ∀ i, |f (S i)| ≤ B) {N : ℕ}
    (hN : empiricalCoveringNumber α (sampleValues F S) ≤ N) :
    rademacherComplexity (sampleValues F S) ≤ α + B * √(2 * log N / n)
  := by
    refine rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le hB ?_ hN
    rintro _ ⟨f, hf, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sq_nonneg]
    rw [inv_mul_le_iff₀ (by positivity)]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => f (S i) ^ 2) (B ^ 2)
      fun i _ => sq_le_sq.2 ((hF f hf i).trans (le_abs_self B))

/-- **Single-scale bound for function classes**: the covering-number form applied to the
value vectors of a class of functions bounded by one in absolute value on the sample. As
above, the covering number must be finite, scale zero reduces to Massart's lemma, and at
the empty sample the complexity is zero and the root-log term is zero, so the bound reads
zero at most the scale. -/
theorem rademacherComplexity_sampleValues_le {Z : Type*} {F : Set (Z → ℝ)} {S : Fin n → Z}
    {α : ℝ≥0} (hF : ∀ f ∈ F, ∀ i, |f (S i)| ≤ 1)
    (hN : empiricalCoveringNumber α (sampleValues F S) ≠ ⊤) :
    rademacherComplexity (sampleValues F S) ≤
      α + √(2 * log (empiricalCoveringNumber α (sampleValues F S)).toNat / n)
  := by
    have h := rademacherComplexity_sampleValues_le_of_le (B := 1)
      (N := (empiricalCoveringNumber α (sampleValues F S)).toNat) (by norm_num)
      (fun f hf i => hF f hf i) (by rw [ENat.natCast_toNat hN])
    simpa using h

end Cslib.MachineLearning.Rademacher
