/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.Banding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Banded LSH parameters and Charikar's triangle inequality

For a locality-sensitive family with probabilities `0 ≤ p₂ < p₁ ≤ 1`, banding with `L` bands of
`k` rows makes a pair candidate with probability `s(p) = 1 - (1 - p ^ k) ^ L` (`bandingProb`).
For `δ > 0` this probability is at least `1 - δ` when `log (1 / δ) ≤ L p ^ k`, and it is at most
`L p ^ k`, so for all `δ, δ' > 0`, with `L = ⌈log (1 / δ) / p₁ ^ k⌉` and `k` large enough, near
pairs become candidates with probability at least `1 - δ` and far pairs with probability at most
`δ'`. Charikar's observation that `1 - Pr[h(x) = h(y)]` satisfies the triangle inequality for
every family of hashes indexed by seeds drawn from a probability measure, with measurable
collision events, gives, for MinHash, the triangle inequality for the Jaccard distance.

## Main results

* `banded_lsh_parameters_and_triangle_inequality`: the theorem.

## Implementation notes

The near bound uses `1 - t ≤ exp (-t)`, so that `(1 - p ^ k) ^ L ≤ exp (-(L p ^ k)) ≤ δ`, and
the far bound Bernoulli's inequality `1 - L p ^ k ≤ (1 - p ^ k) ^ L`. With `q = p₂ / p₁ < 1`,
`L p₂ ^ k ≤ max (log (1 / δ)) 0 · q ^ k + p₂ ^ k`, which tends to `0` as `k` grows. The
triangle inequality is the union bound for `{h x ≠ h z} ⊆ {h x ≠ h y} ∪ {h y ≠ h z}`, and the
Jaccard case is that bound for MinHash, through
`Cslib.Bioinformatics.Sketching.MinHash.uniformOn_minHash_collision`.

## References

* [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing the
  curse of dimensionality* (Section 3.2, p. 337, and the proof of Theorem 3.4,
  p. 338)][harpeled2012approximate]
* [M. S. Charikar, *Similarity estimation techniques from rounding algorithms*
  (not read)][charikar2002similarity]
* [J. Leskovec, A. Rajaraman and J. D. Ullman, *Mining of Massive Datasets*
  (not read)][leskovec2020mining]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open Filter MeasureTheory ProbabilityTheory Topology
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)

-- The near bound: `1 - δ ≤ 1 - (1 - p ^ k) ^ L` when `log (1 / δ) ≤ L p ^ k`.
private theorem one_sub_le_bandingProb {L k : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 < δ) (hL : Real.log (1 / δ) ≤ L * p ^ k) : 1 - δ ≤ bandingProb L k p := by
  have hpk1 : p ^ k ≤ 1 := pow_le_one₀ hp0 hp1
  have h1 : 0 ≤ 1 - p ^ k := by linarith
  have h2 : 1 - p ^ k ≤ Real.exp (-p ^ k) := by linarith [Real.add_one_le_exp (-p ^ k)]
  have h3 : (1 - p ^ k) ^ L ≤ Real.exp (-(L * p ^ k)) := by
    calc (1 - p ^ k) ^ L ≤ Real.exp (-p ^ k) ^ L := pow_le_pow_left₀ h1 h2 L
      _ = Real.exp (-(L * p ^ k)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have h4 : Real.exp (-(L * p ^ k)) ≤ δ := by
    calc Real.exp (-(L * p ^ k)) ≤ Real.exp (-Real.log (1 / δ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  unfold bandingProb
  linarith

-- The union bound over the bands: `1 - (1 - p ^ k) ^ L ≤ L p ^ k`, by Bernoulli's inequality.
private theorem bandingProb_le_mul {L k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bandingProb L k p ≤ L * p ^ k := by
  have hpk1 : p ^ k ≤ 1 := pow_le_one₀ hp0 hp1
  have h := one_add_mul_le_pow (a := -p ^ k) (by linarith) L
  unfold bandingProb
  have he : (1 + -p ^ k) = 1 - p ^ k := by ring
  rw [he] at h
  linarith

-- Charikar's triangle inequality for `1 - Pr[h(x) = h(y)]`, by the union bound.
private theorem one_sub_collision_triangle {Ω X Y : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : Ω → X → Y)
    (hmeas : ∀ x y, MeasurableSet {ω | h ω x = h ω y}) (x y z : X) :
    1 - (μ {ω | h ω x = h ω z}).toReal ≤
      (1 - (μ {ω | h ω x = h ω y}).toReal) + (1 - (μ {ω | h ω y = h ω z}).toReal) := by
  have hsub : {ω | h ω x = h ω z}ᶜ ⊆ {ω | h ω x = h ω y}ᶜ ∪ {ω | h ω y = h ω z}ᶜ := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hω (hc.1.trans hc.2)
  have hle : μ.real {ω | h ω x = h ω z}ᶜ ≤
      μ.real {ω | h ω x = h ω y}ᶜ + μ.real {ω | h ω y = h ω z}ᶜ :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (hmeas x z), probReal_compl_eq_one_sub (hmeas x y),
    probReal_compl_eq_one_sub (hmeas y z)] at hle
  simpa only [measureReal_def] using hle

/-- **Banded LSH parameters and Charikar's triangle inequality.** Let $\mu$ be a probability
measure on seeds and $h$ a family of hashes indexed by the seeds that is locality-sensitive
(`IsLocalitySensitive`) for a distance $d$ with thresholds $d_1 < d_2$ and probabilities
$0 \le p_2 < p_1 \le 1$: every collision event is measurable, a pair at distance at most $d_1$
collides with probability at least $p_1$, and a pair at distance at least $d_2$ with probability
at most $p_2$. For $L$ bands of $k$ rows of hashes drawn independently, a pair that one hash
makes collide with probability $p$ becomes a candidate (`bandCandidate`) with probability
$s(p) = 1 - (1 - p^k)^L$ (`bandingProb`).

1. For $p \in [0, 1]$ and $\delta > 0$, if $\log(1/\delta) \le L p^k$, then $1 - \delta \le s(p)$.
2. For $p \in [0, 1]$, $s(p) \le L p^k$.
3. For all $\delta, \delta' > 0$ there are $k$ and $L = \lceil \log(1/\delta) / p_1^k \rceil$ such
   that every pair at distance at most $d_1$ becomes a candidate with probability at least
   $1 - \delta$, and every pair at distance at least $d_2$ with probability at most $\delta'$.
4. (Charikar) For every family of hashes indexed by seeds drawn from a probability measure, with
   measurable collision events, $D(x, y) = 1 - \Pr[h(x) = h(y)]$ satisfies
   $D(x, z) \le D(x, y) + D(y, z)$.
5. For MinHash, this is the triangle inequality for the Jaccard distance
   $1 - |A \cap B| / |A \cup B|$ of finite subsets $A$, $B$, $C$ of a finite linearly ordered
   universe whose pairwise unions are nonempty.

Here the ceiling of a negative number is $0$, as for `Nat.ceil`.

Source's version: Har-Peled, Indyk and Motwani amplify a locality-sensitive family with $L$
independent concatenations of $k$ hashes, with $k = \lceil \log_{1/p_2} n \rceil$ and
$L = n^\rho / p_1$, and bound the probability that a near pair collides under one of them below
by $1 - (1 - p_1 n^{-\rho})^L$; the bounds of clauses 1–3 for general $k$, $L$ and $\delta$, and
the proofs of clauses 4 and 5, are derived here. The triangle inequality of clause 4 is credited
to Charikar.

Source: [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing
the curse of dimensionality* (Section 3.2, p. 337, and the proof of Theorem 3.4,
p. 338)][harpeled2012approximate]; [M. S. Charikar, *Similarity estimation techniques from
rounding algorithms* (not read)][charikar2002similarity]; [J. Leskovec, A. Rajaraman and
J. D. Ullman, *Mining of Massive Datasets* (not read)][leskovec2020mining]. -/
theorem banded_lsh_parameters_and_triangle_inequality {Ω X Y U : Type*} [MeasurableSpace Ω]
    [Finite U] [LinearOrder U] :
    (∀ (L k : ℕ) (p δ : ℝ), 0 ≤ p → p ≤ 1 → 0 < δ → Real.log (1 / δ) ≤ L * p ^ k →
      1 - δ ≤ bandingProb L k p) ∧
    (∀ (L k : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → bandingProb L k p ≤ L * p ^ k) ∧
    (∀ [Finite Y] (d : X → X → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → X → Y)
      (d₁ d₂ p₁ p₂ : ℝ), IsLocalitySensitive d μ h d₁ d₂ p₁ p₂ → 0 ≤ p₂ → p₂ < p₁ → p₁ ≤ 1 →
      ∀ δ δ' : ℝ, 0 < δ → 0 < δ' → ∃ k L : ℕ, L = ⌈Real.log (1 / δ) / p₁ ^ k⌉₊ ∧
        (∀ x y, d x y ≤ d₁ →
          1 - δ ≤ (Measure.pi (fun _ : Fin L × Fin k => μ) (bandCandidate h L k x y)).toReal) ∧
        (∀ x y, d₂ ≤ d x y →
          (Measure.pi (fun _ : Fin L × Fin k => μ) (bandCandidate h L k x y)).toReal ≤ δ')) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → X → Y),
      (∀ x y, MeasurableSet {ω | h ω x = h ω y}) → ∀ x y z,
        1 - (μ {ω | h ω x = h ω z}).toReal ≤
          (1 - (μ {ω | h ω x = h ω y}).toReal) + (1 - (μ {ω | h ω y = h ω z}).toReal)) ∧
    ∀ A B C : Finset U, (A ∪ B).Nonempty → (B ∪ C).Nonempty → (A ∪ C).Nonempty →
      1 - ((A ∩ C).card : ℝ) / (A ∪ C).card ≤
        (1 - ((A ∩ B).card : ℝ) / (A ∪ B).card) + (1 - ((B ∩ C).card : ℝ) / (B ∪ C).card) := by
  refine ⟨fun L k p δ hp0 hp1 hδ hL => one_sub_le_bandingProb hp0 hp1 hδ hL,
    fun L k p hp0 hp1 => bandingProb_le_mul hp0 hp1, ?_,
    fun μ _ h hmeas x y z => one_sub_collision_triangle μ h hmeas x y z, ?_⟩
  · intro _ d μ _ h d₁ d₂ p₁ p₂ hs hp₂ hlt hp₁ δ δ' hδ hδ'
    have hp₁0 : 0 < p₁ := lt_of_le_of_lt hp₂ hlt
    have hp₂1 : p₂ < 1 := lt_of_lt_of_le hlt hp₁
    set c := max (Real.log (1 / δ)) 0 with hc
    have hc0 : 0 ≤ c := le_max_right _ _
    have hq0 : 0 ≤ p₂ / p₁ := div_nonneg hp₂ hp₁0.le
    have hq1 : p₂ / p₁ < 1 := (div_lt_one hp₁0).2 hlt
    -- Choose `k` with `c (p₂ / p₁) ^ k + p₂ ^ k < δ'`.
    have hlim : Tendsto (fun k : ℕ => c * (p₂ / p₁) ^ k + p₂ ^ k) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul c
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hp₂ hp₂1
      simpa using h1.add h2
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ')).exists
    have hpk : 0 < p₁ ^ k := pow_pos hp₁0 k
    refine ⟨k, ⌈Real.log (1 / δ) / p₁ ^ k⌉₊, rfl, fun x y hxy => ?_, fun x y hxy => ?_⟩
    · have hL : Real.log (1 / δ) ≤ (⌈Real.log (1 / δ) / p₁ ^ k⌉₊ : ℝ) * p₁ ^ k := by
        have := Nat.le_ceil (Real.log (1 / δ) / p₁ ^ k)
        rwa [div_le_iff₀ hpk] at this
      exact (one_sub_le_bandingProb hp₁0.le hp₁ hδ hL).trans
        (bandCandidate_near hs hp₁0.le _ _ hxy)
    · set L := ⌈Real.log (1 / δ) / p₁ ^ k⌉₊ with hLdef
      have hLle : (L : ℝ) ≤ c / p₁ ^ k + 1 := by
        rcases le_or_gt 0 (Real.log (1 / δ) / p₁ ^ k) with h0 | h0
        · have h1 := Nat.ceil_lt_add_one h0
          have h2 : Real.log (1 / δ) / p₁ ^ k ≤ c / p₁ ^ k :=
            div_le_div_of_nonneg_right (le_max_left _ _) hpk.le
          linarith
        · have h1 : L = 0 := Nat.ceil_eq_zero.2 h0.le
          have h2 : 0 ≤ c / p₁ ^ k := div_nonneg hc0 hpk.le
          rw [h1, Nat.cast_zero]
          linarith
      have hfar := bandCandidate_far hs hp₂1.le L k hxy
      have hunion := bandingProb_le_mul (L := L) (k := k) hp₂ hp₂1.le
      have hmul : (L : ℝ) * p₂ ^ k ≤ c * (p₂ / p₁) ^ k + p₂ ^ k := by
        calc (L : ℝ) * p₂ ^ k ≤ (c / p₁ ^ k + 1) * p₂ ^ k :=
              mul_le_mul_of_nonneg_right hLle (pow_nonneg hp₂ k)
          _ = c * (p₂ / p₁) ^ k + p₂ ^ k := by
            rw [div_pow]
            field_simp
      linarith
  · intro A B C hAB hBC hAC
    let _ : MeasurableSpace (Equiv.Perm U) := ⊤
    have : MeasurableSingletonClass (Equiv.Perm U) :=
      ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    have key := one_sub_collision_triangle (uniformOn (Set.univ : Set (Equiv.Perm U)))
      (fun π (S : Finset U) => minHash π S) (fun _ _ => MeasurableSpace.measurableSet_top) A B C
    rw [uniformOn_minHash_collision A C hAC, uniformOn_minHash_collision A B hAB,
      uniformOn_minHash_collision B C hBC] at key
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using key

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
