/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.AMSSketch
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Feature hashing keeps inner products unbiased, with an exact variance

A vector $x \in \mathbb{R}^d$ with many coordinates is compressed to $m$ coordinates by hashing:
coordinate $j$ goes to a random bucket $h(j) \in \{0, \dots, m - 1\}$ with a random sign
$\varepsilon_j \in \{-1, 1\}$, and the hashed vector is
$\varphi(x)_b = \sum_{j : h(j) = b} \varepsilon_j x_j$. How well does
$\langle \varphi(x), \varphi(y) \rangle = \sum_b \varphi(x)_b \varphi(y)_b$ approximate
$\langle x, y \rangle = \sum_j x_j y_j$?

* `hashed`: the hashed vector $\varphi(x)$ for given signs and buckets.
* `measureReal_eq_of_uniform`: two independent buckets, one of them uniform on the $m$ buckets,
  agree with probability $1/m$, with $x/0 = 0$.
* `integral_inner_hashed`: for measurable signs $\pm 1$ of mean $0$ that are pairwise independent,
  measurable buckets and signs independent of the buckets, the mean of
  $\langle \varphi(x), \varphi(y) \rangle$ is $\langle x, y \rangle$.
* `variance_inner_hashed`: for measurable signs $\pm 1$ of mean $0$ that are 4-wise independent,
  measurable buckets of which any two distinct coordinates share one with probability $1/m$, and
  signs independent of the buckets, the variance of $\langle \varphi(x), \varphi(y) \rangle$ is
  $\frac{1}{m} \sum_{j \ne k} (x_j^2 y_k^2 + x_j y_j x_k y_k)$, with $x/0 = 0$.

**Reading.** Hashing keeps every inner product on average, and its variance falls like $1/m$: for
$x = y = (1, 1)$ the mean is $2$ and the variance $4/m$, for $x = (1, 0)$ and $y = (0, 1)$ the mean
is $0$ and the variance $1/m$, and with one bucket and $x = y$ the variance is that of the squared
sketch of Alon, Matias and Szegedy (tests).

## References

* K. Weinberger, A. Dasgupta, J. Langford, A. Smola and J. Attenberg, *Feature Hashing for Large
  Scale Multitask Learning*, International Conference on Machine Learning (ICML), 2009.
* N. Alon, Y. Matias and M. Szegedy, *The space complexity of approximating the frequency moments*,
  J. Comput. System Sci. 58 (1999).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Probability.Streaming.FeatureHashing

open MathlibExt.Probability.Streaming.AMS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d m : ℕ}

/-- **The hashed vector.** For signs $\varepsilon_j(\omega)$ and buckets
$h(j)(\omega) \in \{0, \dots, m - 1\}$ of the coordinates $j < d$, and a vector
$x \in \mathbb{R}^d$, the hashed vector has the coordinates
$\varphi(x)_b = \sum_{j : h(j) = b} \varepsilon_j x_j$ for $b < m$: the signed sum of the
coordinates of $x$ sent to the bucket $b$.

Source: introduced here, as notation, for the hashed features of K. Weinberger, A. Dasgupta, J.
Langford, A. Smola and J. Attenberg, *Feature Hashing for Large Scale Multitask Learning*,
International Conference on Machine Learning (ICML), 2009. -/
noncomputable def hashed (ε : Fin d → Ω → ℝ) (h : Fin d → Ω → Fin m) (x : Fin d → ℝ) (ω : Ω) :
    Fin m → ℝ :=
  fun b => ∑ j with h j ω = b, ε j ω * x j

/-! ### The inner product as a quadratic form in the signs -/

-- The indicator that two coordinates share a bucket.
private noncomputable def same (h : Fin d → Ω → Fin m) (j k : Fin d) (ω : Ω) : ℝ :=
  if h j ω = h k ω then 1 else 0

-- The inner product of two hashed vectors, written over pairs of coordinates.
omit [MeasurableSpace Ω] in
private theorem inner_hashed_eq (ε : Fin d → Ω → ℝ) (h : Fin d → Ω → Fin m) (x y : Fin d → ℝ)
    (ω : Ω) :
    ∑ b, hashed ε h x ω b * hashed ε h y ω b =
      ∑ j, ∑ k, (x j * y k) * (ε j ω * ε k ω) * same h j k ω := by
  simp only [hashed, same, Finset.sum_filter, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hjk : h j ω = h k ω
  · rw [Finset.sum_eq_single (h j ω)]
    · simp [hjk]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hjk]
    · intro b _
      by_cases hb : h j ω = b
      · subst hb; simp only [ite_true]; rw [ite_eq_right_iff.2 (fun e => absurd e.symm hjk)]; ring
      · simp [hb]

/-! ### Moments of the signs -/

section Signs

variable {ε : Fin d → Ω → ℝ}

-- The square of a sign is `1`.
omit [MeasurableSpace Ω] in
private theorem sign_sq (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (j : Fin d) (ω : Ω) :
    ε j ω * ε j ω = 1 := by
  rcases hsign j ω with h | h <;> rw [h] <;> norm_num

-- Two distinct pairwise independent signs of mean `0` have a product of mean `0`.
private theorem integral_two (hε : ∀ j, Measurable (ε j)) (hmean : ∀ j, μ[ε j] = 0)
    (hpair : Pairwise fun j k => IndepFun (ε j) (ε k) μ) {a b : Fin d} (hab : a ≠ b) :
    ∫ ω, ε a ω * ε b ω ∂μ = 0 := by
  rw [(hpair hab).integral_fun_mul_eq_mul_integral (hε a).aestronglyMeasurable
    (hε b).aestronglyMeasurable, hmean a, zero_mul]

-- Independence of every subfamily of at most 4 signs gives pairwise independence.
private theorem pairwise_of_four (hfour : FourWiseIndependent ε μ) :
    Pairwise fun j k => IndepFun (ε j) (ε k) μ := by
  intro j k hjk
  have h := hfour {j, k} (Finset.card_le_two.trans (by decide : 2 ≤ 4))
  exact h.indepFun (i := ⟨j, by simp⟩) (j := ⟨k, by simp⟩)
    (fun hh => hjk (congrArg Subtype.val hh))

-- 4 distinct signs have a product of mean `0`: polarization of the moment of order 4 of
-- `ε a + ε b + ε c + ε e`, which the variance of the AMS estimator gives.
private theorem integral_four_distinct [IsProbabilityMeasure μ] (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hmean : ∀ j, μ[ε j] = 0)
    (hfour : FourWiseIndependent ε μ) {a b c e : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ∫ ω, ε a ω * ε b ω * ε c ω * ε e ω ∂μ = 0 := by
  classical
  set T : Finset (Fin d) := {a, b, c, e} with hT
  have hTcard : T.card = 4 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [hab, hac, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbe]), Finset.card_pair hce]
  set w : Fin d → ℝ := fun t => if t ∈ T then 1 else 0 with hw
  have hsumw : ∀ ω, ∑ t, w t * ε t ω = ε a ω + ε b ω + ε c ω + ε e ω := by
    intro ω
    simp only [hw, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, hT]
    rw [Finset.sum_insert (by simp [hab, hac, hae]), Finset.sum_insert (by simp [hbc, hbe]),
      Finset.sum_pair hce]
    ring
  have hw01 : ∀ t, w t * w t = w t := fun t => by simp only [hw]; split_ifs <;> norm_num
  have h4 : ∑ t, w t = 4 := by
    simp only [hw]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hTcard]
    norm_num
  have hsq : ∑ t, w t ^ 2 = 4 := by simp_rw [sq, hw01]; exact h4
  have hoff : ∑ t, ∑ u ∈ Finset.univ.erase t, w t ^ 2 * w u ^ 2 = 12 := by
    have : ∀ t, ∑ u ∈ Finset.univ.erase t, w t ^ 2 * w u ^ 2 = w t * 4 - w t := fun t => by
      simp_rw [sq, hw01]
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ t), h4, mul_sub, hw01]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h4]
    norm_num
  -- the moment of order 4 of the sum
  have hX : Measurable fun ω => (∑ t, w t * ε t ω) ^ 2 :=
    (Finset.measurable_fun_sum _ fun t _ => measurable_const.mul (hε t)).pow_const 2
  have hbound : ∀ ω, |(∑ t, w t * ε t ω) ^ 2| ≤ 16 := by
    intro ω
    rw [hsumw]
    rcases hsign a ω with h1 | h1 <;> rcases hsign b ω with h2 | h2 <;>
      rcases hsign c ω with h3 | h3 <;> rcases hsign e ω with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> norm_num
  have hL2 : MemLp (fun ω => (∑ t, w t * ε t ω) ^ 2) 2 μ :=
    MemLp.of_bound hX.aestronglyMeasurable 16 (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hbound ω)
  have hvar := variance_sq_weightedSum hε hsign hmean hfour w
  rw [variance_eq_sub hL2, integral_sq_weightedSum hε hsign hmean hfour w, hsq, hoff] at hvar
  have h40 : ∫ ω, (ε a ω + ε b ω + ε c ω + ε e ω) ^ 4 ∂μ = 40 := by
    have : ∀ ω, ((fun ω => (∑ t, w t * ε t ω) ^ 2) ^ 2) ω =
        (ε a ω + ε b ω + ε c ω + ε e ω) ^ 4 := fun ω => by
      simp only [Pi.pow_apply, hsumw]; ring
    simp only [Pi.pow_apply] at this
    rw [← integral_congr_ae (Filter.Eventually.of_forall this)]
    simp only [Pi.pow_apply] at hvar
    linarith
  -- the power 4 of a sum of 4 signs
  have hpoly : ∀ ω, (ε a ω + ε b ω + ε c ω + ε e ω) ^ 4 =
      40 + 32 * (ε a ω * ε b ω + ε a ω * ε c ω + ε a ω * ε e ω + ε b ω * ε c ω +
        ε b ω * ε e ω + ε c ω * ε e ω) + 24 * (ε a ω * ε b ω * ε c ω * ε e ω) := by
    intro ω
    rcases hsign a ω with h1 | h1 <;> rcases hsign b ω with h2 | h2 <;>
      rcases hsign c ω with h3 | h3 <;> rcases hsign e ω with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> norm_num
  have hpair := pairwise_of_four hfour
  have two := fun {u v : Fin d} (huv : u ≠ v) => integral_two (μ := μ) hε hmean hpair huv
  have hint2 : ∀ u v : Fin d, Integrable (fun ω => ε u ω * ε v ω) μ := fun u v =>
    Integrable.of_bound ((hε u).mul (hε v)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        rcases hsign u ω with h1 | h1 <;> rcases hsign v ω with h2 | h2 <;> rw [h1, h2] <;>
          norm_num)
  have hint4 : Integrable (fun ω => ε a ω * ε b ω * ε c ω * ε e ω) μ :=
    Integrable.of_bound ((((hε a).mul (hε b)).mul (hε c)).mul (hε e)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        rcases hsign a ω with h1 | h1 <;> rcases hsign b ω with h2 | h2 <;>
          rcases hsign c ω with h3 | h3 <;> rcases hsign e ω with h4 | h4 <;>
          rw [h1, h2, h3, h4] <;> norm_num)
  have i2 : Integrable (fun ω => ε a ω * ε b ω + ε a ω * ε c ω) μ :=
    (hint2 a b).add (hint2 a c)
  have i3 : Integrable (fun ω => ε a ω * ε b ω + ε a ω * ε c ω + ε a ω * ε e ω) μ :=
    i2.add (hint2 a e)
  have i4 : Integrable (fun ω => ε a ω * ε b ω + ε a ω * ε c ω + ε a ω * ε e ω +
      ε b ω * ε c ω) μ := i3.add (hint2 b c)
  have i5 : Integrable (fun ω => ε a ω * ε b ω + ε a ω * ε c ω + ε a ω * ε e ω +
      ε b ω * ε c ω + ε b ω * ε e ω) μ := i4.add (hint2 b e)
  have i6 : Integrable (fun ω => ε a ω * ε b ω + ε a ω * ε c ω + ε a ω * ε e ω +
      ε b ω * ε c ω + ε b ω * ε e ω + ε c ω * ε e ω) μ := i5.add (hint2 c e)
  have hP : ∫ ω, (ε a ω * ε b ω + ε a ω * ε c ω + ε a ω * ε e ω + ε b ω * ε c ω +
      ε b ω * ε e ω + ε c ω * ε e ω) ∂μ = 0 := by
    rw [integral_add i5 (hint2 c e), integral_add i4 (hint2 b e), integral_add i3 (hint2 b c),
      integral_add i2 (hint2 a e), integral_add (hint2 a b) (hint2 a c), two hab, two hac,
      two hae, two hbc, two hbe, two hce]
    norm_num
  have j1 : Integrable (fun ω => 40 + 32 * (ε a ω * ε b ω + ε a ω * ε c ω + ε a ω * ε e ω +
      ε b ω * ε c ω + ε b ω * ε e ω + ε c ω * ε e ω)) μ :=
    (integrable_const _).add (i6.const_mul 32)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoly), integral_add j1 (hint4.const_mul 24),
    integral_add (integrable_const _) (i6.const_mul 32), integral_const_mul, integral_const_mul,
    hP, integral_const] at h40
  simp at h40
  exact h40


-- The correlations of order 4 of the signs: for `i ≠ j` and `k ≠ l`, `E[εᵢ εⱼ ε_k ε_l]` is `1`
-- when `{k, l} = {i, j}` and `0` otherwise.
private theorem integral_corr [IsProbabilityMeasure μ] (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hmean : ∀ j, μ[ε j] = 0)
    (hfour : FourWiseIndependent ε μ) {i j k l : Fin d} (hij : i ≠ j) (hkl : k ≠ l) :
    ∫ ω, ε i ω * ε j ω * (ε k ω * ε l ω) ∂μ =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0 := by
  have hsq := sign_sq hsign
  have two := fun {a b : Fin d} (h : a ≠ b) =>
    integral_two (μ := μ) hε hmean (pairwise_of_four hfour) h
  by_cases h1 : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [and_self, true_or, ite_true]
    have : ∀ ω, ε k ω * ε l ω * (ε k ω * ε l ω) = 1 := fun ω => by
      linear_combination (ε l ω * ε l ω) * hsq k ω + hsq l ω
    simp [this]
  by_cases h2 : k = j ∧ l = i
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [and_self, or_true, ite_true]
    have : ∀ ω, ε l ω * ε k ω * (ε k ω * ε l ω) = 1 := fun ω => by
      linear_combination (ε l ω * ε l ω) * hsq k ω + hsq l ω
    simp [this]
  have hc : ¬((k = i ∧ l = j) ∨ (k = j ∧ l = i)) := by tauto
  simp only [hc, ite_false]
  by_cases hki : k = i
  · subst hki
    have hlj : l ≠ j := fun h => h1 ⟨rfl, h⟩
    have : ∀ ω, ε k ω * ε j ω * (ε k ω * ε l ω) = ε j ω * ε l ω := fun ω => by
      linear_combination (ε j ω * ε l ω) * hsq k ω
    simp only [this]; exact two (Ne.symm hlj)
  by_cases hkj : k = j
  · subst hkj
    have hli : l ≠ i := fun h => h2 ⟨rfl, h⟩
    have : ∀ ω, ε i ω * ε k ω * (ε k ω * ε l ω) = ε i ω * ε l ω := fun ω => by
      linear_combination (ε i ω * ε l ω) * hsq k ω
    simp only [this]; exact two (Ne.symm hli)
  by_cases hli : l = i
  · subst hli
    have : ∀ ω, ε l ω * ε j ω * (ε k ω * ε l ω) = ε j ω * ε k ω := fun ω => by
      linear_combination (ε j ω * ε k ω) * hsq l ω
    simp only [this]; exact two (Ne.symm hkj)
  by_cases hlj : l = j
  · subst hlj
    have : ∀ ω, ε i ω * ε l ω * (ε k ω * ε l ω) = ε i ω * ε k ω := fun ω => by
      linear_combination (ε i ω * ε k ω) * hsq l ω
    simp only [this]; exact two (Ne.symm hki)
  have : ∀ ω, ε i ω * ε j ω * (ε k ω * ε l ω) = ε i ω * ε j ω * ε k ω * ε l ω := fun ω => by
    ring
  simp only [this]
  exact integral_four_distinct hε hsign hmean hfour hij (Ne.symm hki) (Ne.symm hli)
    (Ne.symm hkj) (Ne.symm hlj) hkl

end Signs

/-! ### Signs against buckets -/

section Buckets

variable {ε : Fin d → Ω → ℝ} {h : Fin d → Ω → Fin m}

-- The indicator that two coordinates share a bucket is measurable, with values `0` and `1`.
private theorem measurable_same (hh : ∀ j, Measurable (h j)) (j k : Fin d) :
    Measurable (same h j k) :=
  Measurable.ite (measurableSet_eq_fun (hh j) (hh k)) measurable_const measurable_const

omit [MeasurableSpace Ω] in
private theorem same_mul_self (j k : Fin d) (ω : Ω) : same h j k ω * same h j k ω = same h j k ω :=
  by simp only [same]; split_ifs <;> norm_num

omit [MeasurableSpace Ω] in
private theorem same_comm (j k : Fin d) (ω : Ω) : same h k j ω = same h j k ω := by
  simp only [same, eq_comm]

omit [MeasurableSpace Ω] in
private theorem same_self (j : Fin d) (ω : Ω) : same h j j ω = 1 := by simp [same]

-- A function of the signs times a function of the buckets has the product of the means.
private theorem integral_signs_mul_buckets (hε : ∀ j, Measurable (ε j))
    (hh : ∀ j, Measurable (h j))
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ)
    {F : (Fin d → ℝ) → ℝ} (hF : Measurable F) {G : (Fin d → Fin m) → ℝ} (hG : Measurable G) :
    ∫ ω, F (fun j => ε j ω) * G (fun j => h j ω) ∂μ =
      (∫ ω, F (fun j => ε j ω) ∂μ) * ∫ ω, G (fun j => h j ω) ∂μ := by
  have hE : Measurable fun ω j => ε j ω := measurable_pi_iff.2 hε
  have hH : Measurable fun ω j => h j ω := measurable_pi_iff.2 hh
  exact (hindep.comp hF hG).integral_fun_mul_eq_mul_integral (hF.comp hE).aestronglyMeasurable
    (hG.comp hH).aestronglyMeasurable

-- The absolute value of a sign is `1`.
omit [MeasurableSpace Ω] in
private theorem abs_sign (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (j : Fin d) (ω : Ω) :
    |ε j ω| = 1 := by
  rcases hsign j ω with h1 | h1 <;> rw [h1] <;> norm_num

omit [MeasurableSpace Ω] in
private theorem abs_same (j k : Fin d) (ω : Ω) : |same h j k ω| ≤ 1 := by
  simp only [same]; split_ifs <;> norm_num

-- A weighted pair of signs times a bucket indicator is integrable.
private theorem integrable_pair_same [IsProbabilityMeasure μ] (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hh : ∀ j, Measurable (h j)) (c : ℝ)
    (j k : Fin d) : Integrable (fun ω => c * (ε j ω * ε k ω) * same h j k ω) μ := by
  refine Integrable.of_bound
    ((measurable_const.mul ((hε j).mul (hε k))).mul (measurable_same hh j k)).aestronglyMeasurable
    |c| (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_sign hsign, abs_sign hsign, mul_one,
    mul_one]
  exact mul_le_of_le_one_right (abs_nonneg c) (abs_same j k ω)

-- The mean of a pair of signs times a bucket indicator.
private theorem integral_pair_same (hε : ∀ j, Measurable (ε j))
    (hh : ∀ j, Measurable (h j))
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ) (j k : Fin d) :
    ∫ ω, ε j ω * ε k ω * same h j k ω ∂μ =
      (∫ ω, ε j ω * ε k ω ∂μ) * ∫ ω, same h j k ω ∂μ :=
  integral_signs_mul_buckets (F := fun v => v j * v k)
    (G := fun H => if H j = H k then (1 : ℝ) else 0) hε hh hindep
    ((measurable_pi_apply j).mul (measurable_pi_apply k)) (measurable_of_countable _)


-- Two weighted pairs of signs times two bucket indicators are integrable.
private theorem integrable_quad_same [IsProbabilityMeasure μ] (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hh : ∀ j, Measurable (h j)) (c : ℝ)
    (j k l n : Fin d) :
    Integrable (fun ω => c * (ε j ω * ε k ω * (ε l ω * ε n ω)) *
      (same h j k ω * same h l n ω)) μ := by
  refine Integrable.of_bound
    ((measurable_const.mul (((hε j).mul (hε k)).mul ((hε l).mul (hε n)))).mul
      ((measurable_same hh j k).mul (measurable_same hh l n))).aestronglyMeasurable
    |c| (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  simp only [abs_mul, abs_sign hsign, mul_one]
  calc |c| * (|same h j k ω| * |same h l n ω|) ≤ |c| * (1 * 1) := by
        gcongr
        · exact abs_same j k ω
        · exact abs_same l n ω
    _ = |c| := by ring

-- The mean of two pairs of signs times two bucket indicators.
private theorem integral_quad_same (hε : ∀ j, Measurable (ε j))
    (hh : ∀ j, Measurable (h j))
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ) (j k l n : Fin d) :
    ∫ ω, ε j ω * ε k ω * (ε l ω * ε n ω) * (same h j k ω * same h l n ω) ∂μ =
      (∫ ω, ε j ω * ε k ω * (ε l ω * ε n ω) ∂μ) * ∫ ω, same h j k ω * same h l n ω ∂μ :=
  integral_signs_mul_buckets (F := fun v => v j * v k * (v l * v n))
    (G := fun H => (if H j = H k then (1 : ℝ) else 0) * if H l = H n then 1 else 0) hε hh hindep
    (((measurable_pi_apply j).mul (measurable_pi_apply k)).mul
      ((measurable_pi_apply l).mul (measurable_pi_apply n))) (measurable_of_countable _)

-- The mean of a bucket indicator is the probability that the two buckets agree.
private theorem integral_same (hh : ∀ j, Measurable (h j))
    (j k : Fin d) : ∫ ω, same h j k ω ∂μ = μ.real {ω | h j ω = h k ω} := by
  have : same h j k = Set.indicator {ω | h j ω = h k ω} 1 := by
    funext ω; simp [same, Set.indicator]
  rw [this, integral_indicator_one (measurableSet_eq_fun (hh j) (hh k))]


-- A weighted pair of signs times a bucket indicator is square-integrable.
private theorem memLp_pair_same [IsProbabilityMeasure μ] (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hh : ∀ j, Measurable (h j)) (c : ℝ)
    (j k : Fin d) : MemLp (fun ω => c * (ε j ω * ε k ω) * same h j k ω) 2 μ := by
  refine MemLp.of_bound
    ((measurable_const.mul ((hε j).mul (hε k))).mul (measurable_same hh j k)).aestronglyMeasurable
    |c| (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_sign hsign, abs_sign hsign, mul_one,
    mul_one]
  exact mul_le_of_le_one_right (abs_nonneg c) (abs_same j k ω)


end Buckets

-- Summing over ordered pairs of distinct coordinates picks the pairs `(j, k)` and `(k, j)`.
omit [MeasurableSpace Ω] in
private theorem sum_pick {j k : Fin d} (hjk : j ≠ k) (g : Fin d → Fin d → ℝ) :
    ∑ l, ∑ n ∈ Finset.univ.erase l,
      (if (l = j ∧ n = k) ∨ (l = k ∧ n = j) then g l n else 0) = g j k + g k j := by
  have hsplit : ∀ l n : Fin d, (if (l = j ∧ n = k) ∨ (l = k ∧ n = j) then g l n else 0) =
      (if l = j ∧ n = k then g l n else 0) + (if l = k ∧ n = j then g l n else 0) := by
    intro l n
    by_cases h1 : l = j ∧ n = k
    · have h2 : ¬(l = k ∧ n = j) := fun h2 => hjk (h1.1.symm.trans h2.1)
      rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : l = k ∧ n = j
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
    · simp
    · intro n _ hn; simp [hn]
    · intro hk; exact absurd (Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_univ k⟩) hk
    · intro l _ hl; exact Finset.sum_eq_zero fun n _ => by simp [hl]
    · simp
  · rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
    · simp
    · intro n _ hn; simp [hn]
    · intro hk; exact absurd (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩) hk
    · intro l _ hl; exact Finset.sum_eq_zero fun n _ => by simp [hl]
    · simp

/-- **Two independent buckets, one of them uniform on $m$ buckets, agree with probability $1/m$.**
Let $a$ and $b$ be independent measurable random buckets in $\{0, \dots, m - 1\}$ on a probability
space, and let $a$ take each value with probability $1/m$, with $x/0 = 0$. Then $P(a = b) = 1/m$.

Source: derived here. -/
theorem measureReal_eq_of_uniform [IsProbabilityMeasure μ] {a b : Ω → Fin m} (ha : Measurable a)
    (hb : Measurable b) (hind : IndepFun a b μ) (hunif : ∀ i, μ.real {ω | a ω = i} = 1 / m) :
    μ.real {ω | a ω = b ω} = 1 / m := by
  have hset : {ω | a ω = b ω} = ⋃ i ∈ (Finset.univ : Finset (Fin m)),
      (a ⁻¹' {i} ∩ b ⁻¹' {i}) := by
    ext ω; simp [eq_comm]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin m)), MeasurableSet (a ⁻¹' {i} ∩ b ⁻¹' {i}) :=
    fun i _ => (ha (measurableSet_singleton i)).inter (hb (measurableSet_singleton i))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      fun i => a ⁻¹' {i} ∩ b ⁻¹' {i} := by
    intro i _ i' _ hii'
    refine Set.disjoint_left.2 fun ω h1 h2 => hii' ?_
    have e1 : a ω = i := h1.1
    have e2 : a ω = i' := h2.1
    exact e1.symm.trans e2
  rw [hset, measureReal_biUnion_finset hdisj hmeas]
  have hprod : ∀ i, μ.real (a ⁻¹' {i} ∩ b ⁻¹' {i}) = 1 / m * μ.real (b ⁻¹' {i}) := by
    intro i
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton i)
      (measurableSet_singleton i), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    congr 1
    exact hunif i
  simp_rw [hprod]
  rw [← Finset.mul_sum]
  have htot : ∑ i, μ.real (b ⁻¹' {i}) = 1 := by
    have hdisjb : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
        fun i => b ⁻¹' {i} := by
      intro i _ i' _ hii'
      refine Set.disjoint_left.2 fun ω h1 h2 => hii' ?_
      have e1 : b ω = i := h1
      have e2 : b ω = i' := h2
      exact e1.symm.trans e2
    rw [← measureReal_biUnion_finset (μ := μ) hdisjb
      (fun i _ => hb (measurableSet_singleton i))]
    have : (⋃ i ∈ (Finset.univ : Finset (Fin m)), b ⁻¹' {i}) = Set.univ := by
      ext ω; simp
    rw [this, probReal_univ]
  rw [htot, mul_one]

/-- **For pairwise independent signs $\pm 1$ of mean $0$, independent of the buckets, the inner
product of two hashed vectors has the mean $\langle x, y \rangle$.** Let $\varepsilon_j$, $j < d$,
be measurable random signs with values $\pm 1$ and mean $0$ on a probability space, pairwise
independent, let $h(j)$ be measurable random buckets in $\{0, \dots, m - 1\}$, and let the vector of
signs be independent of the vector of buckets. Then, for all $x, y \in \mathbb{R}^d$,

$$E \sum_b \varphi(x)_b \varphi(y)_b = \sum_j x_j y_j.$$

No condition on the law of the buckets is needed.

Source: in substance, K. Weinberger, A. Dasgupta, J. Langford, A. Smola and J. Attenberg, *Feature
Hashing for Large Scale Multitask Learning*, International Conference on Machine Learning (ICML),
2009. -/
theorem integral_inner_hashed [IsProbabilityMeasure μ] {ε : Fin d → Ω → ℝ}
    {h : Fin d → Ω → Fin m} (hε : ∀ j, Measurable (ε j)) (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1)
    (hmean : ∀ j, μ[ε j] = 0) (hpair : Pairwise fun j k => IndepFun (ε j) (ε k) μ)
    (hh : ∀ j, Measurable (h j))
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ) (x y : Fin d → ℝ) :
    ∫ ω, ∑ b, hashed ε h x ω b * hashed ε h y ω b ∂μ = ∑ j, x j * y j := by
  have hsq := sign_sq hsign
  have hterm : ∀ j k, ∫ ω, x j * y k * (ε j ω * ε k ω) * same h j k ω ∂μ =
      x j * y k * ((∫ ω, ε j ω * ε k ω ∂μ) * ∫ ω, same h j k ω ∂μ) := fun j k => by
    simp_rw [mul_assoc (x j * y k)]
    rw [integral_const_mul, integral_pair_same hε hh hindep j k]
  simp_rw [inner_hashed_eq]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_pair_same hε hsign hh _ j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_pair_same hε hsign hh _ j k,
    Finset.sum_eq_single j]
  · rw [hterm]
    simp only [same_self, hsq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · intro k _ hkj
    rw [hterm, integral_two hε hmean hpair (Ne.symm hkj)]
    ring
  · simp

/-- **For 4-wise independent signs $\pm 1$ of mean $0$, independent of the buckets, and buckets that
two distinct coordinates share with probability $1/m$, the inner product of two hashed vectors has
the variance $\frac{1}{m} \sum_{j \ne k} (x_j^2 y_k^2 + x_j y_j x_k y_k)$.** Let $\varepsilon_j$,
$j < d$, be measurable random signs with values $\pm 1$ and mean $0$ on a probability space, 4-wise
independent (every subfamily of at most four signs is mutually independent), let $h(j)$ be
measurable random buckets in $\{0, \dots, m - 1\}$ with $P(h(j) = h(k)) = 1/m$ for $j \ne k$, with
$x/0 = 0$, and let the vector of signs be independent of the vector of buckets. Then, for all
$x, y \in \mathbb{R}^d$,

$$
\operatorname{Var} \sum_b \varphi(x)_b \varphi(y)_b
= \frac{1}{m} \sum_{j \ne k} \bigl(x_j^2 y_k^2 + x_j y_j x_k y_k\bigr).
$$

Source: in substance, K. Weinberger, A. Dasgupta, J. Langford, A. Smola and J. Attenberg, *Feature
Hashing for Large Scale Multitask Learning*, International Conference on Machine Learning (ICML),
2009. Derived here: the statement under 4-wise independent signs and the collision probability
      $1/m$. -/
theorem variance_inner_hashed [IsProbabilityMeasure μ] {ε : Fin d → Ω → ℝ}
    {h : Fin d → Ω → Fin m} (hε : ∀ j, Measurable (ε j)) (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1)
    (hmean : ∀ j, μ[ε j] = 0) (hfour : FourWiseIndependent ε μ) (hh : ∀ j, Measurable (h j))
    (hcoll : ∀ j k, j ≠ k → μ.real {ω | h j ω = h k ω} = 1 / m)
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ) (x y : Fin d → ℝ) :
    Var[fun ω => ∑ b, hashed ε h x ω b * hashed ε h y ω b; μ] =
      (∑ j, ∑ k with k ≠ j, (x j ^ 2 * y k ^ 2 + x j * y j * (x k * y k))) / m := by
  have hsq := sign_sq hsign
  have hpair := pairwise_of_four hfour
  set W : Ω → ℝ := fun ω => ∑ j, ∑ k ∈ Finset.univ.erase j,
    x j * y k * (ε j ω * ε k ω) * same h j k ω with hW
  -- the inner product is its mean plus the off-diagonal part `W`
  have hS : (fun ω => ∑ b, hashed ε h x ω b * hashed ε h y ω b) =
      fun ω => W ω + ∑ j, x j * y j := by
    funext ω
    rw [inner_hashed_eq, hW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hsq, same_self]
    ring
  have hWL2 : MemLp W 2 μ := memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ =>
    memLp_pair_same hε hsign hh _ j k
  have hint : ∀ j k, Integrable (fun ω => x j * y k * (ε j ω * ε k ω) * same h j k ω) μ :=
    fun j k => integrable_pair_same hε hsign hh _ j k
  rw [hS, variance_add_const hWL2.aestronglyMeasurable, variance_eq_sub hWL2]
  -- the off-diagonal part has mean `0`
  have hW0 : ∫ ω, W ω ∂μ = 0 := by
    rw [hW, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp_rw [mul_assoc (x j * y k)]
    rw [integral_const_mul, integral_pair_same hε hh hindep j k,
      integral_two hε hmean hpair (Ne.symm (Finset.mem_erase.1 hk).1)]
    ring
  -- its square, expanded over two pairs of coordinates
  have hW2 : ∀ ω, (W ^ 2) ω = ∑ j, ∑ k ∈ Finset.univ.erase j, ∑ l, ∑ n ∈ Finset.univ.erase l,
      x j * y k * (x l * y n) * (ε j ω * ε k ω * (ε l ω * ε n ω)) *
        (same h j k ω * same h l n ω) := by
    intro ω
    simp only [Pi.pow_apply, hW, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hint4 : ∀ j k l n, Integrable (fun ω => x j * y k * (x l * y n) *
      (ε j ω * ε k ω * (ε l ω * ε n ω)) * (same h j k ω * same h l n ω)) μ :=
    fun j k l n => integrable_quad_same hε hsign hh _ j k l n
  rw [integral_congr_ae (Filter.Eventually.of_forall hW2), hW0]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun n _ => hint4 j k l n]
  -- each mean factors, and only the pairs `(j, k)` and `(k, j)` are left
  have hcollj : ∀ j k : Fin d, k ≠ j → ∫ ω, same h j k ω * same h j k ω ∂μ = 1 / m := by
    intro j k hkj
    simp_rw [same_mul_self]
    rw [integral_same hh, hcoll j k (Ne.symm hkj)]
  have hcollj' : ∀ j k : Fin d, k ≠ j → ∫ ω, same h j k ω * same h k j ω ∂μ = 1 / m := by
    intro j k hkj
    simp_rw [same_comm j k, same_mul_self]
    rw [integral_same hh, hcoll j k (Ne.symm hkj)]
  rw [sq (0 : ℝ), mul_zero, sub_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_ne' Finset.univ j, Finset.sum_div,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      integrable_finsetSum _ fun n _ => hint4 j k l n]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun n _ => hint4 j k l n,
    Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun n _ => hint4 j k l n]
  have hterm : ∀ l n, l ≠ n → ∫ ω, x j * y k * (x l * y n) *
      (ε j ω * ε k ω * (ε l ω * ε n ω)) * (same h j k ω * same h l n ω) ∂μ =
      if (l = j ∧ n = k) ∨ (l = k ∧ n = j) then
        x j * y k * (x l * y n) * ∫ ω, same h j k ω * same h l n ω ∂μ else 0 := by
    intro l n hln
    simp_rw [mul_assoc (x j * y k * (x l * y n))]
    rw [integral_const_mul, integral_quad_same hε hh hindep j k l n,
      integral_corr hε hsign hmean hfour (Ne.symm hkj) hln]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n hn =>
    hterm l n (Ne.symm (Finset.mem_erase.1 hn).1)]
  rw [sum_pick (Ne.symm hkj), hcollj j k hkj, hcollj' j k hkj]
  ring

end MathlibExt.Probability.Streaming.FeatureHashing
