/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.CoveringRademacher
public import MathlibExt.Analysis.CoveringNumbers
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dudley chaining bounds for Rademacher complexity

Chaining bounds of Matus Telgarsky, *Deep learning theory* lecture notes,
version 2021-10-27, Section 15.2, Theorem 15.2 (Dudley),
https://mjt.cs.illinois.edu/dlt/.

## Normalization

The native complexity `rademacherComplexity` is the source's unnormalized
quantity divided by the sample size `n`, and `empiricalCoveringNumber` at
empirical radius `b` is the proper Euclidean covering number at radius `b * √n`
(`sqrt_mul_empiricalL2Dist`), with centres inside the set. The supremum is of
correlations, not absolute correlations. No second Rademacher or cover theory
is defined here.

## Discrete bound

`dudley_discrete` is the normalized discrete chaining bound: for sample size
`n ≥ 1`, a possibly infinite `U ⊆ [-1, 1] ^ n` containing `0`, and every
truncation `N ≥ 1`,
`R(U) ≤ 2 ^ (1 - N) + (6 / √n) * ∑_{i=1}^{N-1} 2 ^ -i * √(log N(2 ^ -i))`.
The tail is written `2 / 2 ^ N` and the scales as exact positive reals, so
`N = 1` has an empty sum and value one. Proper covering numbers at positive
scales of a bounded set are finite
(`empiricalCoveringNumber_ne_top_of_mem_cube`); the statements use
`ENat.toNat` only at such scales.

## Integral corollary and comparison

`dudley_integral` is the normalized entropy-integral corollary. It is stated
for every positive cutoff `a` using the ordinary measure integral over the
half-open interval `(a, 1 / 2]`, which is empty (hence contributes zero) when
`a ≥ 1 / 2`; in particular the value at `a = 1 / 2` is exactly `2`, and cutoffs
above `1 / 2` cannot improve the infimum over cutoffs. This differs
deliberately from the printed display form with an oriented integral from `a`
to `1 / 2`: the oriented form is valid only for `0 < a ≤ 1 / 2` (it goes wrong
above the endpoint, e.g. `U = {-1, 0, 1}`, `n = 1`, `a = 1` has `R = 1` while
the signed formula gives `4 - 6 * √(log 3) < 0`). `dudley_comparison` keeps the
proof content for cutoffs in range: for each `0 < a ≤ 1 / 2` some dyadic `N`
has discrete right-hand side at most the integral right-hand side, so the
integral corollary follows from the discrete bound on `(0, 1 / 2]` and from the
trivial normalization bound `rademacherComplexity_le_one_of_mem_cube` above
`1 / 2`.

## Linear-class client

`rademacherComplexity_linear_le` is the volumetric consumer: for a fixed sample
in the unit ball of `d`-dimensional Euclidean space, the class of inner-product
predictions with `‖w‖ ≤ 1` has complexity at most `28 * √(d / n)`. The proof
pushes a proper volumetric net forward under the 1-Lipschitz empirical
prediction map (`linearCoveringNumber_log_le`), uses `log (1 + 2 / b) ≤ 2 / b`,
and chains with cutoff `min (1 / 2) √(d / n)` through the integral corollary.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Rademacher

open scoped NNReal RealInnerProductSpace

open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
  (rademacherSign norm_rademacherSign card_sign_vectors)

/-- Dyadic empirical mesh scale `2 ^ -(j + 1)` as a nonnegative real: the `j`-th
chaining scale for `j = 0, 1, ...`, matching `2 ^ -i` for `i = j + 1`. -/
noncomputable def dudleyScale (j : ℕ) : ℝ≥0 :=
  ((2 : ℝ≥0) ^ (j + 1))⁻¹

/-- Normalized discrete Dudley right-hand side: `2 ^ (1 - N)` plus
`(6 / √n)` times the chaining sum `∑_{i=1}^{N-1} 2 ^ -i * √(log N(2 ^ -i))`,
indexed by `j = i - 1` over `Finset.range (N - 1)`. At `N = 1` the sum is empty
and the value is one. -/
noncomputable def dudleyDiscreteRHS (N n : ℕ) (U : Set (Fin n → ℝ)) : ℝ :=
  2 / 2 ^ N + (6 / √n) * ∑ j ∈ Finset.range (N - 1),
    (dudleyScale j : ℝ) * √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))

/-- Normalized Dudley integral right-hand side: `4 * a` plus `(12 / √n)` times
the ordinary measure integral of `√(log N(b))` over `(a, 1 / 2]`, empty (hence
zero) for `a ≥ 1 / 2`. -/
noncomputable def dudleyIntegralRHS (a : ℝ) (n : ℕ) (U : Set (Fin n → ℝ)) : ℝ :=
  4 * a + (12 / √n) * ∫ b in Set.Ioc a (1 / 2),
    √(Real.log ((empiricalCoveringNumber b.toNNReal U).toNat))

/-- Every chaining scale is positive. -/
private lemma dudleyScale_pos (j : ℕ) : 0 < dudleyScale j := by
  unfold dudleyScale
  positivity

/-- Chaining scales as reals. -/
private lemma dudleyScale_coe (j : ℕ) : (dudleyScale j : ℝ) = ((2 : ℝ) ^ (j + 1))⁻¹ := by
  unfold dudleyScale
  simp

/-- A vector of the cube `[-1, 1] ^ n` has Euclidean norm at most `√n`. -/
private lemma norm_toLp_le_sqrt {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    ‖WithLp.toLp 2 a‖ ≤ √n := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖a i‖ ^ 2) 1 fun i _ =>
    pow_le_one₀ (norm_nonneg _) (ha i)

/-- Finiteness of proper empirical covers: for sample size `n ≥ 1`, a set `U`
of sample-value vectors with `U ⊆ [-1, 1] ^ n`, and a positive scale `α > 0`,
the proper empirical covering number is finite,
`empiricalCoveringNumber α U ≠ ⊤`. Centres are internal to `U` at Euclidean
radius `α * √n`; no `0 ∈ U` hypothesis is needed. -/
theorem empiricalCoveringNumber_ne_top_of_mem_cube {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1)
    {α : ℝ≥0} (hα : 0 < α) :
    empiricalCoveringNumber α U ≠ ⊤ := by
  have hsub : WithLp.toLp 2 '' U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) √n := by
    rintro _ ⟨a, ha, rfl⟩
    simpa using norm_toLp_le_sqrt (hU a ha)
  have hr : α * NNReal.sqrt n ≠ 0 := by positivity
  obtain ⟨N, hNsub, hNfin, hNcov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr
    ((isCompact_closedBall 0 √n).totallyBounded.subset hsub)
  exact ne_top_of_le_ne_top (Set.encard_lt_top_iff.2 hNfin).ne
    (Metric.IsCover.coveringNumber_le_encard hNsub hNcov)

/-- For a set `U` in the cube `[-1, 1] ^ n` with `n ≥ 1` and radii `0 < β ≤ γ`, the empirical
covering number of `U` at `γ` is at most the one at `β`, as natural numbers. -/
private lemma toNat_empiricalCoveringNumber_anti {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {β γ : ℝ≥0} (hβ : 0 < β) (h : β ≤ γ) :
    (empiricalCoveringNumber γ U).toNat ≤ (empiricalCoveringNumber β U).toNat :=
  ENat.toNat_le_toNat (Metric.coveringNumber_anti (mul_le_mul_left h _))
    (empiricalCoveringNumber_ne_top_of_mem_cube hn hU hβ)

/-- For a set `U` in the cube `[-1, 1] ^ n` with `n ≥ 1` and a radius `β > 0`, there is a choice of
centres, each at Euclidean distance at most `β * √n` from its point of `U`, taking finitely many
values on `U`: at most the empirical covering number of `U` at `β`. -/
private lemma exists_centre {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {β : ℝ≥0} (hβ : 0 < β) :
    ∃ sel : (Fin n → ℝ) → (Fin n → ℝ), (sel '' U).Finite ∧
      (sel '' U).ncard ≤ (empiricalCoveringNumber β U).toNat ∧
      ∀ a ∈ U, ‖WithLp.toLp 2 (a - sel a)‖ ≤ β * √n := by
  obtain ⟨C, -, hCfin, hCcov, hCenc⟩ := Metric.exists_set_encard_eq_coveringNumber
    (empiricalCoveringNumber_ne_top_of_mem_cube hn hU hβ)
  have h (a : Fin n → ℝ) : ∃ c : Fin n → ℝ, a ∈ U →
      WithLp.toLp 2 c ∈ C ∧ ‖WithLp.toLp 2 (a - c)‖ ≤ β * √n := by
    by_cases ha : a ∈ U
    · obtain ⟨c, hcC, hc⟩ := Set.mem_iUnion₂.1
        (Metric.isCover_iff_subset_iUnion_closedBall.1 hCcov ⟨a, ha, rfl⟩)
      exact ⟨WithLp.ofLp c, fun _ => ⟨hcC, by simpa [dist_eq_norm] using hc⟩⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose sel hsel using h
  have hsub : WithLp.toLp 2 '' (sel '' U) ⊆ C := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact (hsel a ha).1
  refine ⟨sel, (hCfin.subset hsub).of_finite_image (WithLp.toLp_injective 2).injOn, ?_,
    fun a ha => (hsel a ha).2⟩
  rw [← Set.ncard_image_of_injective _ (WithLp.toLp_injective 2)]
  exact (Set.ncard_le_ncard hsub hCfin).trans_eq (by rw [Set.ncard_def, hCenc]; rfl)

/-- Cauchy-Schwarz bound on one sign correlation: the correlation of the signs with a vector is at
most `√n` times the Euclidean norm of the vector. -/
private lemma signCorr_le_sqrt_mul_norm {n : ℕ} (ε : Fin n → Bool) (d : Fin n → ℝ) :
    signCorr ε d ≤ √n * ‖WithLp.toLp 2 d‖ := by
  have h (i : Fin n) : rademacherSign ℝ ε i ^ 2 = 1 := by
    rw [← sq_abs, ← Real.norm_eq_abs, norm_rademacherSign, one_pow]
  simpa [signCorr, h, EuclideanSpace.norm_eq] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (rademacherSign ℝ ε) d

/-- If for every sign vector the supremum of the correlations over `U` is at most `c` plus the sum
of the suprema over finitely many sets `W j`, then the complexity of `U` is at most `c / n` plus the
sum of the complexities of the `W j`. -/
private lemma rademacherComplexity_le_of_supCorr_le {n : ℕ} {U : Set (Fin n → ℝ)} {s : Finset ℕ}
    {W : ℕ → Set (Fin n → ℝ)} {c : ℝ}
    (h : ∀ ε, supCorr U ε ≤ c + ∑ j ∈ s, supCorr (W j) ε) :
    rademacherComplexity U ≤ (n : ℝ)⁻¹ * c + ∑ j ∈ s, rademacherComplexity (W j) := by
  have hsum := Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) => h ε
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_sign_vectors, nsmul_eq_mul,
    Finset.sum_comm, Nat.cast_pow, Nat.cast_ofNat] at hsum
  calc (n : ℝ)⁻¹ * ((2 ^ n)⁻¹ * ∑ ε, supCorr U ε)
      ≤ (n : ℝ)⁻¹ * ((2 ^ n)⁻¹ * (2 ^ n * c + ∑ j ∈ s, ∑ ε, supCorr (W j) ε)) := by gcongr
    _ = _ := by
      simp only [rademacherComplexity, ← Finset.mul_sum]
      rw [mul_add (2 ^ n : ℝ)⁻¹, inv_mul_cancel_left₀ (by positivity), mul_add]

/-- Discrete Dudley chaining bound in normalized form. Let `n ≥ 1`, let `U`
be a set of sample-value vectors with `0 ∈ U ⊆ [-1, 1] ^ n` (possibly
infinite), and for every integer truncation index `N ≥ 1`, the normalized
empirical Rademacher complexity obeys
`rademacherComplexity U ≤ dudleyDiscreteRHS N n U`, where the right-hand side
is the dyadic truncated sum with residual `2 / 2 ^ N`, coefficient `6 / √n`,
scales `2 ^ -i` for `1 ≤ i ≤ N - 1`, and proper internal
`empiricalCoveringNumber` values at Euclidean radii `2 ^ -i * √n`. For `N = 1`
the sum is empty and the right-hand side is one. -/
theorem dudley_discrete {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    rademacherComplexity U ≤ dudleyDiscreteRHS N n U := by
  choose sel hfin hcard hsel using fun j => exists_centre hn hU (dudleyScale_pos j)
  -- the centres of level `ℓ`: the origin at level `0`, the net at scale `2 ^ -ℓ` above
  let s (ℓ : ℕ) : (Fin n → ℝ) → (Fin n → ℝ) := Nat.casesOn ℓ (fun _ => 0) sel
  let K (j : ℕ) : ℕ := (empiricalCoveringNumber (dudleyScale j) U).toNat
  have hK (j : ℕ) : 1 ≤ K j :=
    ((Set.ncard_pos (hfin j)).2 (Set.Nonempty.image _ ⟨0, h0⟩)).trans_le (hcard j)
  have hs0 : s 0 '' U ⊆ {0} := by
    rintro _ ⟨a, -, rfl⟩
    rfl
  have hrad (ℓ : ℕ) (a : Fin n → ℝ) (ha : a ∈ U) : ‖WithLp.toLp 2 (a - s ℓ a)‖ ≤ √n / 2 ^ ℓ := by
    cases ℓ with
    | zero => simpa [s] using norm_toLp_le_sqrt (hU a ha)
    | succ j => exact (hsel j a ha).trans_eq (by rw [dudleyScale_coe]; ring)
  have hsfin (ℓ : ℕ) : (s ℓ '' U).Finite := by
    cases ℓ with
    | zero => exact (Set.finite_singleton 0).subset hs0
    | succ j => exact hfin j
  have hscard (j : ℕ) : (s j '' U).ncard ≤ K j := by
    cases j with
    | zero => exact (Set.ncard_le_ncard hs0).trans (by simpa using hK 0)
    | succ j =>
      refine (hcard j).trans (toNat_empiricalCoveringNumber_anti hn hU (dudleyScale_pos _) ?_)
      rw [← NNReal.coe_le_coe, dudleyScale_coe, dudleyScale_coe]
      gcongr <;> norm_num
  -- the increments between consecutive levels
  let W (j : ℕ) : Set (Fin n → ℝ) := (fun a => s (j + 1) a - s j a) '' U
  have hWsub (j : ℕ) : W j ⊆ Set.image2 (· - ·) (s (j + 1) '' U) (s j '' U) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
  have hW2 (j : ℕ) : (Set.image2 (· - ·) (s (j + 1) '' U) (s j '' U)).Finite :=
    (hsfin (j + 1)).image2 _ (hsfin j)
  have hWfin (j : ℕ) : (W j).Finite := (hW2 j).subset (hWsub j)
  have hWcard (j : ℕ) : (W j).ncard ≤ K j ^ 2 := by
    rw [sq]
    exact (Set.ncard_le_ncard (hWsub j) (hW2 j)).trans
      ((Set.ncard_image2_le (hsfin (j + 1)) (hsfin j)).trans (Nat.mul_le_mul (hcard j) (hscard j)))
  have hW (j : ℕ) : rademacherComplexity (W j) ≤ 6 / √n * (dudleyScale j * √(Real.log (K j))) := by
    have hWne : (W j).Nonempty := ⟨_, 0, h0, rfl⟩
    have hK0 : 0 ≤ Real.log (K j) := Real.log_natCast_nonneg _
    have hlog : √(2 * Real.log (W j).ncard) ≤ 2 * √(Real.log (K j)) := by
      have h := Real.log_le_log (by exact_mod_cast (Set.ncard_pos (hWfin j)).2 hWne)
        (by exact_mod_cast hWcard j : ((W j).ncard : ℝ) ≤ (K j : ℝ) ^ 2)
      rw [Real.log_pow, Nat.cast_ofNat] at h
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hK0]
      linarith
    refine (rademacherComplexity_le_of_finite (hWfin j) hWne
      (by positivity : 0 ≤ 3 * (√n / 2 ^ (j + 1))) ?_).trans ?_
    · rintro _ ⟨a, ha, rfl⟩
      rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [← sub_sub_sub_cancel_left _ _ a, WithLp.toLp_sub]
      refine (norm_sub_le _ _).trans ((add_le_add (hrad j a ha) (hrad (j + 1) a ha)).trans_eq ?_)
      rw [pow_succ]
      ring
    · calc _ ≤ 3 * (√n / 2 ^ (j + 1)) * (2 * √(Real.log (K j))) / n := by gcongr
        _ = _ := by
          have hn' : (n : ℝ) = √n * √n := (Real.mul_self_sqrt n.cast_nonneg).symm
          rw [dudleyScale_coe]
          nth_rw 2 [hn']
          field_simp
          ring
  have hper (ε : Fin n → Bool) : supCorr U ε ≤
      √n * (√n / 2 ^ (N - 1)) + ∑ j ∈ Finset.range (N - 1), supCorr (W j) ε := by
    refine csSup_le ⟨_, 0, h0, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have h1 : signCorr ε a = signCorr ε (a - s (N - 1) a) +
        ∑ j ∈ Finset.range (N - 1), signCorr ε (s (j + 1) a - s j a) := by
      simp only [(isLinearMap_signCorr ε).map_sub]
      rw [Finset.sum_range_sub fun j => signCorr ε (s j a),
        show signCorr ε (s 0 a) = 0 from (isLinearMap_signCorr ε).map_zero]
      ring
    rw [h1]
    exact add_le_add ((signCorr_le_sqrt_mul_norm _ _).trans (by gcongr; exact hrad _ a ha))
      (Finset.sum_le_sum fun j _ =>
        le_csSup ((hWfin j).image _).bddAbove ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
  refine (rademacherComplexity_le_of_supCorr_le hper).trans (add_le_add (le_of_eq ?_) ?_)
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Nat.add_sub_cancel, ← mul_div_assoc, Real.mul_self_sqrt n.cast_nonneg, pow_succ]
    field_simp
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hW j

/-- For a set `U` in the cube `[-1, 1] ^ n` with `n ≥ 1`, the entropy integrand `√(log N(β))`, with
`N(β)` the empirical covering number of `U` at radius `β`, is antitone on positive radii. -/
private lemma entropy_antitoneOn {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) :
    AntitoneOn (fun β : ℝ => √(Real.log (empiricalCoveringNumber β.toNNReal U).toNat))
      (Set.Ioi 0) := by
  intro x hx y _ hxy
  have h := toNat_empiricalCoveringNumber_anti hn hU (Real.toNNReal_pos.2 hx)
    (Real.toNNReal_mono hxy)
  refine Real.sqrt_le_sqrt ?_
  rcases (empiricalCoveringNumber y.toNNReal U).toNat.eq_zero_or_pos with h0 | h0
  · simpa [h0] using Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)

/-- For a set `U` in the cube `[-1, 1] ^ n` with `n ≥ 1`, the entropy integrand `√(log N(β))`, with
`N(β)` the empirical covering number of `U` at radius `β`, is integrable between any two positive
radii. -/
private lemma intervalIntegrable_entropy {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    IntervalIntegrable (fun β : ℝ => √(Real.log (empiricalCoveringNumber β.toNNReal U).toNat))
      MeasureTheory.volume l r :=
  AntitoneOn.intervalIntegrable ((entropy_antitoneOn hn hU).mono fun x (hx : x ∈ Set.uIcc l r) =>
    (lt_min hl hr).trans_le hx.1)

/-- Dyadic-to-integral comparison in normalized form. Let `n ≥ 1` and let `U`
be a set of sample-value vectors with `U ⊆ [-1, 1] ^ n`, with no origin
hypothesis. For every cutoff `0 < a ≤ 1 / 2` there is an integer `N ≥ 1` with
`dudleyDiscreteRHS N n U ≤ dudleyIntegralRHS a n U`: the normalized discrete
chaining bound is at most the normalized integral bound. -/
theorem dudley_comparison {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ dudleyDiscreteRHS N n U ≤ dudleyIntegralRHS a n U := by
  have hint {l r : ℝ} (hl : 0 < l) (hr : 0 < r) := intervalIntegrable_entropy hn hU hl hr
  have hpos (j : ℕ) : (0 : ℝ) < dudleyScale j := dudleyScale_pos j
  have hkey (m : ℕ) : ∑ j ∈ Finset.range m,
      (dudleyScale j : ℝ) * √(Real.log (empiricalCoveringNumber (dudleyScale j) U).toNat) ≤
        2 * ∫ β in (dudleyScale m : ℝ)..1 / 2,
          √(Real.log (empiricalCoveringNumber β.toNNReal U).toNat) := by
    induction m with
    | zero => simp [dudleyScale_coe]
    | succ m ih =>
      have hd : (dudleyScale m : ℝ) = 2 * dudleyScale (m + 1) := by
        rw [dudleyScale_coe, dudleyScale_coe, pow_succ _ (m + 1)]
        ring
      have h := intervalIntegral.integral_mono_on (by linarith [hpos (m + 1)])
        intervalIntegrable_const (hint (hpos (m + 1)) (hpos m)) fun x hx =>
          entropy_antitoneOn hn hU ((hpos _).trans_le hx.1) (hpos m) hx.2
      simp only [intervalIntegral.integral_const, smul_eq_mul, Real.toNNReal_coe] at h
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hint (hpos (m + 1)) (hpos m)) (hint (hpos m) (by norm_num))]
      rw [hd] at h ih ⊢
      linarith
  obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near_of_lt_one (x := 2 * a) (y := 1 / 2) (by positivity)
    (by linarith) (by norm_num) (by norm_num)
  have hM : (dudleyScale M : ℝ) = (1 / 2) ^ (M + 1) := by
    rw [dudleyScale_coe, one_div, inv_pow]
  refine ⟨M + 1, by omega, add_le_add ?_ ?_⟩
  · rw [← hM, dudleyScale_coe] at hM1
    rw [div_eq_mul_inv]
    linarith
  · have h := intervalIntegral.integral_mono_interval (a := dudleyScale M)
      (by rw [hM, pow_succ]; linarith)
      (by rw [dudleyScale_coe, one_div]; gcongr; exact le_self_pow₀ (by norm_num) (by omega)) le_rfl
      (.of_forall fun _ => Real.sqrt_nonneg _) (hint ha0 (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Nat.add_sub_cancel, ← intervalIntegral.integral_of_le ha1]
    calc _ ≤ 6 / √n * (2 * ∫ β in a..1 / 2,
          √(Real.log (empiricalCoveringNumber β.toNNReal U).toNat)) := by
          gcongr
          exact (hkey M).trans (by linarith)
      _ = _ := by ring

/-- If every vector `a ∈ U ⊆ ℝⁿ` satisfies `|a i| ≤ 1` for every coordinate `i`, the empirical
Rademacher complexity of `U` is at most `1`. -/
theorem rademacherComplexity_le_one_of_mem_cube {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) :
    rademacherComplexity U ≤ 1 := by
  have h := rademacherComplexity_le_of_supCorr_le (U := U) (c := n) (s := ∅) (W := fun _ => ∅)
    fun ε => ?_
  · rw [Finset.sum_empty, add_zero] at h
    exact h.trans inv_mul_le_one
  rw [Finset.sum_empty, add_zero]
  refine Real.sSup_le ?_ n.cast_nonneg
  rintro _ ⟨a, ha, rfl⟩
  exact (signCorr_le_norm ε a).trans
    (mul_le_of_le_one_right n.cast_nonneg ((pi_norm_le_iff_of_nonneg zero_le_one).2 (hU a ha)))

/-- Entropy-integral Dudley bound in normalized form. Let `n ≥ 1` and let `U`
be a set of sample-value vectors with `0 ∈ U ⊆ [-1, 1] ^ n`. For every cutoff
`a > 0`, the normalized empirical Rademacher complexity obeys
`rademacherComplexity U ≤ dudleyIntegralRHS a n U`, where the right-hand side
is `4 * a` plus `(12 / √n)` times the ordinary set integral of the proper
`√(log (empiricalCoveringNumber b.toNNReal U).toNat)` over `(a, 1 / 2]`, i.e.
`4 * a + ((12 / √n) * ∫ ...)`. The interval is empty, so the integral is zero,
for `a ≥ 1 / 2`; at `a = 1 / 2` the bound is `2`. No oriented integral from
`a` is used above the endpoint. -/
theorem dudley_integral {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ} (ha : 0 < a) :
    rademacherComplexity U ≤ dudleyIntegralRHS a n U := by
  rcases lt_or_ge a (1 / 2) with ha1 | ha1
  · obtain ⟨N, hN, hle⟩ := dudley_comparison hn hU ha ha1.le
    exact (dudley_discrete hn h0 hU N hN).trans hle
  · refine (rademacherComplexity_le_one_of_mem_cube hU).trans ?_
    rw [dudleyIntegralRHS, Set.Ioc_eq_empty_of_le ha1, MeasureTheory.setIntegral_empty]
    linarith

/-- Unit-ball linear predictors on `d`-dimensional Euclidean space:
`z ↦ ⟪w, z⟫` for `‖w‖ ≤ 1`. -/
noncomputable def linearPredictors (d : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ f = fun z => ⟪w, z⟫}

/-- Volumetric log-cover bound for linear predictors. Let `d` be a dimension and `S` a fixed sample
of `n` Euclidean points with `‖S i‖ ≤ 1` for all `i`; `d = 0` or `n = 0` is allowed. For the class
`linearPredictors d` of maps `z ↦ ⟪w, z⟫` with `‖w‖ ≤ 1`, and every positive radius `b > 0`, the
internal (proper) empirical covering number satisfies `log N(b) ≤ d * log (1 + 2 / b)` in natural
log, with centres inside the sample-value class. -/
theorem linearCoveringNumber_log_le {d n : ℕ}
    {S : Fin n → EuclideanSpace ℝ (Fin d)} (hS : ∀ i, ‖S i‖ ≤ 1)
    {b : ℝ} (hb : 0 < b) :
    Real.log ((empiricalCoveringNumber b.toNNReal
      (sampleValues (linearPredictors d) S)).toNat)
      ≤ d * Real.log (1 + 2 / b) := by
  obtain ⟨C, hCball, hCcov, hCcard⟩ := euclidean_ball_net (m := d) (R := 1) zero_le_one hb
  rw [mul_one] at hCcard
  have hcov : Metric.IsCover (b.toNNReal * NNReal.sqrt n)
      (WithLp.toLp 2 '' sampleValues (linearPredictors d) S)
      (WithLp.toLp 2 '' ((fun w i => ⟪w, S i⟫) '' (C : Set (EuclideanSpace ℝ (Fin d))))) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨c, hcC, hdist⟩ := hCcov w hw
    refine Set.mem_iUnion₂.2 ⟨_, ⟨_, ⟨c, hcC, rfl⟩, rfl⟩, Metric.mem_closedBall.2 ?_⟩
    rw [NNReal.coe_mul, Real.coe_toNNReal b hb.le, Real.coe_sqrt, NNReal.coe_natCast,
      EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt n.cast_nonneg, mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ (b ^ 2) fun i _ =>
      pow_le_pow_left₀ dist_nonneg ?_ 2).trans_eq (by simp)
    rw [Real.dist_eq, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hS i)).trans (by rwa [← dist_eq_norm]))
  have hsub : WithLp.toLp 2 '' ((fun w i => ⟪w, S i⟫) '' (C : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      WithLp.toLp 2 '' sampleValues (linearPredictors d) S := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨w, hCball w hw, rfl⟩, rfl⟩, rfl⟩
  have hle : (empiricalCoveringNumber b.toNNReal
      (sampleValues (linearPredictors d) S)).toNat ≤ C.card :=
    ENat.toNat_le_toNat ((hcov.coveringNumber_le_encard hsub).trans ((Set.encard_image_le _ _).trans
      ((Set.encard_image_le _ _).trans_eq (Set.encard_coe_eq_coe_finsetCard C))))
      (ENat.natCast_ne_top _)
  rcases Nat.eq_zero_or_pos (empiricalCoveringNumber b.toNNReal
      (sampleValues (linearPredictors d) S)).toNat with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg d.cast_nonneg (Real.log_nonneg (by linarith [div_pos two_pos hb]))
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hpos) ((Nat.cast_le.2 hle).trans hCcard)

/-- Rademacher bound for linear predictors via chaining. Let `S` be a fixed
sample of `n` points in `d`-dimensional Euclidean space with `‖S i‖ ≤ 1` for
all `i`, and consider `z ↦ ⟪w, z⟫` with `‖w‖ ≤ 1`. For `d ≥ 1` and `n ≥ 1`,
`rademacherComplexity (sampleValues (linearPredictors d) S) ≤ 28 * √(d / n)`.
The proof chains the volumetric log-cover estimate through the entropy
integral at cutoff `min (1 / 2) √(d / n)`; `28` is the constant this route
gives, with no sharpness claim. -/
theorem rademacherComplexity_linear_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {S : Fin n → EuclideanSpace ℝ (Fin d)} (hS : ∀ i, ‖S i‖ ≤ 1) :
    rademacherComplexity (sampleValues (linearPredictors d) S)
      ≤ 28 * √((d : ℝ) / n) := by
  have hUc : ∀ a ∈ sampleValues (linearPredictors d) S, ∀ i, |a i| ≤ 1 := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ i
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hw (hS i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h0 : (0 : Fin n → ℝ) ∈ sampleValues (linearPredictors d) S :=
    ⟨_, ⟨0, by simp, rfl⟩, by ext; simp⟩
  have hs0 : 0 < √((d : ℝ) / n) := by positivity
  rcases lt_or_ge √((d : ℝ) / n) (1 / 2) with h | h
  swap
  · -- cutoff `1 / 2`, with an empty integral
    refine (dudley_integral hn h0 hUc one_half_pos).trans ?_
    rw [dudleyIntegralRHS, Set.Ioc_self, MeasureTheory.setIntegral_empty]
    linarith
  -- cutoff `√(d / n)`, comparing the integrand with the derivative of `2 * √(2 * d) * √b`
  have hpos {x : ℝ} (hx : x ∈ Set.uIcc √((d : ℝ) / n) (1 / 2)) : 0 < x :=
    (lt_min hs0 (by norm_num)).trans_le hx.1
  have hF (x : ℝ) (hx : x ∈ Set.uIcc √((d : ℝ) / n) (1 / 2)) :
      HasDerivAt (fun b => 2 * √(2 * d) * √b) (2 * √(2 * d) * (1 / (2 * √x))) x :=
    (Real.hasDerivAt_sqrt (hpos hx).ne').const_mul _
  have hFint : IntervalIntegrable (fun x => 2 * √(2 * d) * (1 / (2 * √x))) MeasureTheory.volume
      √((d : ℝ) / n) (1 / 2) :=
    ContinuousOn.intervalIntegrable fun x hx => by
      have := (Real.sqrt_pos.2 (hpos hx)).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have h1 := intervalIntegral.integral_mono_on h.le
    (intervalIntegrable_entropy hn hUc hs0 (by norm_num)) hFint fun β hβ => by
      have hβ0 : 0 < β := hs0.trans_le hβ.1
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / β)
      calc _ ≤ √(2 * d / β) := Real.sqrt_le_sqrt ((linearCoveringNumber_log_le hS hβ0).trans
            ((mul_le_mul_of_nonneg_left hlog d.cast_nonneg).trans_eq (by ring)))
        _ = 2 * √(2 * d) * (1 / (2 * √β)) := by
            rw [Real.sqrt_div (by positivity)]
            ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hFint, mul_assoc _ _ √(1 / 2),
    ← Real.sqrt_mul (by positivity), mul_one_div, mul_div_cancel_left₀ _ two_ne_zero] at h1
  have h2 := dudley_integral hn h0 hUc hs0
  rw [dudleyIntegralRHS, ← intervalIntegral.integral_of_le h.le] at h2
  calc _ ≤ 4 * √((d : ℝ) / n) + 12 / √n * (2 * √d) := h2.trans (by
        gcongr
        linarith [(by positivity : 0 ≤ 2 * √(2 * d) * √√((d : ℝ) / n))])
    _ = 28 * √((d : ℝ) / n) := by
        rw [Real.sqrt_div d.cast_nonneg]
        ring

end Cslib.MachineLearning.Rademacher
