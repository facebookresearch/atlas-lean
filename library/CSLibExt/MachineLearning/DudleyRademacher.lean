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

## Chaining with explicit nets

`chaining_bound_of_nets` is an unnormalized bound for an arbitrary family of vectors of
Euclidean norm at most `r` and arbitrary finite sets `T k` that approximate every vector
of the family within Euclidean distance `r / 2 ^ k`: the average over sign vectors of the
largest correlation is at most
`2 r √(2 log |T 0|) + ∑_{k < K} (2 r / 2 ^ k) √(2 log (|T (k + 1)| |T k|)) + (r / 2 ^ K) √n`.
The proof applies Massart's lemma (`rademacherComplexity_le_of_finite`) to the level-0
approximations and to the increments between consecutive levels, and the Cauchy–Schwarz
inequality to the residual at level `K`.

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
  (rademacherSign_eq_one_of rademacherSign_eq_neg_one_of)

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

/-- Square of a coordinate bounded by one. -/
private lemma sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  rw [← sq_abs x]
  exact pow_le_one₀ (abs_nonneg x) hx

/-- Coordinates in the cube have squared sum at most the sample size. -/
private lemma sum_sq_le_card_of_mem_cube {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, |a i| ≤ 1) : ∑ i, a i ^ 2 ≤ ↑n := by
  calc ∑ i, a i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => sq_le_one_of_abs_le_one (ha i))
    _ = ↑n := by simp

/-- Euclidean distance of sample-image points as a root sum of squares. -/
private lemma dist_toLp_eq_sqrt_sum {n : ℕ} (a b : Fin n → ℝ) :
    dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) = √(∑ i, (a i - b i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]

/-- A distance bound gives a squared-sum bound. -/
private lemma sum_sq_le_of_dist_le {n : ℕ} {a b : Fin n → ℝ} {r : ℝ}
    (h : dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤ r) :
    ∑ i, (a i - b i) ^ 2 ≤ r ^ 2 := by
  have hnn : 0 ≤ ∑ i, (a i - b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [dist_toLp_eq_sqrt_sum] at h
  calc ∑ i, (a i - b i) ^ 2 = (√(∑ i, (a i - b i) ^ 2)) ^ 2 :=
        (Real.sq_sqrt hnn).symm
    _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- Finiteness of proper empirical covers: for sample size `n ≥ 1`, a set `U`
of sample-value vectors with `U ⊆ [-1, 1] ^ n`, and a positive scale `α > 0`,
the proper empirical covering number is finite,
`empiricalCoveringNumber α U ≠ ⊤`. Centres are internal to `U` at Euclidean
radius `α * √n`; no `0 ∈ U` hypothesis is needed. -/
theorem empiricalCoveringNumber_ne_top_of_mem_cube {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1)
    {α : ℝ≥0} (hα : 0 < α) :
    empiricalCoveringNumber α U ≠ ⊤ := by
  unfold empiricalCoveringNumber
  have hsub : WithLp.toLp 2 '' U ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) √↑n := by
    rintro y ⟨a, ha, rfl⟩
    rw [Metric.mem_closedBall]
    have h1 : dist (WithLp.toLp 2 a) (0 : EuclideanSpace ℝ (Fin n)) =
        √(∑ i, a i ^ 2) := by
      have h2 := dist_toLp_eq_sqrt_sum (n := n) a 0
      simpa using h2
    rw [h1]
    exact Real.sqrt_le_sqrt (sum_sq_le_card_of_mem_cube (hU a ha))
  have htb : TotallyBounded (WithLp.toLp 2 '' U) :=
    (isCompact_closedBall 0 √↑n).totallyBounded.subset hsub
  have hnpos : (0 : ℝ≥0) < ↑n := by
    have h0 : 0 < n := by omega
    exact_mod_cast h0
  have hr : α * NNReal.sqrt ↑n ≠ 0 :=
    (mul_pos hα (NNReal.sqrt_pos.mpr hnpos)).ne'
  obtain ⟨N, hNsub, hNfin, hNcov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hr htb
  have hle : Metric.coveringNumber (α * NNReal.sqrt ↑n) (WithLp.toLp 2 '' U) ≤
      N.encard :=
    Metric.IsCover.coveringNumber_le_encard hNsub hNcov
  have hfin : N.encard ≠ ⊤ := ne_top_of_lt (Set.encard_lt_top_iff.mpr hNfin)
  exact ne_top_of_le_ne_top hfin hle

/-- A finite proper cover of a cube-bounded set containing the origin, with a
choice of centre for every point and exact minimal cardinality. -/
private lemma exists_proper_cover {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {β : ℝ≥0} (hβ : 0 < β) :
    ∃ V : Set (Fin n → ℝ), ∃ sel : (Fin n → ℝ) → (Fin n → ℝ),
      V ⊆ U ∧ V.Finite ∧ V.Nonempty ∧
      (∀ a ∈ U, sel a ∈ V ∧
        dist (WithLp.toLp 2 a) (WithLp.toLp 2 (sel a)) ≤ ↑(β * NNReal.sqrt n)) ∧
      V.ncard = (empiricalCoveringNumber β U).toNat := by
  have hN : empiricalCoveringNumber β U ≠ ⊤ :=
    empiricalCoveringNumber_ne_top_of_mem_cube hn hU hβ
  set E : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' U with hE
  have hN' : Metric.coveringNumber (β * NNReal.sqrt n) E ≠ ⊤ := hN
  obtain ⟨C, hCsub, hCfin, hCcov, hCenc⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hN'
  have hpre : ∀ c : ↥C, ∃ a : Fin n → ℝ, a ∈ U ∧ WithLp.toLp 2 a = ↑c := by
    intro c
    have hc := hCsub c.2
    rw [hE] at hc
    obtain ⟨a, ha, hca⟩ := hc
    exact ⟨a, ha, hca⟩
  choose g hgA hgc using hpre
  set V : Set (Fin n → ℝ) := (fun c : ↥C => g c) '' Set.univ with hV
  have hfinC : Finite ↥C := Set.finite_coe_iff.mpr hCfin
  have hVfin : V.Finite := by
    rw [hV]
    exact Set.finite_univ.image _
  have hVA : V ⊆ U := by
    rintro _ ⟨c, -, rfl⟩
    exact hgA c
  have himg : WithLp.toLp 2 '' V = C := by
    ext x
    constructor
    · intro hx
      rw [hV] at hx
      obtain ⟨b, ⟨c, -, rfl⟩, rfl⟩ := hx
      rw [hgc c]
      exact c.2
    · intro hx
      rw [hV]
      exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩, hgc ⟨x, hx⟩⟩
  have henc : V.encard = C.encard := by
    have h1 : (WithLp.toLp 2 '' V).encard = V.encard :=
      (WithLp.toLp_injective 2).injOn.encard_image
    rw [himg] at h1
    exact h1.symm
  have hVcard : V.ncard = (empiricalCoveringNumber β U).toNat := by
    unfold empiricalCoveringNumber
    rw [Set.ncard_def, henc, hCenc, hE]
  have hnn : (0 : ℝ) ≤ ↑(β * NNReal.sqrt n) := by positivity
  have hcov : ∀ a ∈ U, ∃ b ∈ V,
      dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤ ↑(β * NNReal.sqrt n) := by
    intro a ha
    have hmem : WithLp.toLp 2 a ∈ E := ⟨a, ha, rfl⟩
    obtain ⟨c, hcC, hce⟩ := hCcov hmem
    have hcV : c ∈ WithLp.toLp 2 '' V := by
      rw [himg]
      exact hcC
    obtain ⟨b, hbV, hbc⟩ := hcV
    refine ⟨b, hbV, ?_⟩
    have hed : edist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤ ↑(β * NNReal.sqrt n) := by
      rw [hbc]
      exact hce
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hed
  have hsel : ∀ a, ∃ b, a ∈ U → (b ∈ V ∧
      dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤ ↑(β * NNReal.sqrt n)) := by
    intro a
    by_cases ha : a ∈ U
    · obtain ⟨b, hb, hdb⟩ := hcov a ha
      exact ⟨b, fun _ => ⟨hb, hdb⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose sel hsel using hsel
  refine ⟨V, sel, hVA, hVfin, ⟨sel 0, (hsel 0 h0).1⟩, (fun a ha => hsel a ha),
    hVcard⟩

/-- The chosen minimal proper cover at chaining scale `j`. -/
private noncomputable def coverSet {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) : Set (Fin n → ℝ) :=
  (exists_proper_cover hn h0 hU (dudleyScale_pos j)).choose

/-- The chosen centre selector at chaining scale `j`. -/
private noncomputable def coverSel {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  ((exists_proper_cover hn h0 hU (dudleyScale_pos j)).choose_spec).choose

private lemma coverSet_spec {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    coverSet hn h0 hU j ⊆ U ∧ (coverSet hn h0 hU j).Finite ∧
    (coverSet hn h0 hU j).Nonempty ∧
    (∀ a ∈ U, coverSel hn h0 hU j a ∈ coverSet hn h0 hU j ∧
      dist (WithLp.toLp 2 a) (WithLp.toLp 2 (coverSel hn h0 hU j a)) ≤
        ↑(dudleyScale j * NNReal.sqrt n)) ∧
    (coverSet hn h0 hU j).ncard =
      (empiricalCoveringNumber (dudleyScale j) U).toNat := by
  unfold coverSet coverSel
  exact Classical.choose_spec
    (Classical.choose_spec (exists_proper_cover hn h0 hU (dudleyScale_pos j)))

/-- The chaining cover at level `ℓ`: the origin at level `0`, the minimal
proper cover at scale `2 ^ -ℓ` above. -/
private noncomputable def levelSet {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (ℓ : ℕ) : Set (Fin n → ℝ) :=
  match ℓ with
  | 0 => {0}
  | j + 1 => coverSet hn h0 hU j

/-- The chaining centre selector at level `ℓ`. -/
private noncomputable def levelSel {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (ℓ : ℕ) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  match ℓ with
  | 0 => fun _ => 0
  | j + 1 => coverSel hn h0 hU j

/-- The Euclidean chaining radius at level `ℓ`. -/
private noncomputable def levelRad {n : ℕ} (ℓ : ℕ) : ℝ :=
  match ℓ with
  | 0 => √↑n
  | j + 1 => ↑(dudleyScale j * NNReal.sqrt n)

private lemma levelSet_zero {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) :
    levelSet hn h0 hU 0 = {0} := rfl

private lemma levelSet_succ {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    levelSet hn h0 hU (j + 1) = coverSet hn h0 hU j := rfl

private lemma levelSel_zero {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (a : Fin n → ℝ) :
    levelSel hn h0 hU 0 a = 0 := rfl

private lemma levelRad_zero {n : ℕ} : levelRad (n := n) 0 = √↑n := rfl

private lemma levelRad_succ {n : ℕ} (j : ℕ) :
    levelRad (n := n) (j + 1) = ↑(dudleyScale j * NNReal.sqrt n) := rfl

private lemma levelSet_subset {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (ℓ : ℕ) :
    levelSet hn h0 hU ℓ ⊆ U := by
  cases ℓ with
  | zero =>
      rw [levelSet_zero]
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact h0
  | succ j =>
      rw [levelSet_succ]
      exact (coverSet_spec hn h0 hU j).1

private lemma levelSet_finite {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (ℓ : ℕ) :
    (levelSet hn h0 hU ℓ).Finite := by
  cases ℓ with
  | zero => rw [levelSet_zero]; exact Set.finite_singleton 0
  | succ j => rw [levelSet_succ]; exact (coverSet_spec hn h0 hU j).2.1

private lemma levelSet_nonempty {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (ℓ : ℕ) :
    (levelSet hn h0 hU ℓ).Nonempty := by
  cases ℓ with
  | zero => rw [levelSet_zero]; exact ⟨0, rfl⟩
  | succ j => rw [levelSet_succ]; exact (coverSet_spec hn h0 hU j).2.2.1

private lemma levelSel_mem {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (ℓ : ℕ) (a : Fin n → ℝ)
    (ha : a ∈ U) :
    levelSel hn h0 hU ℓ a ∈ levelSet hn h0 hU ℓ ∧
    dist (WithLp.toLp 2 a) (WithLp.toLp 2 (levelSel hn h0 hU ℓ a)) ≤
      levelRad (n := n) ℓ := by
  cases ℓ with
  | zero =>
      rw [levelSel_zero]
      refine ⟨?_, ?_⟩
      · simp [levelSet_zero]
      · rw [levelRad_zero]
        have h := dist_toLp_eq_sqrt_sum (n := n) a 0
        rw [h]
        simp only [Pi.zero_apply, sub_zero]
        exact Real.sqrt_le_sqrt (sum_sq_le_card_of_mem_cube (hU a ha))
  | succ j =>
      have h := (coverSet_spec hn h0 hU j).2.2.2.1 a ha
      rw [levelRad_succ]
      have eS : levelSel hn h0 hU (j + 1) = coverSel hn h0 hU j := rfl
      have eV : levelSet hn h0 hU (j + 1) = coverSet hn h0 hU j := rfl
      rw [eS, eV]
      exact h

/-- Chaining scales as reals. -/
private lemma dudleyScale_coe (j : ℕ) :
    ((dudleyScale j : ℝ≥0) : ℝ) = 1 / (2 : ℝ) ^ (j + 1) := by
  unfold dudleyScale
  simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div]

/-- The chaining radius in closed form. -/
private lemma levelRad_eq {n : ℕ} (ℓ : ℕ) :
    levelRad (n := n) ℓ = √↑n / (2 : ℝ) ^ ℓ := by
  cases ℓ with
  | zero => rw [levelRad_zero]; norm_num
  | succ j =>
      rw [levelRad_succ, NNReal.coe_mul, dudleyScale_coe]
      simp only [Real.coe_sqrt, NNReal.coe_natCast]
      ring

private lemma levelRad_nonneg {n : ℕ} (ℓ : ℕ) : 0 ≤ levelRad (n := n) ℓ := by
  rw [levelRad_eq]
  positivity

/-- Adjacent chaining radii sum to three times the finer one. -/
private lemma levelRad_add_self {n : ℕ} (j : ℕ) :
    levelRad (n := n) (j + 1) + levelRad (n := n) j =
      3 * levelRad (n := n) (j + 1) := by
  rw [levelRad_eq, levelRad_eq]
  have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
  rw [h2]
  have hj : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h2j : (2 : ℝ) * (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp
  ring

/-- Cauchy-Schwarz bound on one sign correlation. -/
private lemma signCorr_le_sqrt_mul_aux {n : ℕ} (ε : Fin n → Bool)
    (d : Fin n → ℝ) :
    signCorr ε d ≤ √↑n * √(∑ i, d i ^ 2) := by
  have hsq1 : ∀ i : Fin n,
      MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign
        ℝ ε i ^ 2 = 1 := by
    intro i
    have hnorm :=
      MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.norm_rademacherSign
        (𝕜 := ℝ) ε i
    rw [Real.norm_eq_abs] at hnorm
    rw [← sq_abs, hnorm, one_pow]
  have hsum1 : (∑ i : Fin n,
      MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign
        ℝ ε i ^ 2) = ↑n := by
    simp only [hsq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign
      ℝ ε i)
    (fun i => d i)
  rw [hsum1] at hCS
  exact hCS

private lemma signCorr_zero_aux {n : ℕ} (ε : Fin n → Bool) :
    signCorr ε 0 = 0 := by
  simp [signCorr]

private lemma signCorr_sum_aux {n : ℕ} (ε : Fin n → Bool) (s : Finset ℕ)
    (f : ℕ → (Fin n → ℝ)) :
    signCorr ε (∑ j ∈ s, f j) = ∑ j ∈ s, signCorr ε (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [signCorr_zero_aux ε]
  | insert a s hmem ih =>
      rw [Finset.sum_insert hmem, Finset.sum_insert hmem, signCorr_add, ih]

/-- Squared-sum bound for a difference of vectors from centre distances. -/
private lemma sum_sq_sub_le {n : ℕ} {x y z : Fin n → ℝ} {r₁ r₀ : ℝ}
    (h1 : dist (WithLp.toLp 2 x) (WithLp.toLp 2 z) ≤ r₁)
    (h0 : dist (WithLp.toLp 2 z) (WithLp.toLp 2 y) ≤ r₀) :
    ∑ i, (x i - y i) ^ 2 ≤ (r₁ + r₀) ^ 2 := by
  have htri : dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≤ r₁ + r₀ :=
    (dist_triangle _ _ _).trans (add_le_add h1 h0)
  exact sum_sq_le_of_dist_le htri

/-- The `j`-th increment class: differences of consecutive chaining centres. -/
private noncomputable def incrSet {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) : Set (Fin n → ℝ) :=
  (fun a => levelSel hn h0 hU (j + 1) a - levelSel hn h0 hU j a) '' U

/-- The tail class at truncation `N`: residuals against the finest centres. -/
private noncomputable def tailSet {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (N : ℕ) : Set (Fin n → ℝ) :=
  (fun a => a - levelSel hn h0 hU (N - 1) a) '' U

private lemma incrSet_image_eq {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    (fun a => levelSel hn h0 hU (j + 1) a - levelSel hn h0 hU j a) '' U =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 - p.2) ''
        ((fun a => (levelSel hn h0 hU (j + 1) a,
          levelSel hn h0 hU j a)) '' U) := by
  ext d
  simp only [Set.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(levelSel hn h0 hU (j + 1) a, levelSel hn h0 hU j a),
      ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

private lemma incrSet_pair_mem {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    (fun a => (levelSel hn h0 hU (j + 1) a, levelSel hn h0 hU j a)) '' U ⊆
      levelSet hn h0 hU (j + 1) ×ˢ levelSet hn h0 hU j := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨(levelSel_mem hn h0 hU (j + 1) a ha).1,
    (levelSel_mem hn h0 hU j a ha).1⟩

private lemma incrSet_finite {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    (incrSet hn h0 hU j).Finite := by
  have hfin : (levelSet hn h0 hU (j + 1) ×ˢ levelSet hn h0 hU j).Finite :=
    Set.Finite.prod (levelSet_finite hn h0 hU (j + 1))
      (levelSet_finite hn h0 hU j)
  have hmid : ((fun a => (levelSel hn h0 hU (j + 1) a,
      levelSel hn h0 hU j a)) '' U).Finite :=
    hfin.subset (incrSet_pair_mem hn h0 hU j)
  unfold incrSet
  rw [incrSet_image_eq]
  exact hmid.image _

private lemma incrSet_ncard_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    (incrSet hn h0 hU j).ncard ≤
      (levelSet hn h0 hU (j + 1)).ncard * (levelSet hn h0 hU j).ncard := by
  have hfin : (levelSet hn h0 hU (j + 1) ×ˢ levelSet hn h0 hU j).Finite :=
    Set.Finite.prod (levelSet_finite hn h0 hU (j + 1))
      (levelSet_finite hn h0 hU j)
  unfold incrSet
  rw [incrSet_image_eq]
  calc ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 - p.2) ''
        ((fun a => (levelSel hn h0 hU (j + 1) a,
          levelSel hn h0 hU j a)) '' U)).ncard
      ≤ ((fun a => (levelSel hn h0 hU (j + 1) a,
          levelSel hn h0 hU j a)) '' U).ncard :=
        Set.ncard_image_le (hfin.subset (incrSet_pair_mem hn h0 hU j))
    _ ≤ (levelSet hn h0 hU (j + 1) ×ˢ levelSet hn h0 hU j).ncard :=
        Set.ncard_le_ncard (incrSet_pair_mem hn h0 hU j) hfin
    _ = (levelSet hn h0 hU (j + 1)).ncard * (levelSet hn h0 hU j).ncard :=
        Set.ncard_prod

/-- Chaining scales are antitone in the index. -/
private lemma dudleyScale_anti {k : ℕ} : dudleyScale (k + 1) ≤ dudleyScale k := by
  have h2k1 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ (k + 1) := by positivity
  have h2k2 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ (k + 1 + 1) := by positivity
  unfold dudleyScale
  rw [inv_le_inv₀ h2k2 h2k1]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Level cardinalities grow with the level. -/
private lemma levelSet_ncard_mono {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    (levelSet hn h0 hU j).ncard ≤ (levelSet hn h0 hU (j + 1)).ncard := by
  cases j with
  | zero =>
      rw [levelSet_zero]
      simp only [Set.ncard_singleton]
      have hne := levelSet_nonempty hn h0 hU 1
      have hfin := levelSet_finite hn h0 hU 1
      have hpos := (Set.ncard_pos hfin).mpr hne
      exact hpos
  | succ k =>
      rw [levelSet_succ, levelSet_succ,
        (coverSet_spec hn h0 hU k).2.2.2.2,
        (coverSet_spec hn h0 hU (k + 1)).2.2.2.2]
      have hN : empiricalCoveringNumber (dudleyScale k) U ≤
          empiricalCoveringNumber (dudleyScale (k + 1)) U := by
        unfold empiricalCoveringNumber
        apply Metric.coveringNumber_anti
        gcongr
        exact dudleyScale_anti
      exact ENat.toNat_le_toNat hN (empiricalCoveringNumber_ne_top_of_mem_cube hn
        hU (dudleyScale_pos (k + 1)))

/-- Norm bound for increment vectors. -/
private lemma incrSet_norm_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) (d : Fin n → ℝ)
    (hd : d ∈ incrSet hn h0 hU j) :
    ∑ i, d i ^ 2 ≤ (3 * levelRad (n := n) (j + 1)) ^ 2 := by
  obtain ⟨a, ha, rfl⟩ := hd
  simp only [Pi.sub_apply]
  have m1 := (levelSel_mem hn h0 hU (j + 1) a ha).2
  have m0 := (levelSel_mem hn h0 hU j a ha).2
  have h1 : dist (WithLp.toLp 2 (levelSel hn h0 hU (j + 1) a))
      (WithLp.toLp 2 a) ≤ levelRad (n := n) (j + 1) := by
    rw [dist_comm]
    exact m1
  have h := sum_sq_sub_le h1 m0
  rwa [levelRad_add_self] at h

/-- Norm bound for tail vectors. -/
private lemma tailSet_norm_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (N : ℕ) (d : Fin n → ℝ)
    (hd : d ∈ tailSet hn h0 hU N) :
    ∑ i, d i ^ 2 ≤ (levelRad (n := n) (N - 1)) ^ 2 := by
  obtain ⟨a, ha, rfl⟩ := hd
  simp only [Pi.sub_apply]
  have m := (levelSel_mem hn h0 hU (N - 1) a ha).2
  exact sum_sq_le_of_dist_le m

/-- Sign-correlation bound for increment vectors. -/
private lemma incrSet_signCorr_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) (ε : Fin n → Bool)
    (d : Fin n → ℝ) (hd : d ∈ incrSet hn h0 hU j) :
    signCorr ε d ≤ √↑n * (3 * levelRad (n := n) (j + 1)) := by
  have hnorm := incrSet_norm_le hn h0 hU j d hd
  have hr : (0 : ℝ) ≤ 3 * levelRad (n := n) (j + 1) :=
    mul_nonneg (by norm_num) (levelRad_nonneg _)
  have h1 : √(∑ i, d i ^ 2) ≤ 3 * levelRad (n := n) (j + 1) := by
    have h2 : √(∑ i, d i ^ 2) ≤ √((3 * levelRad (n := n) (j + 1)) ^ 2) :=
      Real.sqrt_le_sqrt hnorm
    rwa [Real.sqrt_sq hr] at h2
  calc signCorr ε d ≤ √↑n * √(∑ i, d i ^ 2) :=
        signCorr_le_sqrt_mul_aux ε d
    _ ≤ √↑n * (3 * levelRad (n := n) (j + 1)) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

/-- Sign-correlation bound for tail vectors. -/
private lemma tailSet_signCorr_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (N : ℕ) (ε : Fin n → Bool)
    (d : Fin n → ℝ) (hd : d ∈ tailSet hn h0 hU N) :
    signCorr ε d ≤ √↑n * levelRad (n := n) (N - 1) := by
  have hnorm := tailSet_norm_le hn h0 hU N d hd
  have h1 : √(∑ i, d i ^ 2) ≤ levelRad (n := n) (N - 1) := by
    have h2 : √(∑ i, d i ^ 2) ≤ √((levelRad (n := n) (N - 1)) ^ 2) :=
      Real.sqrt_le_sqrt hnorm
    rwa [Real.sqrt_sq (levelRad_nonneg _)] at h2
  calc signCorr ε d ≤ √↑n * √(∑ i, d i ^ 2) :=
        signCorr_le_sqrt_mul_aux ε d
    _ ≤ √↑n * levelRad (n := n) (N - 1) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

/-- Massart bound on one increment class, in chaining-term form. -/
private lemma incrSet_rademacher_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (j : ℕ) :
    rademacherComplexity (incrSet hn h0 hU j) ≤
      (6 / √↑n) * (((dudleyScale j : ℝ≥0) : ℝ) *
        √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))) := by
  have hnR : (0 : ℝ) < ↑n := by
    have h0n : 0 < n := by omega
    exact_mod_cast h0n
  have hWfin := incrSet_finite hn h0 hU j
  have hWne : (incrSet hn h0 hU j).Nonempty := ⟨_, 0, h0, rfl⟩
  have hr : (0 : ℝ) ≤ 3 * levelRad (n := n) (j + 1) :=
    mul_nonneg (by norm_num) (levelRad_nonneg _)
  have hM := rademacherComplexity_le_of_finite hWfin hWne hr
    (fun d hd => incrSet_norm_le hn h0 hU j d hd)
  set K : ℕ := (levelSet hn h0 hU (j + 1)).ncard with hK
  have hKcard : K = (empiricalCoveringNumber (dudleyScale j) U).toNat := by
    rw [hK, levelSet_succ]
    exact (coverSet_spec hn h0 hU j).2.2.2.2
  have hK1 : 1 ≤ K := by
    have hne := levelSet_nonempty hn h0 hU (j + 1)
    have hfin := levelSet_finite hn h0 hU (j + 1)
    have hpos := (Set.ncard_pos hfin).mpr hne
    omega
  have hWcard : (incrSet hn h0 hU j).ncard ≤ K * K := by
    calc (incrSet hn h0 hU j).ncard
        ≤ (levelSet hn h0 hU (j + 1)).ncard * (levelSet hn h0 hU j).ncard :=
          incrSet_ncard_le hn h0 hU j
      _ ≤ (levelSet hn h0 hU (j + 1)).ncard *
          (levelSet hn h0 hU (j + 1)).ncard := by
          have hmono := levelSet_ncard_mono hn h0 hU j
          gcongr
      _ = K * K := by rw [hK]
  have hWpos : (0 : ℝ) < (((incrSet hn h0 hU j).ncard : ℕ) : ℝ) := by
    have hpos := (Set.ncard_pos hWfin).mpr hWne
    exact_mod_cast hpos
  have hlog : Real.log (((incrSet hn h0 hU j).ncard : ℕ) : ℝ) ≤
      2 * Real.log (K : ℝ) := by
    have hle : (((incrSet hn h0 hU j).ncard : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
      calc (((incrSet hn h0 hU j).ncard : ℕ) : ℝ) ≤ (((K * K : ℕ)) : ℝ) := by
            exact_mod_cast hWcard
        _ = (K : ℝ) ^ 2 := by push_cast; ring
    have h := Real.log_le_log hWpos hle
    rw [Real.log_pow] at h
    simpa using h
  have hlogK : (0 : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hK1)
  have hsqrt : √(2 * Real.log (((incrSet hn h0 hU j).ncard : ℕ) : ℝ)) ≤
      2 * √(Real.log (K : ℝ)) := by
    have h2 : (2 : ℝ) * Real.log (((incrSet hn h0 hU j).ncard : ℕ) : ℝ) ≤
        4 * Real.log (K : ℝ) := by linarith [hlog]
    calc √(2 * Real.log (((incrSet hn h0 hU j).ncard : ℕ) : ℝ))
        ≤ √(4 * Real.log (K : ℝ)) := Real.sqrt_le_sqrt h2
      _ = 2 * √(Real.log (K : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          congr 1
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hscalar : (3 * levelRad (n := n) (j + 1)) * 2 / (↑n : ℝ) =
      (6 / √↑n) * ((dudleyScale j : ℝ≥0) : ℝ) := by
    have hsq' : (↑n : ℝ) = √↑n * √↑n :=
      (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    rw [levelRad_eq, dudleyScale_coe, hsq']
    have hne : √↑n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
    have h2j : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    have hSqNe : √↑n * √↑n ≠ 0 := mul_ne_zero hne hne
    field_simp
    rw [Real.sq_sqrt (sq_nonneg (√↑n))]
    ring
  have hmono2 : (3 * levelRad (n := n) (j + 1)) *
      √(2 * Real.log (((incrSet hn h0 hU j).ncard : ℕ) : ℝ)) / (↑n : ℝ) ≤
      (3 * levelRad (n := n) (j + 1)) * (2 * √(Real.log (K : ℝ))) / (↑n : ℝ) := by
    gcongr
  rw [hKcard] at hsqrt hmono2
  calc rademacherComplexity (incrSet hn h0 hU j)
      ≤ (3 * levelRad (n := n) (j + 1)) *
          √(2 * Real.log (((incrSet hn h0 hU j).ncard : ℕ) : ℝ)) / ↑n := hM
    _ ≤ (3 * levelRad (n := n) (j + 1)) *
          (2 * √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))) /
          ↑n := hmono2
    _ = ((3 * levelRad (n := n) (j + 1)) * 2 / ↑n) *
          √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat)) := by
        ring
    _ = (6 / √↑n) * (((dudleyScale j : ℝ≥0) : ℝ) *
          √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))) := by
        rw [hscalar]
        ring

/-- The chaining tail value. -/
private lemma tailRad_eq {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (↑n)⁻¹ * (√↑n * levelRad (n := n) (N - 1)) = 2 / (2 : ℝ) ^ N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [levelRad_eq]
  simp only [Nat.add_sub_cancel]
  have hnR : (0 : ℝ) < ↑n := by
    have h0n : 0 < n := by omega
    exact_mod_cast h0n
  have hsq' : (↑n : ℝ) = √↑n * √↑n :=
    (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hpow : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := pow_succ' 2 M
  rw [hsq', hpow]
  have hne : √↑n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
  have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hSqNe : √↑n * √↑n ≠ 0 := mul_ne_zero hne hne
  have h2Mp : (2 : ℝ) * (2 : ℝ) ^ M ≠ 0 := by positivity
  field_simp
  exact Real.sq_sqrt (sq_nonneg _)

/-- The tail class has complexity at most the chaining tail. -/
private lemma tailSet_rademacher_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (h0 : 0 ∈ U) (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    rademacherComplexity (tailSet hn h0 hU N) ≤ 2 / (2 : ℝ) ^ N := by
  have hsup : ∀ ε : Fin n → Bool, supCorr (tailSet hn h0 hU N) ε ≤
      √↑n * levelRad (n := n) (N - 1) := by
    intro ε
    have hne : (tailSet hn h0 hU N).Nonempty := ⟨_, 0, h0, rfl⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨d, hd, rfl⟩
    exact tailSet_signCorr_le hn h0 hU N ε d hd
  have hsum : ∑ ε, supCorr (tailSet hn h0 hU N) ε ≤
      (2 : ℝ) ^ n * (√↑n * levelRad (n := n) (N - 1)) := by
    calc ∑ ε, supCorr (tailSet hn h0 hU N) ε
        ≤ ∑ _ε : Fin n → Bool, (√↑n * levelRad (n := n) (N - 1)) :=
          Finset.sum_le_sum (fun ε _ => hsup ε)
      _ = (2 : ℝ) ^ n * (√↑n * levelRad (n := n) (N - 1)) := by
          rw [Finset.sum_const, Finset.card_univ,
            MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.card_sign_vectors,
            nsmul_eq_mul]
          norm_cast
  unfold rademacherComplexity
  have hc : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hninv : (0 : ℝ) ≤ (↑n)⁻¹ := by positivity
  have h2 : ((2 : ℝ) ^ n)⁻¹ * (∑ ε, supCorr (tailSet hn h0 hU N) ε) ≤
      √↑n * levelRad (n := n) (N - 1) := by
    have h := mul_le_mul_of_nonneg_left hsum hc
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0),
      one_mul] at h
  have h3 : (↑n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
      (∑ ε, supCorr (tailSet hn h0 hU N) ε)) ≤
      (↑n)⁻¹ * (√↑n * levelRad (n := n) (N - 1)) :=
    mul_le_mul_of_nonneg_left h2 hninv
  refine h3.trans ?_
  rw [tailRad_eq hn hN]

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
  have hUne : U.Nonempty := ⟨0, h0⟩
  have hper : ∀ ε : Fin n → Bool, supCorr U ε ≤
      supCorr (tailSet hn h0 hU N) ε +
        ∑ j ∈ Finset.range (N - 1), supCorr (incrSet hn h0 hU j) ε := by
    intro ε
    have hbdT : BddAbove (signCorr ε '' tailSet hn h0 hU N) := by
      refine ⟨√↑n * levelRad (n := n) (N - 1), ?_⟩
      intro x hx
      obtain ⟨d, hd, rfl⟩ := hx
      exact tailSet_signCorr_le hn h0 hU N ε d hd
    have hbdW : ∀ j, BddAbove (signCorr ε '' incrSet hn h0 hU j) := by
      intro j
      refine ⟨√↑n * (3 * levelRad (n := n) (j + 1)), ?_⟩
      intro x hx
      obtain ⟨d, hd, rfl⟩ := hx
      exact incrSet_signCorr_le hn h0 hU j ε d hd
    refine csSup_le (hUne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hts : (∑ j ∈ Finset.range (N - 1),
          (levelSel hn h0 hU (j + 1) a - levelSel hn h0 hU j a)) =
          levelSel hn h0 hU (N - 1) a - levelSel hn h0 hU 0 a :=
        Finset.sum_range_sub (fun j => levelSel hn h0 hU j a) (N - 1)
    have hvec : a = (a - levelSel hn h0 hU (N - 1) a) +
        (∑ j ∈ Finset.range (N - 1),
          (levelSel hn h0 hU (j + 1) a - levelSel hn h0 hU j a)) +
        levelSel hn h0 hU 0 a := by
      rw [hts]
      abel
    have hsig : signCorr ε a = signCorr ε (a - levelSel hn h0 hU (N - 1) a) +
        (∑ j ∈ Finset.range (N - 1),
          signCorr ε (levelSel hn h0 hU (j + 1) a - levelSel hn h0 hU j a)) +
        signCorr ε (levelSel hn h0 hU 0 a) := by
      conv_lhs => rw [hvec]
      rw [signCorr_add, signCorr_add, signCorr_sum_aux]
    rw [hsig]
    have h0sel : signCorr ε (levelSel hn h0 hU 0 a) = 0 := by
      rw [levelSel_zero]
      exact signCorr_zero_aux ε
    rw [h0sel, add_zero]
    have hT : signCorr ε (a - levelSel hn h0 hU (N - 1) a) ≤
        supCorr (tailSet hn h0 hU N) ε := by
      apply le_csSup hbdT
      exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hW : ∀ j ∈ Finset.range (N - 1),
        signCorr ε (levelSel hn h0 hU (j + 1) a - levelSel hn h0 hU j a) ≤
        supCorr (incrSet hn h0 hU j) ε := by
      intro j _
      apply le_csSup (hbdW j)
      exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact add_le_add hT (Finset.sum_le_sum hW)
  have hsum : ∑ ε, supCorr U ε ≤
      ∑ ε, supCorr (tailSet hn h0 hU N) ε +
        ∑ j ∈ Finset.range (N - 1), ∑ ε, supCorr (incrSet hn h0 hU j) ε := by
    have hle := Finset.sum_le_sum (fun ε (_ : ε ∈ Finset.univ) => hper ε)
    rw [Finset.sum_add_distrib] at hle
    have hcomm : (∑ ε, ∑ j ∈ Finset.range (N - 1),
        supCorr (incrSet hn h0 hU j) ε) =
        ∑ j ∈ Finset.range (N - 1), ∑ ε, supCorr (incrSet hn h0 hU j) ε :=
      Finset.sum_comm
    rwa [hcomm] at hle
  unfold rademacherComplexity dudleyDiscreteRHS
  have hc : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hninv : (0 : ℝ) ≤ (↑n)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum hc) hninv
  have hexpand : (↑n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
      ((∑ ε, supCorr (tailSet hn h0 hU N) ε) +
        ∑ j ∈ Finset.range (N - 1), ∑ ε, supCorr (incrSet hn h0 hU j) ε)) =
      rademacherComplexity (tailSet hn h0 hU N) +
        ∑ j ∈ Finset.range (N - 1),
          rademacherComplexity (incrSet hn h0 hU j) := by
    have e1 : ∀ (A : ℝ) (B : ℕ → ℝ),
        ((2 : ℝ) ^ n)⁻¹ * (A + ∑ j ∈ Finset.range (N - 1), B j) =
          ((2 : ℝ) ^ n)⁻¹ * A +
            ∑ j ∈ Finset.range (N - 1), ((2 : ℝ) ^ n)⁻¹ * B j := by
      intro A B
      rw [mul_add, Finset.mul_sum]
    have e2 : ∀ (X : ℝ) (Y : ℕ → ℝ),
        (↑n)⁻¹ * (X + ∑ j ∈ Finset.range (N - 1), Y j) =
          (↑n)⁻¹ * X + ∑ j ∈ Finset.range (N - 1), (↑n)⁻¹ * Y j := by
      intro X Y
      rw [mul_add, Finset.mul_sum]
    unfold rademacherComplexity
    rw [e1, e2]
  rw [hexpand] at hmul
  refine hmul.trans ?_
  have hT := tailSet_rademacher_le hn h0 hU N hN
  have hW : ∀ j ∈ Finset.range (N - 1),
      rademacherComplexity (incrSet hn h0 hU j) ≤
      (6 / √↑n) * (((dudleyScale j : ℝ≥0) : ℝ) *
        √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))) :=
    fun j _ => incrSet_rademacher_le hn h0 hU j
  have hWsum := Finset.sum_le_sum hW
  have hfactor : (∑ j ∈ Finset.range (N - 1),
      (6 / √↑n) * (((dudleyScale j : ℝ≥0) : ℝ) *
        √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat)))) =
      (6 / √↑n) * ∑ j ∈ Finset.range (N - 1),
        (((dudleyScale j : ℝ≥0) : ℝ) *
          √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))) :=
    (Finset.mul_sum ..).symm
  rw [hfactor] at hWsum
  exact add_le_add hT hWsum

/-- Real log is monotone on naturals. -/
private lemma log_nat_mono {x y : ℕ} (h : x ≤ y) :
    Real.log (x : ℝ) ≤ Real.log (y : ℝ) := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · simp only [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos y with rfl | hpos'
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hpos')
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h)

/-- The entropy integrand as a function of the radius. -/
private noncomputable def entropyIntegrand {n : ℕ} (U : Set (Fin n → ℝ))
    (β : ℝ) : ℝ :=
  √(Real.log ((empiricalCoveringNumber β.toNNReal U).toNat))

/-- The integrand is antitone on positive radii. -/
private lemma entropy_antitoneOn {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    entropyIntegrand U y ≤ entropyIntegrand U x := by
  unfold entropyIntegrand
  have hxnn : x.toNNReal ≤ y.toNNReal := Real.toNNReal_mono hxy
  have hN : empiricalCoveringNumber y.toNNReal U ≤
      empiricalCoveringNumber x.toNNReal U := by
    unfold empiricalCoveringNumber
    apply Metric.coveringNumber_anti
    gcongr
  have hfin : empiricalCoveringNumber x.toNNReal U ≠ ⊤ :=
    empiricalCoveringNumber_ne_top_of_mem_cube hn hU
      (Real.toNNReal_pos.mpr hx)
  have hle : (empiricalCoveringNumber y.toNNReal U).toNat ≤
      (empiricalCoveringNumber x.toNNReal U).toNat :=
    ENat.toNat_le_toNat hN hfin
  exact Real.sqrt_le_sqrt (log_nat_mono hle)

/-- Dyadic radius `2 ^ -(t + 1)` via the chaining scale. -/
private noncomputable def dyadic (t : ℕ) : ℝ := ((dudleyScale t : ℝ≥0) : ℝ)

private lemma dyadic_eq (t : ℕ) : dyadic t = 1 / (2 : ℝ) ^ (t + 1) :=
  dudleyScale_coe t

private lemma dyadic_pos (t : ℕ) : 0 < dyadic t := by
  rw [dyadic_eq]
  positivity

private lemma dudleyScale_mono {m k : ℕ} (h : m ≤ k) :
    dudleyScale k ≤ dudleyScale m :=
  antitone_nat_of_succ_le (fun _ => dudleyScale_anti) h

private lemma dyadic_mono {m k : ℕ} (h : m ≤ k) : dyadic k ≤ dyadic m := by
  unfold dyadic
  exact_mod_cast dudleyScale_mono h

private lemma dyadic_sub (t : ℕ) :
    dyadic t - dyadic (t + 1) = dyadic (t + 1) := by
  rw [dyadic_eq, dyadic_eq]
  have h2 : (2 : ℝ) ^ (t + 1 + 1) = 2 * (2 : ℝ) ^ (t + 1) :=
    pow_succ' 2 (t + 1)
  rw [h2]
  have hP : (2 : ℝ) ^ (t + 1) ≠ 0 := by positivity
  have h2P : (2 : ℝ) * (2 : ℝ) ^ (t + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma dyadic_halve (t : ℕ) : dyadic (t + 1) = dyadic t / 2 := by
  have h := dyadic_sub t
  linarith

private lemma dyadic_zero : dyadic 0 = 1 / 2 := by
  rw [dyadic_eq]
  norm_num

private lemma dyadic_toNNReal (t : ℕ) :
    (dyadic t).toNNReal = dudleyScale t := by
  unfold dyadic
  exact Real.toNNReal_coe

/-- Global antitone majorant agreeing with the integrand above the cutoff. -/
private noncomputable def entropyMajorant {n : ℕ} (U : Set (Fin n → ℝ))
    (a : ℝ) (β : ℝ) : ℝ :=
  entropyIntegrand U (max β a)

private lemma entropyMajorant_antitone {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ}
    (ha0 : 0 < a) :
    Antitone (entropyMajorant U a) := by
  intro x y hxy
  unfold entropyMajorant
  refine entropy_antitoneOn hn hU ?_ ?_
  · exact lt_max_iff.mpr (Or.inr ha0)
  · gcongr

private lemma entropyMajorant_measurable {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ}
    (ha0 : 0 < a) :
    Measurable (entropyMajorant U a) :=
  (entropyMajorant_antitone hn hU ha0).measurable

private lemma entropyMajorant_nonneg {n : ℕ} (U : Set (Fin n → ℝ)) (a : ℝ)
    (β : ℝ) : 0 ≤ entropyMajorant U a β := by
  unfold entropyMajorant entropyIntegrand
  exact Real.sqrt_nonneg _

private lemma entropyMajorant_le_self {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ}
    (ha0 : 0 < a) (β : ℝ) :
    entropyMajorant U a β ≤ entropyMajorant U a 0 := by
  unfold entropyMajorant
  by_cases hβ : β ≤ 0
  · have e1 : max β a = a := max_eq_right (hβ.trans ha0.le)
    have e2 : max (0 : ℝ) a = a := max_eq_right ha0.le
    rw [e1, e2]
  · have e2 : max (0 : ℝ) a = a := max_eq_right ha0.le
    rw [e2]
    exact entropy_antitoneOn hn hU ha0 (le_max_right β a)

private lemma entropy_eqOn {n : ℕ} (U : Set (Fin n → ℝ)) {a : ℝ} :
    Set.EqOn (entropyIntegrand U) (entropyMajorant U a)
      (Set.Ioc a (1 / 2)) := by
  intro β hβ
  unfold entropyMajorant
  have hmax : max β a = β := max_eq_left (le_of_lt hβ.1)
  rw [hmax]

private lemma integrableOn_entropyMajorant {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ}
    (ha0 : 0 < a) {s : Set ℝ} (hs : MeasureTheory.volume s < ⊤) :
    MeasureTheory.IntegrableOn (entropyMajorant U a) s
      MeasureTheory.volume := by
  refine MeasureTheory.IntegrableOn.of_bound hs ?_ (entropyMajorant U a 0) ?_
  · exact (entropyMajorant_measurable hn hU ha0).aestronglyMeasurable.restrict
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (entropyMajorant_nonneg U a x)]
    exact entropyMajorant_le_self hn hU ha0 x

private lemma volume_Ioc_ne_top {l r : ℝ} :
    MeasureTheory.volume (Set.Ioc l r) ≠ ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private lemma volume_Ioc_lt_top {l r : ℝ} :
    MeasureTheory.volume (Set.Ioc l r) < ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- Dyadic additivity of the majorant integral. -/
private lemma entropyMajorant_dyadic_sum {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ}
    (ha0 : 0 < a) (m : ℕ) :
    ∫ β in Set.Ioc (dyadic m) (dyadic 0), entropyMajorant U a β =
      ∑ j ∈ Finset.range m,
        ∫ β in Set.Ioc (dyadic (j + 1)) (dyadic j),
          entropyMajorant U a β := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hle1 : dyadic (m + 1) ≤ dyadic m := dyadic_mono (by omega)
      have hle2 : dyadic m ≤ dyadic 0 := dyadic_mono (by omega)
      have hunion : Set.Ioc (dyadic (m + 1)) (dyadic m) ∪
          Set.Ioc (dyadic m) (dyadic 0) =
          Set.Ioc (dyadic (m + 1)) (dyadic 0) :=
        Set.Ioc_union_Ioc_eq_Ioc hle1 hle2
      have hdisj : Disjoint (Set.Ioc (dyadic (m + 1)) (dyadic m))
          (Set.Ioc (dyadic m) (dyadic 0)) := by
        rw [Set.disjoint_left]
        rintro β ⟨h1, h2⟩ ⟨h3, h4⟩
        exact absurd (h2.trans_lt h3) (lt_irrefl _)
      have hint1 := integrableOn_entropyMajorant hn hU ha0
        (s := Set.Ioc (dyadic (m + 1)) (dyadic m)) volume_Ioc_lt_top
      have hint2 := integrableOn_entropyMajorant hn hU ha0
        (s := Set.Ioc (dyadic m) (dyadic 0)) volume_Ioc_lt_top
      rw [← hunion,
        MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
        ih, Finset.sum_range_succ]
      exact add_comm _ _

/-- Dyadic-to-integral comparison in normalized form. Let `n ≥ 1` and let `U`
be a set of sample-value vectors with `U ⊆ [-1, 1] ^ n`, with no origin
hypothesis. For every cutoff `0 < a ≤ 1 / 2` there is an integer `N ≥ 1` with
`dudleyDiscreteRHS N n U ≤ dudleyIntegralRHS a n U`: the normalized discrete
chaining bound is at most the normalized integral bound. -/
theorem dudley_comparison {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ dudleyDiscreteRHS N n U ≤ dudleyIntegralRHS a n U := by
  have ha2 : (2 : ℝ) ≤ 1 / a := by
    have h1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    have h := one_div_le_one_div_of_le ha0 ha1
    rw [h1] at h
    exact h
  set t : ℕ := ⌊1 / a⌋₊ with ht
  have ht2 : 2 ≤ t := by
    have ha2' : ((2 : ℕ) : ℝ) ≤ 1 / a := by exact_mod_cast ha2
    exact Nat.le_floor ha2'
  have ht0 : t ≠ 0 := by omega
  have hlog1 : 1 ≤ Nat.log 2 t := by
    have h2t : (2 : ℕ) ^ 1 ≤ t := by simpa using ht2
    exact Nat.le_log_of_pow_le (by norm_num) h2t
  have hpow_le : (2 : ℕ) ^ (Nat.log 2 t) ≤ t := Nat.pow_log_le_self 2 ht0
  have hlt : t < (2 : ℕ) ^ ((Nat.log 2 t).succ) :=
    Nat.lt_pow_succ_log_self (by norm_num) t
  have hfloor_le : (t : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hlt_floor : 1 / a < (t : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  have hcond_i : a ≤ 1 / (2 : ℝ) ^ (Nat.log 2 t) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 t) ≤ 1 / a := by
      calc (2 : ℝ) ^ (Nat.log 2 t) ≤ (t : ℝ) := by exact_mod_cast hpow_le
        _ ≤ 1 / a := hfloor_le
    have hP : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 t) := by positivity
    rw [le_div_iff₀ hP]
    have hane : a ≠ 0 := ne_of_gt ha0
    calc a * (2 : ℝ) ^ (Nat.log 2 t) ≤ a * (1 / a) :=
          mul_le_mul_of_nonneg_left h1 ha0.le
      _ = 1 := mul_one_div_cancel hane
  have hcond_ii : 1 / (2 : ℝ) ^ ((Nat.log 2 t) + 1) ≤ a := by
    have hnat : t + 1 ≤ (2 : ℕ) ^ ((Nat.log 2 t) + 1) := by
      have h := Nat.succ_le_of_lt hlt
      rwa [Nat.succ_eq_add_one] at h
    have h1 : (t : ℝ) + 1 ≤ (2 : ℝ) ^ ((Nat.log 2 t) + 1) := by
      exact_mod_cast hnat
    have h2 : 1 / a < (2 : ℝ) ^ ((Nat.log 2 t) + 1) :=
      lt_of_lt_of_le hlt_floor h1
    have hPa : (0 : ℝ) < 1 / a := by positivity
    have h3 : 1 / (2 : ℝ) ^ ((Nat.log 2 t) + 1) < a := by
      have h := one_div_lt_one_div_of_lt hPa h2
      rwa [one_div_one_div] at h
    exact le_of_lt h3
  obtain ⟨M, hM⟩ : ∃ M, Nat.log 2 t = M + 1 := ⟨Nat.log 2 t - 1, by omega⟩
  rw [hM] at hcond_i hcond_ii hlog1
  refine ⟨M + 1, by omega, ?_⟩
  have ha_le : a ≤ dyadic M := by
    rw [dyadic_eq]
    exact hcond_i
  have htail : 2 / (2 : ℝ) ^ (M + 1) ≤ 4 * a := by
    have hP : (0 : ℝ) < (2 : ℝ) ^ (M + 1) := by positivity
    have hPne : (2 : ℝ) ^ (M + 1) ≠ 0 := ne_of_gt hP
    have h2Pne : (2 : ℝ) * (2 : ℝ) ^ (M + 1) ≠ 0 := by positivity
    have hPN : (2 : ℝ) ^ (M + 1 + 1) = 2 * (2 : ℝ) ^ (M + 1) :=
      pow_succ' 2 (M + 1)
    have hii : 1 / (2 * (2 : ℝ) ^ (M + 1)) ≤ a := by
      rw [← hPN]
      exact hcond_ii
    calc (2 : ℝ) / (2 : ℝ) ^ (M + 1) = 4 * (1 / (2 * (2 : ℝ) ^ (M + 1))) := by
            field_simp
            ring
      _ ≤ 4 * a := mul_le_mul_of_nonneg_left hii (by norm_num)
  have hpiece : ∀ j ∈ Finset.range M,
      ((dudleyScale j : ℝ≥0) : ℝ) *
          √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))
        ≤ 2 * ∫ β in Set.Ioc (dyadic (j + 1)) (dyadic j),
            entropyMajorant U a β := by
    intro j hj
    have hjM : j ≤ M := Nat.le_of_lt (Finset.mem_range.mp hj)
    have e1 : ((dudleyScale j : ℝ≥0) : ℝ) = dyadic j := rfl
    have e2 : √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))
        = entropyIntegrand U (dyadic j) := by
      unfold entropyIntegrand
      rw [dyadic_toNNReal]
    have e3 : dyadic j = 2 * (dyadic j - dyadic (j + 1)) := by
      have hsub := dyadic_sub j
      have hhalve := dyadic_halve j
      linarith
    rw [e1, e2]
    nth_rewrite 1 [e3]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    have hle_j : dyadic (j + 1) ≤ dyadic j := dyadic_mono (by omega)
    have hconst : (dyadic j - dyadic (j + 1)) * entropyIntegrand U (dyadic j)
        = ∫ β in Set.Ioc (dyadic (j + 1)) (dyadic j),
            entropyIntegrand U (dyadic j) := by
      rw [MeasureTheory.setIntegral_const,
        Real.volume_real_Ioc_of_le hle_j, smul_eq_mul]
    rw [hconst]
    refine MeasureTheory.setIntegral_mono_on ?hf ?hg measurableSet_Ioc ?h
    · have hvol : MeasureTheory.volume (Set.Ioc (dyadic (j + 1)) (dyadic j)) ≠ ⊤ :=
        volume_Ioc_ne_top
      exact MeasureTheory.integrableOn_const hvol
    · exact integrableOn_entropyMajorant hn hU ha0
        (s := Set.Ioc (dyadic (j + 1)) (dyadic j)) volume_Ioc_lt_top
    · intro β hβ
      change entropyIntegrand U (dyadic j) ≤ entropyMajorant U a β
      unfold entropyMajorant
      refine entropy_antitoneOn hn hU ?_ ?_
      · exact lt_max_iff.mpr (Or.inr ha0)
      · rw [max_le_iff]
        constructor
        · exact hβ.2
        · calc a ≤ dyadic M := ha_le
            _ ≤ dyadic j := dyadic_mono hjM
  have hsum_le : (∑ j ∈ Finset.range M,
        ((dudleyScale j : ℝ≥0) : ℝ) *
          √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat)))
      ≤ 2 * ∫ β in Set.Ioc a (1 / 2), entropyMajorant U a β := by
    have h1 : (∑ j ∈ Finset.range M,
          ((dudleyScale j : ℝ≥0) : ℝ) *
            √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat)))
        ≤ ∑ j ∈ Finset.range M,
            (2 * ∫ β in Set.Ioc (dyadic (j + 1)) (dyadic j),
              entropyMajorant U a β) :=
      Finset.sum_le_sum hpiece
    have h2 : (∑ j ∈ Finset.range M,
          (2 * ∫ β in Set.Ioc (dyadic (j + 1)) (dyadic j),
            entropyMajorant U a β))
        = 2 * ∫ β in Set.Ioc (dyadic M) (1 / 2), entropyMajorant U a β := by
      rw [← Finset.mul_sum, ← entropyMajorant_dyadic_sum hn hU ha0 M,
        dyadic_zero]
    have hsub : Set.Ioc (dyadic M) (1 / 2) ⊆ Set.Ioc a (1 / 2) :=
      Set.Ioc_subset_Ioc ha_le le_rfl
    have h3 : (∫ β in Set.Ioc (dyadic M) (1 / 2), entropyMajorant U a β)
        ≤ ∫ β in Set.Ioc a (1 / 2), entropyMajorant U a β := by
      apply MeasureTheory.setIntegral_mono_set _ _ hsub.eventuallySubset
      · exact integrableOn_entropyMajorant hn hU ha0
          (s := Set.Ioc a (1 / 2)) volume_Ioc_lt_top
      · apply Filter.Eventually.of_forall
        intro x
        exact entropyMajorant_nonneg U a x
    calc (∑ j ∈ Finset.range M, _)
        ≤ ∑ j ∈ Finset.range M,
            (2 * ∫ β in Set.Ioc (dyadic (j + 1)) (dyadic j),
              entropyMajorant U a β) := h1
      _ = 2 * ∫ β in Set.Ioc (dyadic M) (1 / 2), entropyMajorant U a β := h2
      _ ≤ 2 * ∫ β in Set.Ioc a (1 / 2), entropyMajorant U a β := by gcongr
  have htrans : (∫ b in Set.Ioc a (1 / 2),
        √(Real.log ((empiricalCoveringNumber b.toNNReal U).toNat)))
      = ∫ β in Set.Ioc a (1 / 2), entropyMajorant U a β :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (entropy_eqOn U)
  unfold dudleyDiscreteRHS dudleyIntegralRHS
  simp only [Nat.add_sub_cancel]
  rw [htrans]
  refine add_le_add htail ?_
  have h6 : (0 : ℝ) ≤ 6 / √↑n := by positivity
  calc (6 / √↑n) * (∑ j ∈ Finset.range M, _) ≤ (6 / √↑n) *
        (2 * ∫ β in Set.Ioc a (1 / 2), entropyMajorant U a β) :=
        mul_le_mul_of_nonneg_left hsum_le h6
    _ = (12 / √↑n) * ∫ β in Set.Ioc a (1 / 2), entropyMajorant U a β := by
        ring

/-- If every vector `a ∈ U ⊆ ℝⁿ` satisfies `|a i| ≤ 1` for every coordinate `i`, the empirical
Rademacher complexity of `U` is at most `1`. -/
theorem rademacherComplexity_le_one_of_mem_cube {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : ∀ a ∈ U, ∀ i, |a i| ≤ 1) :
    rademacherComplexity U ≤ 1 := by
  have hε : ∀ ε : Fin n → Bool, supCorr U ε ≤ ↑n := by
    intro ε
    rcases Set.eq_empty_or_nonempty U with rfl | hne
    · simp only [supCorr, Set.image_empty, Real.sSup_empty, Nat.cast_nonneg]
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      have h1 : signCorr ε a ≤ ∑ i, |a i| := by
        unfold signCorr
        calc ∑ i, MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign
                ℝ ε i * a i
              ≤ ∑ i, |MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign
                ℝ ε i * a i| :=
              Finset.sum_le_sum (fun i _ => le_abs_self _)
          _ = ∑ i, |a i| := Finset.sum_congr rfl (fun i _ => by
              rw [abs_mul]
              have h :=
                MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.norm_rademacherSign
                  (𝕜 := ℝ) ε i
              rw [Real.norm_eq_abs] at h
              rw [h, one_mul])
      have h2 : ∑ i, |a i| ≤ ↑n := by
        calc ∑ i, |a i| ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum (fun i _ => hU a ha i)
          _ = ↑n := by simp
      exact h1.trans h2
  have hsum : ∑ ε, supCorr U ε ≤ (2 : ℝ) ^ n * ↑n := by
    calc ∑ ε, supCorr U ε ≤ ∑ _ε : Fin n → Bool, (↑n : ℝ) :=
          Finset.sum_le_sum (fun ε _ => hε ε)
      _ = (2 : ℝ) ^ n * ↑n := by
          rw [Finset.sum_const, Finset.card_univ,
            MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.card_sign_vectors,
            nsmul_eq_mul]
          norm_cast
  unfold rademacherComplexity
  have hc : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hninv : (0 : ℝ) ≤ (↑n)⁻¹ := by positivity
  have h2 : ((2 : ℝ) ^ n)⁻¹ * (∑ ε, supCorr U ε) ≤ (↑n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsum hc
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul] at h
  have h3 : (↑n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * (∑ ε, supCorr U ε)) ≤ (↑n)⁻¹ * ↑n :=
    mul_le_mul_of_nonneg_left h2 hninv
  refine h3.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hpos)]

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
  · obtain ⟨N, hN, hle⟩ := dudley_comparison hn hU ha (le_of_lt ha1)
    exact (dudley_discrete hn h0 hU N hN).trans hle
  · have hR : rademacherComplexity U ≤ 1 :=
      rademacherComplexity_le_one_of_mem_cube hU
    have hRHS : dudleyIntegralRHS a n U = 4 * a := by
      simp only [dudleyIntegralRHS, Set.Ioc_eq_empty_of_le ha1,
        MeasureTheory.setIntegral_empty, mul_zero, add_zero]
    rw [hRHS]
    refine hR.trans ?_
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
  obtain ⟨C, hCball, hCcov, hCcard⟩ :=
    euclidean_ball_net (m := d) (R := 1) (ε := b) (by norm_num) hb
  have hcard_eq : (1 : ℝ) + 2 * 1 / b = 1 + 2 / b := by ring
  rw [hcard_eq] at hCcard
  set φ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) :=
    fun w i => ⟪w, S i⟫ with hφ
  set W : Set (Fin n → ℝ) := φ '' ↑C with hW
  have hWsub : W ⊆ sampleValues (linearPredictors d) S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun z => ⟪w, z⟫, ⟨w, hCball w hw, rfl⟩, ?_⟩
    rfl
  have hbnn : ((b.toNNReal : ℝ≥0) : ℝ) = b := Real.coe_toNNReal b hb.le
  have hrad : ((b.toNNReal * NNReal.sqrt n : ℝ≥0) : ℝ) = b * √↑n := by
    rw [NNReal.coe_mul, hbnn, Real.coe_sqrt, NNReal.coe_natCast]
  have hdist_le : ∀ u ∈ sampleValues (linearPredictors d) S, ∃ v ∈ W,
      dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) ≤
        ↑(b.toNNReal * NNReal.sqrt n) := by
    intro u hu
    obtain ⟨f, hf, rfl⟩ := hu
    obtain ⟨w, hw, rfl⟩ := hf
    obtain ⟨c, hcC, hdist⟩ := hCcov w hw
    have hcW : φ c ∈ W := ⟨c, hcC, rfl⟩
    refine ⟨φ c, hcW, ?_⟩
    have hemp : empiricalL2Dist ((fun f i => f (S i)) (fun z => ⟪w, z⟫))
        (φ c) ≤ b := by
      have hcoord : ∀ i, ((((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i -
          (φ c) i) ^ 2) ≤ b ^ 2 := by
        intro i
        have e1 : ((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i = ⟪w, S i⟫ :=
          rfl
        have e2 : (φ c) i = ⟪c, S i⟫ := rfl
        have hinner : ((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i - (φ c) i
            = ⟪w - c, S i⟫ := by
          rw [e1, e2, ← inner_sub_left]
        rw [hinner]
        have habs : |⟪w - c, S i⟫| ≤ b := by
          have hcs : ‖⟪w - c, S i⟫‖ ≤ b := by
            calc ‖⟪w - c, S i⟫‖ ≤ ‖w - c‖ * ‖S i‖ :=
                  norm_inner_le_norm _ _
              _ ≤ b * 1 := by
                  have g1 : ‖w - c‖ ≤ b := by
                    rw [← dist_eq_norm]
                    exact hdist
                  have g2 : ‖S i‖ ≤ 1 := hS i
                  gcongr
              _ = b := mul_one _
          rwa [Real.norm_eq_abs] at hcs
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsum : ∑ i, ((((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i -
          (φ c) i) ^ 2) ≤ ↑n * b ^ 2 := by
        calc ∑ i, ((((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i -
              (φ c) i) ^ 2)
            ≤ ∑ _i : Fin n, b ^ 2 :=
              Finset.sum_le_sum (fun i _ => hcoord i)
          _ = ↑n * b ^ 2 := by simp
      unfold empiricalL2Dist
      by_cases hn0 : n = 0
      · have hn0' : (↑n : ℝ) = 0 := by exact_mod_cast hn0
        rw [hn0']
        simp only [inv_zero, zero_mul, Real.sqrt_zero]
        exact hb.le
      · have hnne : (↑n : ℝ) ≠ 0 := by exact_mod_cast hn0
        have hnn : (↑n : ℝ)⁻¹ *
            (∑ i, ((((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i -
              (φ c) i) ^ 2)) ≤ b ^ 2 := by
          calc (↑n : ℝ)⁻¹ *
                (∑ i, ((((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i -
                  (φ c) i) ^ 2))
                ≤ (↑n : ℝ)⁻¹ * (↑n * b ^ 2) :=
                  mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = b ^ 2 := by
                rw [← mul_assoc, inv_mul_cancel₀ hnne, one_mul]
        calc √(((↑n : ℝ))⁻¹ * ∑ i, ((((fun f i => f (S i)) (fun z => ⟪w, z⟫)) i -
              (φ c) i) ^ 2)) ≤ √(b ^ 2) := Real.sqrt_le_sqrt hnn
          _ = b := Real.sqrt_sq hb.le
    have hbridge := sqrt_mul_empiricalL2Dist
      ((fun f i => f (S i)) (fun z => ⟪w, z⟫)) (φ c)
    rw [hrad, ← hbridge]
    calc √↑n * empiricalL2Dist ((fun f i => f (S i)) (fun z => ⟪w, z⟫))
          (φ c) ≤ √↑n * b :=
          mul_le_mul_of_nonneg_left hemp (Real.sqrt_nonneg _)
      _ = b * √↑n := mul_comm _ _
  have hcov : Metric.IsCover (b.toNNReal * NNReal.sqrt n)
      (WithLp.toLp 2 '' sampleValues (linearPredictors d) S)
      (WithLp.toLp 2 '' W) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro x ⟨u, hu, rfl⟩
    obtain ⟨v, hvW, hdist⟩ := hdist_le u hu
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨WithLp.toLp 2 v, ⟨v, hvW, rfl⟩, Metric.mem_closedBall.mpr hdist⟩
  have hCfin : (↑C : Set (EuclideanSpace ℝ (Fin d))).Finite :=
    Finset.finite_toSet C
  have hle : empiricalCoveringNumber b.toNNReal
      (sampleValues (linearPredictors d) S) ≤ ((C.card : ℕ) : ℕ∞) := by
    unfold empiricalCoveringNumber
    have hsub : WithLp.toLp 2 '' W ⊆
        WithLp.toLp 2 '' sampleValues (linearPredictors d) S :=
      Set.image_mono hWsub
    have h1 := Metric.IsCover.coveringNumber_le_encard hsub hcov
    have h2 : (WithLp.toLp 2 '' W).encard ≤ ((C.card : ℕ) : ℕ∞) := by
      calc (WithLp.toLp 2 '' W).encard ≤ W.encard :=
            Set.encard_image_le _ _
        _ ≤ ((↑C : Set (EuclideanSpace ℝ (Fin d)))).encard := by
            rw [hW]
            exact Set.encard_image_le _ _
        _ = ((C.card : ℕ) : ℕ∞) := by
            rw [← hCfin.cast_ncard_eq, Set.ncard_coe_finset]
    exact h1.trans h2
  have htoNat : (empiricalCoveringNumber b.toNNReal
      (sampleValues (linearPredictors d) S)).toNat ≤ C.card :=
    ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
  have hfinal : ((empiricalCoveringNumber b.toNNReal
      (sampleValues (linearPredictors d) S)).toNat : ℝ) ≤ (1 + 2 / b) ^ d := by
    calc (((empiricalCoveringNumber b.toNNReal
          (sampleValues (linearPredictors d) S)).toNat : ℕ) : ℝ)
        ≤ ((C.card : ℕ) : ℝ) := by exact_mod_cast htoNat
      _ ≤ (1 + 2 / b) ^ d := hCcard
  have hlogpos : (0 : ℝ) < Real.log (1 + 2 / b) := by
    apply Real.log_pos
    have h2b : (0 : ℝ) < 2 / b := by positivity
    linarith
  rcases Nat.eq_zero_or_pos (empiricalCoveringNumber b.toNNReal
      (sampleValues (linearPredictors d) S)).toNat with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hlogpos.le
  · calc Real.log ((empiricalCoveringNumber b.toNNReal
          (sampleValues (linearPredictors d) S)).toNat)
        ≤ Real.log ((1 + 2 / b) ^ d) :=
          Real.log_le_log (by exact_mod_cast hpos) hfinal
      _ = ↑d * Real.log (1 + 2 / b) := Real.log_pow _ _

/-- Dominator for the linear entropy integrand. -/
private noncomputable def linearDom (d : ℕ) (b : ℝ) : ℝ :=
  √(2 * (d : ℝ)) * (√b)⁻¹

/-- Antiderivative for the linear dominator. -/
private noncomputable def linearAntideriv (d : ℕ) (b : ℝ) : ℝ :=
  (2 * √(2 * (d : ℝ))) * √b

private lemma linearDom_continuousOn {d : ℕ} {l r : ℝ} (hl : 0 < l) :
    ContinuousOn (linearDom d) (Set.Icc l r) := by
  unfold linearDom
  refine ContinuousOn.const_mul ?_ (√(2 * (d : ℝ)))
  refine ContinuousOn.inv₀ ?_ ?_
  · exact Real.continuous_sqrt.continuousOn
  · intro b hb
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hl hb.1))

private lemma linearAntideriv_hasDerivAt {d : ℕ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (linearAntideriv d) (√(2 * (d : ℝ)) * (√x)⁻¹) x := by
  unfold linearAntideriv
  have h := HasDerivAt.const_mul (2 * √(2 * (d : ℝ)))
    (Real.hasDerivAt_sqrt (ne_of_gt hx))
  have heq : (2 * √(2 * (d : ℝ))) * (1 / (2 * √x))
      = √(2 * (d : ℝ)) * (√x)⁻¹ := by
    have hne : √x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
    have h2x : (2 : ℝ) * √x ≠ 0 := mul_ne_zero (by norm_num) hne
    field_simp
  rwa [heq] at h

private lemma linearAntideriv_deriv {d : ℕ} {x : ℝ} (hx : 0 < x) :
    deriv (linearAntideriv d) x = linearDom d x := by
  have h := (linearAntideriv_hasDerivAt (d := d) hx).deriv
  unfold linearDom
  exact h

private lemma linearAntideriv_differentiable {d : ℕ} {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (linearAntideriv d) x :=
  (linearAntideriv_hasDerivAt hx).differentiableAt

/-- FTC computation for the linear dominator on `[a, 1 / 2]`. -/
private lemma linearDom_integral_eq {d : ℕ} {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1 / 2) :
    ∫ b in Set.Ioc a (1 / 2), linearDom d b
      = linearAntideriv d (1 / 2) - linearAntideriv d a := by
  have hDcont : ContinuousOn (linearDom d) (Set.Icc a (1 / 2)) :=
    linearDom_continuousOn ha0
  have hDint : IntervalIntegrable (linearDom d) MeasureTheory.volume a
      (1 / 2) :=
    hDcont.intervalIntegrable_of_Icc ha1
  have hderiv_eq : ∀ x ∈ Set.uIoo a (1 / 2),
      deriv (linearAntideriv d) x = linearDom d x := by
    intro x hx
    rw [Set.uIoo_of_le ha1] at hx
    exact linearAntideriv_deriv (lt_of_lt_of_le ha0 (le_of_lt hx.1))
  have hint_deriv : IntervalIntegrable (deriv (linearAntideriv d))
      MeasureTheory.volume a (1 / 2) :=
    hDint.congr_uIoo (fun x hx => (hderiv_eq x hx).symm)
  have hderiv_all : ∀ x ∈ Set.uIcc a (1 / 2),
      DifferentiableAt ℝ (linearAntideriv d) x := by
    intro x hx
    rw [Set.uIcc_of_le ha1] at hx
    exact linearAntideriv_differentiable (lt_of_lt_of_le ha0 hx.1)
  have hFTC := intervalIntegral.integral_deriv_eq_sub hderiv_all hint_deriv
  have hcongr : (∫ y in a..(1 / 2), deriv (linearAntideriv d) y)
      = ∫ y in a..(1 / 2), linearDom d y := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x hx
    rw [Set.uIoc_of_le ha1] at hx
    exact linearAntideriv_deriv (lt_of_lt_of_le ha0 (le_of_lt hx.1))
  calc ∫ b in Set.Ioc a (1 / 2), linearDom d b
      = ∫ y in a..(1 / 2), linearDom d y :=
        (intervalIntegral.integral_of_le ha1).symm
    _ = ∫ y in a..(1 / 2), deriv (linearAntideriv d) y := hcongr.symm
    _ = linearAntideriv d (1 / 2) - linearAntideriv d a := hFTC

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
  have h0 : (0 : Fin n → ℝ) ∈ sampleValues (linearPredictors d) S := by
    refine ⟨fun _ => (0 : ℝ), ⟨(0 : EuclideanSpace ℝ (Fin d)), ?_, ?_⟩, ?_⟩
    · simp
    · funext z
      simp [inner_zero_left]
    · rfl
  have hUc : ∀ a ∈ sampleValues (linearPredictors d) S, ∀ i, |a i| ≤ 1 := by
    rintro a ⟨f, hf, rfl⟩ i
    obtain ⟨w, hw, rfl⟩ := hf
    change |⟪w, S i⟫| ≤ 1
    have hcs : ‖⟪w, S i⟫‖ ≤ 1 := by
      calc ‖⟪w, S i⟫‖ ≤ ‖w‖ * ‖S i‖ := norm_inner_le_norm _ _
        _ ≤ 1 * 1 := by
            have g1 : ‖w‖ ≤ 1 := hw
            have g2 : ‖S i‖ ≤ 1 := hS i
            gcongr
        _ = 1 := mul_one _
    rwa [Real.norm_eq_abs] at hcs
  have hdn : (0 : ℝ) < (d : ℝ) / n := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  set s : ℝ := √((d : ℝ) / n) with hs
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.mpr hdn
  have ha0 : 0 < min ((1 : ℝ) / 2) s := lt_min (by norm_num) hs0
  have hint := dudley_integral hn h0 hUc (a := min (1 / 2) s) ha0
  rcases lt_or_ge s (1 / 2) with hcase | hcase
  · -- small-d regime: cutoff `√(d / n)`
    have ha_eq : min ((1 : ℝ) / 2) s = s := min_eq_right (le_of_lt hcase)
    rw [ha_eq] at hint
    unfold dudleyIntegralRHS at hint
    have htrans : (∫ b in Set.Ioc s (1 / 2),
          √(Real.log ((empiricalCoveringNumber b.toNNReal
            (sampleValues (linearPredictors d) S)).toNat)))
        = ∫ β in Set.Ioc s (1 / 2),
            entropyMajorant (sampleValues (linearPredictors d) S) s β :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (entropy_eqOn _)
    rw [htrans] at hint
    have hDint : IntervalIntegrable (linearDom d) MeasureTheory.volume s
        (1 / 2) :=
      (linearDom_continuousOn hs0).intervalIntegrable_of_Icc (le_of_lt hcase)
    have hDintOn : MeasureTheory.IntegrableOn (linearDom d)
        (Set.Ioc s (1 / 2)) MeasureTheory.volume := by
      have h := hDint.def'
      rwa [Set.uIoc_of_le (le_of_lt hcase)] at h
    have hmono : (∫ β in Set.Ioc s (1 / 2),
          entropyMajorant (sampleValues (linearPredictors d) S) s β)
        ≤ ∫ β in Set.Ioc s (1 / 2), linearDom d β := by
      refine MeasureTheory.setIntegral_mono_on ?hf ?hg measurableSet_Ioc ?h
      · exact integrableOn_entropyMajorant hn hUc hs0
          (s := Set.Ioc s (1 / 2)) volume_Ioc_lt_top
      · exact hDintOn
      · intro β hβ
        have hGb : entropyMajorant (sampleValues (linearPredictors d) S) s β
            = entropyIntegrand (sampleValues (linearPredictors d) S) β :=
          (entropy_eqOn _ hβ).symm
        rw [hGb]
        have hb0 : 0 < β := lt_of_lt_of_le hs0 (le_of_lt hβ.1)
        have hlog1 : Real.log ((empiricalCoveringNumber β.toNNReal
              (sampleValues (linearPredictors d) S)).toNat)
            ≤ (d : ℝ) * Real.log (1 + 2 / β) :=
          linearCoveringNumber_log_le hS hb0
        have hlog2 : Real.log (1 + 2 / β) ≤ 2 / β := by
          have hpos : (0 : ℝ) < 1 + 2 / β := by positivity
          have h := Real.log_le_sub_one_of_pos hpos
          calc Real.log (1 + 2 / β) ≤ (1 + 2 / β) - 1 := h
            _ = 2 / β := by ring
        have hlog3 : Real.log ((empiricalCoveringNumber β.toNNReal
              (sampleValues (linearPredictors d) S)).toNat)
            ≤ (d : ℝ) * (2 / β) := by
          calc Real.log ((empiricalCoveringNumber β.toNNReal
                (sampleValues (linearPredictors d) S)).toNat)
              ≤ (d : ℝ) * Real.log (1 + 2 / β) := hlog1
            _ ≤ (d : ℝ) * (2 / β) :=
                mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        have hDeq : linearDom d β = √((d : ℝ) * (2 / β)) := by
          unfold linearDom
          have e1 : (d : ℝ) * (2 / β) = (2 * (d : ℝ)) / β := by ring
          have hb_ne : β ≠ 0 := ne_of_gt hb0
          rw [e1, Real.sqrt_div (by positivity), div_eq_mul_inv]
        rw [hDeq]
        unfold entropyIntegrand
        exact Real.sqrt_le_sqrt hlog3
    have hDval : (∫ β in Set.Ioc s (1 / 2), linearDom d β) ≤ 2 * √(d : ℝ) := by
      have heq := linearDom_integral_eq (d := d) (a := s) hs0 (le_of_lt hcase)
      rw [heq]
      have hFs : 0 ≤ linearAntideriv d s := by
        unfold linearAntideriv
        positivity
      have hFhalf : linearAntideriv d (1 / 2) = 2 * √(d : ℝ) := by
        unfold linearAntideriv
        have h2d : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
        calc (2 * √(2 * (d : ℝ))) * √(1 / 2)
            = 2 * (√(2 * (d : ℝ)) * √(1 / 2)) := by ring
          _ = 2 * √((2 * (d : ℝ)) * (1 / 2)) := by
                rw [← Real.sqrt_mul h2d]
          _ = 2 * √(d : ℝ) := by
                congr 1
                congr 1
                ring
      calc linearAntideriv d (1 / 2) - linearAntideriv d s
          ≤ linearAntideriv d (1 / 2) := by linarith [hFs]
        _ = 2 * √(d : ℝ) := hFhalf
    have hIval : (∫ β in Set.Ioc s (1 / 2),
          entropyMajorant (sampleValues (linearPredictors d) S) s β)
        ≤ 2 * √(d : ℝ) :=
      hmono.trans hDval
    have hsqdiv : √((d : ℝ) / n) = √(d : ℝ) / √↑n :=
      Real.sqrt_div (Nat.cast_nonneg _) _
    have hs_eq : s = √(d : ℝ) / √↑n := by
      rw [hs]
      exact hsqdiv
    have hC : (0 : ℝ) ≤ 12 / √↑n := by positivity
    have hfinal : (4 : ℝ) * s + (12 / √↑n) * (2 * √(d : ℝ)) = 28 * s := by
      have hne : √↑n ≠ 0 := by
        have hn' : (0 : ℝ) < ↑n := by
          exact_mod_cast (by omega : 0 < n)
        exact ne_of_gt (Real.sqrt_pos.mpr hn')
      have e1 : (12 / √↑n) * (2 * √(d : ℝ)) = 24 * (√(d : ℝ) / √↑n) := by
        field_simp
        ring
      rw [e1, ← hs_eq]
      ring
    calc rademacherComplexity (sampleValues (linearPredictors d) S)
        ≤ 4 * s + (12 / √↑n) *
            (∫ β in Set.Ioc s (1 / 2),
              entropyMajorant (sampleValues (linearPredictors d) S) s β) :=
          hint
      _ ≤ 4 * s + (12 / √↑n) * (2 * √(d : ℝ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hIval hC) (4 * s)
      _ = 28 * s := hfinal
  · -- large-d regime: cutoff `1 / 2`, empty integral
    have ha_eq : min ((1 : ℝ) / 2) s = 1 / 2 := min_eq_left hcase
    rw [ha_eq] at hint
    have hRHS : dudleyIntegralRHS ((1 : ℝ) / 2) n
        (sampleValues (linearPredictors d) S) = 4 * (1 / 2) := by
      simp only [dudleyIntegralRHS, Set.Ioc_self,
        MeasureTheory.setIntegral_empty, mul_zero, add_zero]
    rw [hRHS] at hint
    have h28 : (4 : ℝ) * (1 / 2) ≤ 28 * s := by
      have hge : (1 : ℝ) / 2 ≤ s := hcase
      linarith
    exact hint.trans h28

/-! ### Chaining with explicit nets -/

/-- Massart's lemma without the `1 / n` normalization, for a finite nonempty set of
size at most `N`: the average over sign vectors of the largest correlation is at most
`R √(2 log N)` when every vector has Euclidean norm at most `R`. With no coordinates
every correlation is zero, so `n = 0` needs no separate hypothesis. -/
private lemma avg_supCorr_le_of_finite {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A.Finite)
    (hne : A.Nonempty) {R : ℝ} (hR : 0 ≤ R) (hnorm : ∀ a ∈ A, ∑ i, a i ^ 2 ≤ R ^ 2)
    {N : ℕ} (hN : A.ncard ≤ N) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr A ε ≤ R * √(2 * Real.log N) := by
  have hpos : 0 < A.ncard := (Set.ncard_pos hA).2 hne
  have hlog : R * √(2 * Real.log A.ncard) ≤ R * √(2 * Real.log N) := by
    apply mul_le_mul_of_nonneg_left _ hR
    apply Real.sqrt_le_sqrt
    have : Real.log A.ncard ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)
    linarith
  refine le_trans ?_ hlog
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ ε : Fin 0 → Bool, supCorr A ε = 0 := by
      intro ε
      have him : signCorr ε '' A = {0} := by
        ext x
        constructor
        · rintro ⟨b, -, rfl⟩
          simp [signCorr]
        · rintro rfl
          obtain ⟨b, hb⟩ := hne
          exact ⟨b, hb, by simp [signCorr]⟩
      simp [supCorr, him]
    simp only [h0, Finset.sum_const_zero, mul_zero]
    positivity
  · have h := rademacherComplexity_le_of_finite hA hne hR hnorm
    unfold rademacherComplexity at h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h' : (((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr A ε) / n ≤
        R * √(2 * Real.log A.ncard) / n := by
      rw [div_eq_inv_mul]
      exact h
    exact (div_le_div_iff_of_pos_right hnR).1 h'

/-- **Dudley's chaining bound with explicit nets.** Let `a j ∈ ℝⁿ`, for `j` in an
arbitrary index type `ι`, have Euclidean norm at most `r`, where `r ≥ 0`, and let
`T 0, T 1, …` be finite sets of vectors of `ℝⁿ` such that, for every `k`, every `a j` lies
within Euclidean distance `r / 2 ^ k` of some point of `T k`. Then for every natural
number `K`, the average over the `2 ^ n` sign vectors `σ ∈ {±1}ⁿ` of
`sup_j ∑ᵢ σᵢ (a j)ᵢ` is at most
`2 r √(2 log |T 0|) + ∑_{k < K} (2 r / 2 ^ k) √(2 log (|T (k + 1)| |T k|)) + (r / 2 ^ K) √n`,
with the natural logarithm.

The supremum is `iSup` in `ℝ`. For nonempty `ι` the correlations are bounded above by
`r √n`, so `iSup` is their least upper bound, and `r ≥ 0` follows from the norm bound. For
empty `ι` the `iSup` is `0`, the covering hypothesis holds for any `T`, empty sets
included, and Lean's convention `Real.log 0 = 0` makes the logarithm of an empty set's
size `0`; the hypothesis `r ≥ 0`, which the norm bound does not give for empty `ι`, keeps
the bound true. For nonempty `ι` every `T k` is nonempty.
The points of `T k` need not be among the `a j`. The sign vector `σ` is encoded by
`ε : Fin n → Bool` as in `signCorr`, and with `K = 0` the sum is empty.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory
to Algorithms* (§27.2, Lemma 27.4 and its proof, pp. 389–390)][shalevshwartz2014understanding]
prove a covering-number form of this bound, for a set centred at a point, with the level-0
set `{0}`, minimal covers at the scales `c 2 ^ -k`, and the normalization `1 / n`, by the
same telescoping over consecutive approximations and Massart's lemma at each scale. The
net form, the level-0 term `2 r √(2 log |T 0|)`, the counting of increments by
`|T (k + 1)| |T k|` and the constants here are derived here by that argument.
[R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
Science* (§8.1, Theorem 8.1.4 and its proof, pp. 190–193 of the author's posted copy of
the first edition)][vershynin2018hdp] gives the chaining argument for processes with
sub-gaussian increments, with an unspecified absolute constant, and counts the increments
at one scale by the product of the sizes of two consecutive nets.
Vershynin's notes (§8.8, p. 229 of that copy) trace Dudley's integral inequality to the
work of R. M. Dudley, whose papers include [R. M. Dudley, *The sizes of compact subsets of
Hilbert space and continuity of Gaussian processes*, J. Funct. Anal. 1 (1967),
290–330][dudley1967sizes] (not read; unverified). -/
theorem chaining_bound_of_nets {n : ℕ} {ι : Type*} (a : ι → Fin n → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ j, ‖WithLp.toLp 2 (a j)‖ ≤ r) (T : ℕ → Finset (Fin n → ℝ))
    (hT : ∀ k j, ∃ t ∈ T k, dist (WithLp.toLp 2 (a j)) (WithLp.toLp 2 t) ≤ r / 2 ^ k)
    (K : ℕ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ⨆ j, signCorr ε (a j) ≤
      2 * r * √(2 * Real.log ((T 0).card : ℝ)) +
        ∑ k ∈ Finset.range K,
          2 * r / 2 ^ k * √(2 * Real.log (((T (k + 1)).card : ℝ) * (T k).card)) +
        r / 2 ^ K * √(n : ℝ) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hL : ∀ ε : Fin n → Bool, (⨆ j, signCorr ε (a j)) = 0 :=
      fun ε => Real.iSup_of_isEmpty _
    simp only [hL, Finset.sum_const_zero, mul_zero]
    positivity
  choose c hcT hcd using hT
  obtain ⟨j0⟩ := id hι
  -- the level-0 approximations and the increments between consecutive levels
  set B0 : Set (Fin n → ℝ) := Set.range (c 0) with hB0
  set D : ℕ → Set (Fin n → ℝ) := fun k => Set.range (fun j => c (k + 1) j - c k j)
    with hD
  have hB0sub : B0 ⊆ ↑(T 0) := by
    rintro _ ⟨j, rfl⟩
    exact hcT 0 j
  have hDsub : ∀ k, D k ⊆ ↑(Finset.image₂ (· - ·) (T (k + 1)) (T k)) := by
    rintro k _ ⟨j, rfl⟩
    rw [Finset.coe_image₂]
    exact Set.mem_image2_of_mem (hcT (k + 1) j) (hcT k j)
  have hB0fin : B0.Finite := (T 0).finite_toSet.subset hB0sub
  have hDfin : ∀ k, (D k).Finite := fun k => (Finset.finite_toSet _).subset (hDsub k)
  have hB0ne : B0.Nonempty := ⟨_, j0, rfl⟩
  have hDne : ∀ k, (D k).Nonempty := fun k => ⟨_, j0, rfl⟩
  have hB0card : B0.ncard ≤ (T 0).card := by
    calc B0.ncard ≤ (↑(T 0) : Set (Fin n → ℝ)).ncard :=
          Set.ncard_le_ncard hB0sub (T 0).finite_toSet
      _ = (T 0).card := Set.ncard_coe_finset _
  have hDcard : ∀ k, (D k).ncard ≤ (T (k + 1)).card * (T k).card := by
    intro k
    calc (D k).ncard
        ≤ (↑(Finset.image₂ (· - ·) (T (k + 1)) (T k)) : Set (Fin n → ℝ)).ncard :=
          Set.ncard_le_ncard (hDsub k) (Finset.finite_toSet _)
      _ = (Finset.image₂ (· - ·) (T (k + 1)) (T k)).card := Set.ncard_coe_finset _
      _ ≤ (T (k + 1)).card * (T k).card := Finset.card_image₂_le _ _ _
  -- norm bounds at each level
  have hdist0 : ∀ j, dist (WithLp.toLp 2 (a j)) (WithLp.toLp 2 (0 : Fin n → ℝ)) ≤ r := by
    intro j
    simpa [dist_zero_right] using ha j
  have hB0norm : ∀ b ∈ B0, ∑ i, b i ^ 2 ≤ (2 * r) ^ 2 := by
    rintro _ ⟨j, rfl⟩
    have h := sum_sq_sub_le (x := c 0 j) (y := 0) (z := a j) (r₁ := r) (r₀ := r)
      (by rw [dist_comm]; simpa using hcd 0 j) (hdist0 j)
    simpa [two_mul] using h
  have hDnorm : ∀ k, ∀ b ∈ D k, ∑ i, b i ^ 2 ≤ (2 * r / 2 ^ k) ^ 2 := by
    rintro k _ ⟨j, rfl⟩
    have h := sum_sq_sub_le (x := c (k + 1) j) (y := c k j) (z := a j)
      (r₁ := r / 2 ^ (k + 1)) (r₀ := r / 2 ^ k)
      (by rw [dist_comm]; exact hcd (k + 1) j) (hcd k j)
    refine h.trans ?_
    have hs : 0 ≤ r / 2 ^ k := by positivity
    have e1 : r / 2 ^ (k + 1) = r / 2 ^ k / 2 := by rw [pow_succ, div_div]
    have e2 : 2 * r / 2 ^ k = 2 * (r / 2 ^ k) := by ring
    rw [e1, e2]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  -- Massart's lemma at each level
  have hM0 := avg_supCorr_le_of_finite hB0fin hB0ne (by positivity) hB0norm hB0card
  have hMk : ∀ k, ((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr (D k) ε ≤
      2 * r / 2 ^ k * √(2 * Real.log (((T (k + 1)).card : ℝ) * (T k).card)) := by
    intro k
    have h := avg_supCorr_le_of_finite (hDfin k) (hDne k)
      (by positivity : (0 : ℝ) ≤ 2 * r / 2 ^ k) (hDnorm k) (hDcard k)
    push_cast at h
    exact h
  -- the pointwise chaining decomposition
  have hpt : ∀ ε : Fin n → Bool, (⨆ j, signCorr ε (a j)) ≤
      supCorr B0 ε + ∑ k ∈ Finset.range K, supCorr (D k) ε + r / 2 ^ K * √(n : ℝ) := by
    intro ε
    refine ciSup_le fun j => ?_
    have htel : ∑ k ∈ Finset.range K, (c (k + 1) j - c k j) = c K j - c 0 j :=
      Finset.sum_range_sub (fun k => c k j) K
    have hvec : a j = c 0 j + ∑ k ∈ Finset.range K, (c (k + 1) j - c k j) +
        (a j - c K j) := by
      rw [htel]
      abel
    have hsig : signCorr ε (a j) = signCorr ε (c 0 j) +
        ∑ k ∈ Finset.range K, signCorr ε (c (k + 1) j - c k j) +
        signCorr ε (a j - c K j) := by
      conv_lhs => rw [hvec]
      rw [signCorr_add, signCorr_add, signCorr_sum_aux]
    rw [hsig]
    have h1 : signCorr ε (c 0 j) ≤ supCorr B0 ε :=
      le_csSup (hB0fin.image _).bddAbove ⟨_, ⟨j, rfl⟩, rfl⟩
    have h2 : ∑ k ∈ Finset.range K, signCorr ε (c (k + 1) j - c k j) ≤
        ∑ k ∈ Finset.range K, supCorr (D k) ε :=
      Finset.sum_le_sum fun k _ =>
        le_csSup ((hDfin k).image _).bddAbove ⟨_, ⟨j, rfl⟩, rfl⟩
    have h3 : signCorr ε (a j - c K j) ≤ r / 2 ^ K * √(n : ℝ) := by
      refine (signCorr_le_sqrt_mul_aux ε _).trans ?_
      have hd := hcd K j
      rw [dist_toLp_eq_sqrt_sum] at hd
      simp only [Pi.sub_apply]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
    linarith
  -- average over the sign vectors
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hw : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  have e3 : ∑ _ε : Fin n → Bool, r / 2 ^ K * √(n : ℝ) =
      (2 : ℝ) ^ n * (r / 2 ^ K * √(n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ,
      MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.card_sign_vectors,
      nsmul_eq_mul]
    push_cast
    ring
  have e2 : ∑ ε : Fin n → Bool, ∑ k ∈ Finset.range K, supCorr (D k) ε =
      ∑ k ∈ Finset.range K, ∑ ε : Fin n → Bool, supCorr (D k) ε := Finset.sum_comm
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ⨆ j, signCorr ε (a j)
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, (supCorr B0 ε +
          ∑ k ∈ Finset.range K, supCorr (D k) ε + r / 2 ^ K * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => hpt ε) hw
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr B0 ε +
          ∑ k ∈ Finset.range K, ((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr (D k) ε +
          r / 2 ^ K * √(n : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e2, e3, mul_add, mul_add,
          inv_mul_cancel_left₀ h2n, Finset.mul_sum (Finset.range K)]
    _ ≤ _ := add_le_add (add_le_add hM0 (Finset.sum_le_sum fun k _ => hMk k)) le_rfl

end Cslib.MachineLearning.Rademacher
