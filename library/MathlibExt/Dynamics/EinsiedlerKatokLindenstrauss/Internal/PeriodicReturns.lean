/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.ContractedRoots

/-!
# Exceptions to Littlewood's conjecture: periodic returns along a root subgroup

A compact set of lattices without short vectors that is invariant under the diagonal group cannot
contain all translates `u_{ij}(n τ) x`, `n ∈ ℤ`, `τ ≠ 0`, of a point (`false_of_periodic_returns`):
contracting them by the diagonal group would give a point whose whole orbit under the root
subgroup stays in the set. The set of return times to a compact set is closed, and is determined by
the rational intervals that it meets (`isClosed_returnSet`, `mem_of_forall_returnSet`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix

/-- The points with a return time to `K₀` along `U_{ik}` in the interval `[a, b]`. -/
def returnSet {i k : Fin 3} (hik : i ≠ k) (K₀ : Set X) (a b : ℝ) : Set X :=
  {x | ∃ r ∈ Set.Icc a b, rootG hik r • x ∈ K₀}

/-- For a compact set `K₀`, the set of points with a return time to `K₀` in the interval `[a, b]` is
closed. -/
theorem isClosed_returnSet {i k : Fin 3} (hik : i ≠ k) {K₀ : Set X} (hK₀ : IsCompact K₀)
    (a b : ℝ) : IsClosed (returnSet hik K₀ a b) := by
  have hset : returnSet hik K₀ a b =
      (fun z : ℝ × X ↦ (rootG hik z.1)⁻¹ • z.2) '' (Set.Icc a b ×ˢ K₀) := by
    ext x
    constructor
    · rintro ⟨r, hr, hx⟩
      exact ⟨(r, rootG hik r • x), ⟨hr, hx⟩, inv_smul_smul _ _⟩
    · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      exact ⟨r, hr, by simpa [smul_inv_smul] using hy⟩
  rw [hset]
  refine ((isCompact_Icc.prod hK₀).image ?_).isClosed
  exact (((continuous_rootG hik).comp continuous_fst).inv).smul continuous_snd

/-- If every interval with rational end points around `r` contains a return time of `x` to the
compact set `K₀`, then `r` is a return time. -/
theorem mem_of_forall_returnSet {i k : Fin 3} (hik : i ≠ k) {K₀ : Set X}
    (hK₀ : IsCompact K₀) {x : X} {r : ℝ}
    (h : ∀ q : ℚ × ℚ, (q.1 : ℝ) < r → r < q.2 → x ∈ returnSet hik K₀ q.1 q.2) :
    rootG hik r • x ∈ K₀ := by
  have hcl : IsClosed {r : ℝ | rootG hik r • x ∈ K₀} :=
    hK₀.isClosed.preimage ((continuous_rootG hik).smul continuous_const)
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show r - ε < r by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show r < r + ε by linarith)
  obtain ⟨r', hr', hx⟩ := h (a, b) ha' hb
  refine ⟨r', hx, ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩

/-- For `0 < lam < 1` and `τ ≠ 0`, every real number is a limit of `lam ^ n * (m n * τ)` for some
sequence of integers `m n`. -/
private theorem exists_int_tendsto {lam τ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hτ : τ ≠ 0) (r : ℝ) :
    ∃ m : ℕ → ℤ, Tendsto (fun n ↦ lam ^ n * (m n * τ)) atTop (𝓝 r) := by
  refine ⟨fun n ↦ round (r / (lam ^ n * τ)), ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ lam ^ n * |τ|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const |τ|
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim
  have hp : 0 < lam ^ n := pow_pos h0 n
  have hne : lam ^ n * τ ≠ 0 := mul_ne_zero hp.ne' hτ
  have h2 := abs_sub_round (r / (lam ^ n * τ))
  have h3 : lam ^ n * ((round (r / (lam ^ n * τ)) : ℝ) * τ) - r =
      -((lam ^ n * τ) * (r / (lam ^ n * τ) - round (r / (lam ^ n * τ)))) := by
    rw [mul_sub, mul_div_cancel₀ _ hne]
    ring
  rw [Real.dist_eq, h3, abs_neg, abs_mul, abs_mul, abs_of_pos hp]
  calc lam ^ n * |τ| * |r / (lam ^ n * τ) - round (r / (lam ^ n * τ))|
      ≤ lam ^ n * |τ| * (1 / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ lam ^ n * |τ| := by linarith [mul_nonneg hp.le (abs_nonneg τ)]

/-- A compact diagonal-invariant set of lattices without nonzero vectors shorter than some `δ > 0`
does not contain all the translates `u_{ij}(n τ) x`, `n ∈ ℤ`, of a point `x`, when `τ ≠ 0`. -/
theorem false_of_periodic_returns {δ : ℝ} (hδ : 0 < δ) {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hKδ : K₀ ⊆ K δ) (hmaps : ∀ s t, ∀ x ∈ K₀, aG s t • x ∈ K₀) {i j : Fin 3} (hij : i ≠ j)
    {x : X} {τ : ℝ} (hτ : τ ≠ 0) (hx : ∀ n : ℤ, rootG hij (n * τ) • x ∈ K₀) : False := by
  obtain ⟨s, t, hst⟩ := exists_ex_sub hij (-1)
  have hlt : ex s t i < ex s t j := by linarith
  set lam : ℝ := Real.exp (ex s t i - ex s t j) with hlam
  have hl0 : 0 < lam := Real.exp_pos _
  have hl1 : lam < 1 := (Real.exp_lt_exp.2 (sub_neg.2 hlt)).trans_eq Real.exp_zero
  have hroot0 : rootG hij 0 = 1 := Matrix.SpecialLinearGroup.transvection_coeff_zero hij
  have hpow : ∀ (n : ℕ) (y : X), y ∈ K₀ → (aG s t ^ n) • y ∈ K₀ := fun n y hy ↦ by
    rw [← smul_iterate_apply]
    exact Set.MapsTo.iterate (fun _ h ↦ hmaps _ _ _ h) n hy
  have hx0 : x ∈ K₀ := by simpa [hroot0] using hx 0
  -- a limit point of the contracted orbit has its whole root orbit in `K₀`
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨z, -, φ, hφ, hφz⟩ := hK₀.tendsto_subseq fun n ↦ hpow n x hx0
  have hall : ∀ r : ℝ, rootG hij r • z ∈ K₀ := by
    intro r
    obtain ⟨m, hm⟩ := exists_int_tendsto hl0 hl1 hτ r
    have hlim : Tendsto (fun n ↦ rootG hij (lam ^ φ n * (m (φ n) * τ)) • (aG s t ^ φ n) • x) atTop
        (𝓝 (rootG hij r • z)) :=
      (((continuous_rootG hij).tendsto r).comp (hm.comp hφ.tendsto_atTop)).smul hφz
    refine hK₀.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [← aG_pow_smul_rootG]
    exact hpow _ _ (hx _)
  obtain ⟨q, hq⟩ := exists_rootG_smul_notMem_K hδ hij z
  -- move the diagonal element to the left of the root element
  have hswap : rootG hij (q.2.2 : ℝ) • aG (q.1 : ℝ) (q.2.1 : ℝ) • z = aG (q.1 : ℝ) (q.2.1 : ℝ) •
      rootG hij (Real.exp (-(ex q.1 q.2.1 i - ex q.1 q.2.1 j)) * q.2.2) • z := by
    rw [smul_smul (aG _ _), aG_mul_rootG, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, mul_smul]
  exact hq (hKδ (hswap ▸ hmaps _ _ _ (hall _)))

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
