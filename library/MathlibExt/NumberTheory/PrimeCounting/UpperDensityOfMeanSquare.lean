/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL
public import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression

/-!
# Upper density from mean-square bounds of prime sums

* `MetaMathlibExt.UpperDensityOfMeanSquare.upperDensityLE_of_meanSquare`: if finitely many
  nonnegative `b_j` satisfy `∑_{p ∤ N} b_j(p) p^{-s} ≤ log (1/(s-1)) + O(1)`, the primes with
  `∑_j b_j(p) > c` have upper Dirichlet density at most `|ι|/c`.
-/

@[expose] public section

open Filter Topology
open MetaMathlibExt.UniformBoundModL MetaMathlibExt.NumberTheory.PrimeCounting

namespace MetaMathlibExt.UpperDensityOfMeanSquare

/-- `-log (s - 1) → ∞` as `s → 1⁺`. -/
theorem tendsto_neg_log_sub_one :
    Tendsto (fun s : ℝ ↦ -Real.log (s - 1)) (𝓝[>] 1) atTop := by
  have h0 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.2 (show (1 : ℝ) < x from hx)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)

/-- There is `C₀` with `-log (s - 1) - C₀ ≤ ∑_p p^{-s}`, the sum over all primes, for every `s`
close enough to `1` with `s > 1`. -/
theorem exists_le_primeSum : ∃ C₀ : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
    -Real.log (s - 1) - C₀ ≤ ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-s) := by
  obtain ⟨hS, -⟩ := prime_sums_near_one
  obtain ⟨C, hC⟩ := hS.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs, norm_one, mul_one, one_div, Real.log_inv] at hs
  linarith [(abs_le.1 hs).1]

/-- **Upper density from mean-square bounds.** Let `N` be a natural number and `b_j : ℕ → ℝ`, `j` in
a finite type `ι`, with `b_j(n) ≥ 0` for every `j` and every natural number `n`, such that for each
`j` the sum `∑_{p ∤ N} b_j(p) p^{-s}` over the primes `p ∤ N` converges for every `s > 1` and is at
most `-log (s - 1) + C_j` for some constant `C_j` and every `s > 1` close enough to `1`. Then for
`c > 0` the set of primes `p ∤ N` with `∑_j b_j(p) > c` has upper Dirichlet density at most
`|ι|/c`, in the sense of `UpperDensityLE`: for every `η' > |ι|/c`,
`(∑_{p ∈ X} p^{-s}) / (∑_p p^{-s}) ≤ η'`, both sums over primes, for every `s > 1` close enough
to `1`, where `X` is that set.

This is the density argument of Deligne–Serre's Proposition 5.5, applied there to
`b_σ(p) = |σ(a_p)|²` for the embeddings `σ` of the field of the eigenvalues, measured against
`∑_p p^{-s} = log (1/(s-1)) + O(1)` (`prime_sums_near_one`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 5.5 and its proof, pp. 519–520. -/
theorem upperDensityLE_of_meanSquare {ι : Type*} [Fintype ι] (N : ℕ) (b : ι → ℕ → ℝ)
    (hb : ∀ j p, 0 ≤ b j p)
    (hsum : ∀ j, ∀ s : ℝ, 1 < s →
      Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦ b j p * ((p : ℕ) : ℝ) ^ (-s))
    (hR : ∀ j, ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, b j p * ((p : ℕ) : ℝ) ^ (-s) ≤ -Real.log (s - 1) + C)
    {c : ℝ} (hc : 0 < c) :
    UpperDensityLE {p : ℕ | ¬p ∣ N ∧ c < ∑ j, b j p} (Fintype.card ι / c) := by
  classical
  choose C hC using hR
  set r : ℝ := (Fintype.card ι : ℝ)
  set X : Set ℕ := {p : ℕ | ¬p ∣ N ∧ c < ∑ j, b j p}
  set D : ℝ := ∑ j, C j
  obtain ⟨C₀, hC₀⟩ := exists_le_primeSum
  intro η' hη'
  have hgap : 0 < η' - r / c := sub_pos.2 hη'
  set K₁ : ℝ := max ((D / c + η' * C₀) / (η' - r / c)) (C₀ + 1)
  filter_upwards [tendsto_neg_log_sub_one.eventually (eventually_ge_atTop K₁), hC₀,
    eventually_all.2 hC, self_mem_nhdsWithin] with s hL hS hCs hs1
  have hs1 : (1 : ℝ) < s := hs1
  set L := -Real.log (s - 1)
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s) := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  -- the numerator, through indicator functions on `ℕ`
  set fX : ℕ → ℝ := ({p : ℕ | p.Prime ∧ p ∈ X} : Set ℕ).indicator fun n ↦ (n : ℝ) ^ (-s)
  set gj : ι → ℕ → ℝ := fun j ↦ ({p : ℕ | p.Prime ∧ ¬p ∣ N} : Set ℕ).indicator
    fun n ↦ b j n * (n : ℝ) ^ (-s)
  have hfX : Summable fX := (Real.summable_nat_rpow.2 (neg_lt_neg hs1)).indicator _
  have hgj : ∀ j, Summable (gj j) := fun j ↦ (summable_subtype_iff_indicator).1 (hsum j s hs1)
  have hle : ∀ n, c * fX n ≤ ∑ j, gj j n := fun n ↦ by
    by_cases hn : n ∈ ({p : ℕ | p.Prime ∧ p ∈ X} : Set ℕ)
    · have hn' : n ∈ ({p : ℕ | p.Prime ∧ ¬p ∣ N} : Set ℕ) := ⟨hn.1, hn.2.1⟩
      simp only [fX, gj, Set.indicator_of_mem hn, Set.indicator_of_mem hn', ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hn.2.2.le (hnn n)
    · simp only [fX, Set.indicator_of_notMem hn, mul_zero]
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hN : n ∈ ({p : ℕ | p.Prime ∧ ¬p ∣ N} : Set ℕ)
      · simp only [gj, Set.indicator_of_mem hN]
        exact mul_nonneg (hb j n) (hnn n)
      · simp only [gj, Set.indicator_of_notMem hN, le_refl]
  have hnum : c * ∑' p : {p : ℕ // p.Prime ∧ p ∈ X}, ((p : ℕ) : ℝ) ^ (-s) ≤ r * L + D := by
    have h1 : ∑' p : {p : ℕ // p.Prime ∧ p ∈ X}, ((p : ℕ) : ℝ) ^ (-s) = ∑' n, fX n :=
      tsum_subtype ({p : ℕ | p.Prime ∧ p ∈ X} : Set ℕ) (fun n : ℕ ↦ (n : ℝ) ^ (-s))
    have h2 : ∀ j, ∑' n, gj j n =
        ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, b j p * ((p : ℕ) : ℝ) ^ (-s) := fun j ↦
      (tsum_subtype ({p : ℕ | p.Prime ∧ ¬p ∣ N} : Set ℕ) fun n : ℕ ↦ b j n * (n : ℝ) ^ (-s)).symm
    rw [h1, ← tsum_mul_left]
    calc ∑' n, c * fX n ≤ ∑' n, ∑ j, gj j n :=
          Summable.tsum_le_tsum hle (hfX.mul_left c) (summable_sum fun j _ ↦ hgj j)
      _ = ∑ j, ∑' n, gj j n := Summable.tsum_finsetSum fun j _ ↦ hgj j
      _ ≤ ∑ j, (L + C j) := Finset.sum_le_sum fun j _ ↦ (h2 j).trans_le (hCs j)
      _ = r * L + D := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
  -- the ratio
  have hLK : K₁ ≤ L := hL
  have hSpos : 0 < ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-s) := by
    linarith [le_max_right ((D / c + η' * C₀) / (η' - r / c)) (C₀ + 1)]
  have hK₀ : (D / c + η' * C₀) / (η' - r / c) ≤ L := (le_max_left _ _).trans hLK
  rw [div_le_iff₀ hgap] at hK₀
  rw [primeRatio, div_le_iff₀ hSpos]
  have hnum' : ∑' p : {p : ℕ // p.Prime ∧ p ∈ X}, ((p : ℕ) : ℝ) ^ (-s) ≤ (r * L + D) / c := by
    rw [le_div_iff₀ hc, mul_comm]; exact hnum
  calc ∑' p : {p : ℕ // p.Prime ∧ p ∈ X}, ((p : ℕ) : ℝ) ^ (-s) ≤ (r * L + D) / c := hnum'
    _ = r / c * L + D / c := by field_simp
    _ ≤ η' * (L - C₀) := by nlinarith
    _ ≤ η' * ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (by linarith [hgap, (div_nonneg (Nat.cast_nonneg (Fintype.card ι)) hc.le :
            (0:ℝ) ≤ r / c)])

end MetaMathlibExt.UpperDensityOfMeanSquare
