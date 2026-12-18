/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.ConvergentSeries

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted `ℓ¹` norms of power series in several variables

For a polyradius `r : Fin n → ℝ` with positive entries, the weighted `ℓ¹` norm of a formal power
series `Φ` over `ℂ` is `‖Φ‖_r = ∑ₘ ‖Φₘ‖ rᵐ`, where `rᵐ = ∏ᵢ rᵢ ^ mᵢ`. The series for which it
is finite form a subring of the formal power series, on which the norm is subadditive and
submultiplicative. This is the setting in which the classical proofs of the Weierstrass division
and preparation theorems are run as contraction arguments.

* Finiteness of `‖Φ‖_r` for some polyradius is equivalent to a Cauchy bound, so a formal power
  series is the Taylor series of a convergent germ at the origin if and only if it has a finite
  weighted `ℓ¹` norm for some polyradius with positive entries.
* A sequence whose consecutive differences decay geometrically in `‖·‖_r` has a limit, with an
  explicit bound on the distance to its terms.

## Main declarations

* `MathlibExt.SeveralComplexVariables.polyradiusWeight`: the weight `rᵐ`.
* `MathlibExt.SeveralComplexVariables.HasL1Bound` and `l1Norm`: finiteness and value of the
  weighted `ℓ¹` norm.
* `MathlibExt.SeveralComplexVariables.l1Norm_mul_le` and `l1Norm_add_le`: submultiplicativity
  and subadditivity; `MathlibExt.SeveralComplexVariables.l1Subring`; `l1Norm_C` and `l1Norm_X`.
* `MathlibExt.SeveralComplexVariables.exists_l1Limit_of_geometric`: sequences with geometrically
  decreasing differences converge, the form of completeness used by contraction arguments.
* `MathlibExt.SeveralComplexVariables.hasCauchyBound_iff_exists_hasL1Bound` and
  `holomorphicGerms.mem_range_taylorMap_iff_exists_hasL1Bound`.

## References

* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Chapter 2, §1.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-! ### Weights -/

/-- The weight `rᵐ = ∏ᵢ rᵢ ^ mᵢ` of the multi-index `m` for the polyradius `r`, written
`m.prod fun i v => r i ^ v`. -/
def polyradiusWeight (r : Fin n → ℝ) (m : Fin n →₀ ℕ) : ℝ :=
  m.prod fun i v => r i ^ v

@[simp]
theorem polyradiusWeight_zero (r : Fin n → ℝ) : polyradiusWeight r 0 = 1 := by
  simp [polyradiusWeight]

theorem polyradiusWeight_add (r : Fin n → ℝ) (a b : Fin n →₀ ℕ) :
    polyradiusWeight r (a + b) = polyradiusWeight r a * polyradiusWeight r b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem polyradiusWeight_eq_prod (r : Fin n → ℝ) (m : Fin n →₀ ℕ) :
    polyradiusWeight r m = ∏ i, r i ^ m i :=
  Finsupp.prod_fintype _ _ fun _ => pow_zero _

theorem polyradiusWeight_pos {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (m : Fin n →₀ ℕ) :
    0 < polyradiusWeight r m :=
  Finset.prod_pos fun i _ => pow_pos (hr i) _

theorem polyradiusWeight_nonneg {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (m : Fin n →₀ ℕ) :
    0 ≤ polyradiusWeight r m :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _

theorem polyradiusWeight_le_of_le {r r' : Fin n → ℝ} (hr' : ∀ i, 0 ≤ r' i)
    (hle : ∀ i, r' i ≤ r i) (m : Fin n →₀ ℕ) : polyradiusWeight r' m ≤ polyradiusWeight r m :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hr' i) _)
    fun i _ => pow_le_pow_left₀ (hr' i) (hle i) _

theorem polyradiusWeight_const (s : ℝ) (m : Fin n →₀ ℕ) :
    polyradiusWeight (fun _ => s) m = s ^ m.degree := by
  rw [polyradiusWeight, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-! ### The weighted `ℓ¹` norm -/

/-- The weighted `ℓ¹` norm `∑ₘ ‖Φₘ‖ rᵐ` of `Φ` is finite. -/
def HasL1Bound (r : Fin n → ℝ) (Φ : MvPowerSeries (Fin n) ℂ) : Prop :=
  Summable fun m => ‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight r m

/-- The weighted `ℓ¹` norm `‖Φ‖_r = ∑ₘ ‖Φₘ‖ rᵐ` (equal to `0` when the series diverges). -/
def l1Norm (r : Fin n → ℝ) (Φ : MvPowerSeries (Fin n) ℂ) : ℝ :=
  ∑' m, ‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight r m

section Basic

variable {r : Fin n → ℝ} {Φ Ψ : MvPowerSeries (Fin n) ℂ}

private theorem term_nonneg (hr : ∀ i, 0 ≤ r i) (Φ : MvPowerSeries (Fin n) ℂ)
    (m : Fin n →₀ ℕ) : 0 ≤ ‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight r m :=
  mul_nonneg (norm_nonneg _) (polyradiusWeight_nonneg hr m)

theorem l1Norm_nonneg (hr : ∀ i, 0 ≤ r i) (Φ : MvPowerSeries (Fin n) ℂ) : 0 ≤ l1Norm r Φ :=
  tsum_nonneg (term_nonneg hr Φ)

theorem hasL1Bound_of_finite_support {s : Finset (Fin n →₀ ℕ)}
    (hΦ : ∀ m ∉ s, MvPowerSeries.coeff m Φ = 0) (r : Fin n → ℝ) : HasL1Bound r Φ :=
  summable_of_ne_finset_zero fun m hm => by rw [hΦ m hm, norm_zero, zero_mul]

theorem hasL1Bound_zero (r : Fin n → ℝ) : HasL1Bound r (0 : MvPowerSeries (Fin n) ℂ) :=
  hasL1Bound_of_finite_support (s := ∅) (fun _ _ => map_zero _) r

theorem hasL1Bound_C (a : ℂ) (r : Fin n → ℝ) : HasL1Bound r (MvPowerSeries.C a) :=
  hasL1Bound_of_finite_support (s := {0})
    (fun m hm => by rw [MvPowerSeries.coeff_C, ite_eq_right (by simpa using hm)]) r

theorem hasL1Bound_one (r : Fin n → ℝ) : HasL1Bound r (1 : MvPowerSeries (Fin n) ℂ) := by
  simpa using hasL1Bound_C 1 r

theorem HasL1Bound.add (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (hΨ : HasL1Bound r Ψ) :
    HasL1Bound r (Φ + Ψ) :=
  Summable.of_nonneg_of_le (term_nonneg hr _)
    (fun m => by
      rw [map_add, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (polyradiusWeight_nonneg hr m))
    (Summable.add hΦ hΨ)

theorem HasL1Bound.neg (hΦ : HasL1Bound r Φ) : HasL1Bound r (-Φ) := by
  simpa [HasL1Bound] using hΦ

theorem HasL1Bound.sub (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (hΨ : HasL1Bound r Ψ) :
    HasL1Bound r (Φ - Ψ) := by
  rw [sub_eq_add_neg]
  exact hΦ.add hr hΨ.neg

theorem norm_coeff_mul_polyradiusWeight_le_l1Norm (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ)
    (m : Fin n →₀ ℕ) : ‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight r m ≤ l1Norm r Φ :=
  hΦ.le_tsum m fun j _ => term_nonneg hr Φ j

theorem norm_coeff_le_l1Norm_div (hr : ∀ i, 0 < r i) (hΦ : HasL1Bound r Φ) (m : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff m Φ‖ ≤ l1Norm r Φ / polyradiusWeight r m := by
  rw [le_div_iff₀ (polyradiusWeight_pos hr m)]
  exact norm_coeff_mul_polyradiusWeight_le_l1Norm (fun i => (hr i).le) hΦ m

theorem l1Norm_eq_zero_iff (hr : ∀ i, 0 < r i) (hΦ : HasL1Bound r Φ) :
    l1Norm r Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h => MvPowerSeries.ext fun m => ?_, fun h => by simp [h, l1Norm]⟩
  have hle := norm_coeff_le_l1Norm_div hr hΦ m
  rw [h, zero_div] at hle
  simpa using norm_le_zero_iff.1 hle

theorem l1Norm_add_le (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (hΨ : HasL1Bound r Ψ) :
    l1Norm r (Φ + Ψ) ≤ l1Norm r Φ + l1Norm r Ψ := by
  rw [l1Norm, l1Norm, l1Norm, ← Summable.tsum_add hΦ hΨ]
  refine Summable.tsum_le_tsum (fun m => ?_) (hΦ.add hr hΨ) (Summable.add hΦ hΨ)
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (polyradiusWeight_nonneg hr m)

@[simp]
theorem l1Norm_neg (r : Fin n → ℝ) (Φ : MvPowerSeries (Fin n) ℂ) : l1Norm r (-Φ) = l1Norm r Φ := by
  simp [l1Norm]

@[simp]
theorem l1Norm_C (a : ℂ) (r : Fin n → ℝ) : l1Norm r (MvPowerSeries.C a) = ‖a‖ := by
  classical
  rw [l1Norm, tsum_eq_single 0 fun m hm => by rw [MvPowerSeries.coeff_C, ite_eq_right hm, norm_zero,
    zero_mul], MvPowerSeries.coeff_C, ite_eq_left rfl, polyradiusWeight_zero, mul_one]

@[simp]
theorem l1Norm_one (r : Fin n → ℝ) : l1Norm r (1 : MvPowerSeries (Fin n) ℂ) = 1 := by
  simpa using l1Norm_C 1 r

theorem hasL1Bound_X (i : Fin n) (r : Fin n → ℝ) :
    HasL1Bound r (MvPowerSeries.X i : MvPowerSeries (Fin n) ℂ) :=
  hasL1Bound_of_finite_support (s := {Finsupp.single i 1})
    (fun m hm => by rw [MvPowerSeries.coeff_X, ite_eq_right (by simpa using hm)]) r

@[simp]
theorem l1Norm_X (i : Fin n) (r : Fin n → ℝ) :
    l1Norm r (MvPowerSeries.X i : MvPowerSeries (Fin n) ℂ) = r i := by
  classical
  rw [l1Norm, tsum_eq_single (Finsupp.single i 1) fun m hm => by
    rw [MvPowerSeries.coeff_X, ite_eq_right hm, norm_zero, zero_mul], MvPowerSeries.coeff_X,
    ite_eq_left rfl, norm_one, one_mul, polyradiusWeight,
    Finsupp.prod_single_index (h := fun i v => r i ^ v) (pow_zero _), pow_one]

private theorem summable_pair (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (hΨ : HasL1Bound r Ψ) :
    Summable fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
      (‖MvPowerSeries.coeff p.1 Φ‖ * polyradiusWeight r p.1) *
        (‖MvPowerSeries.coeff p.2 Ψ‖ * polyradiusWeight r p.2) :=
  Summable.mul_of_nonneg hΦ hΨ (term_nonneg hr Φ) (term_nonneg hr Ψ)

private theorem sum_norm_coeff_mul_le (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ)
    (hΨ : HasL1Bound r Ψ) (F : Finset (Fin n →₀ ℕ)) :
    ∑ m ∈ F, ‖MvPowerSeries.coeff m (Φ * Ψ)‖ * polyradiusWeight r m ≤
      l1Norm r Φ * l1Norm r Ψ := by
  classical
  have hterm : ∀ m : Fin n →₀ ℕ, ‖MvPowerSeries.coeff m (Φ * Ψ)‖ * polyradiusWeight r m ≤
      ∑ p ∈ Finset.antidiagonal m, (‖MvPowerSeries.coeff p.1 Φ‖ * polyradiusWeight r p.1) *
        (‖MvPowerSeries.coeff p.2 Ψ‖ * polyradiusWeight r p.2) := by
    intro m
    rw [MvPowerSeries.coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (polyradiusWeight_nonneg hr m)).trans
      (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [norm_mul, ← Finset.mem_antidiagonal.1 hp, polyradiusWeight_add]
    ring
  have hdisj : (F : Set (Fin n →₀ ℕ)).PairwiseDisjoint fun m => Finset.antidiagonal m := by
    intro m _ m' _ hne
    refine Finset.disjoint_left.2 fun p hpm hpm' => hne ?_
    exact (Finset.mem_antidiagonal.1 hpm).symm.trans (Finset.mem_antidiagonal.1 hpm')
  calc ∑ m ∈ F, ‖MvPowerSeries.coeff m (Φ * Ψ)‖ * polyradiusWeight r m
      ≤ ∑ m ∈ F, ∑ p ∈ Finset.antidiagonal m,
          (‖MvPowerSeries.coeff p.1 Φ‖ * polyradiusWeight r p.1) *
            (‖MvPowerSeries.coeff p.2 Ψ‖ * polyradiusWeight r p.2) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = ∑ p ∈ F.biUnion fun m => Finset.antidiagonal m,
          (‖MvPowerSeries.coeff p.1 Φ‖ * polyradiusWeight r p.1) *
            (‖MvPowerSeries.coeff p.2 Ψ‖ * polyradiusWeight r p.2) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
          (‖MvPowerSeries.coeff p.1 Φ‖ * polyradiusWeight r p.1) *
            (‖MvPowerSeries.coeff p.2 Ψ‖ * polyradiusWeight r p.2) :=
        (summable_pair hr hΦ hΨ).sum_le_tsum _ fun p _ =>
          mul_nonneg (term_nonneg hr Φ p.1) (term_nonneg hr Ψ p.2)
    _ = l1Norm r Φ * l1Norm r Ψ := (hΦ.tsum_mul_tsum hΨ (summable_pair hr hΦ hΨ)).symm

theorem HasL1Bound.mul (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (hΨ : HasL1Bound r Ψ) :
    HasL1Bound r (Φ * Ψ) :=
  summable_of_sum_le (term_nonneg hr _) (sum_norm_coeff_mul_le hr hΦ hΨ)

/-- For a polyradius `r` with nonnegative entries and series `Φ`, `Ψ` of finite weighted `ℓ¹` norm,
`‖Φ Ψ‖_r ≤ ‖Φ‖_r ‖Ψ‖_r`. -/
theorem l1Norm_mul_le (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (hΨ : HasL1Bound r Ψ) :
    l1Norm r (Φ * Ψ) ≤ l1Norm r Φ * l1Norm r Ψ :=
  (hΦ.mul hr hΨ).tsum_le_of_sum_le (sum_norm_coeff_mul_le hr hΦ hΨ)

theorem HasL1Bound.pow (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (k : ℕ) :
    HasL1Bound r (Φ ^ k) := by
  induction k with
  | zero => simpa using hasL1Bound_one r
  | succ k ih => rw [pow_succ]; exact ih.mul hr hΦ

theorem l1Norm_pow_le (hr : ∀ i, 0 ≤ r i) (hΦ : HasL1Bound r Φ) (k : ℕ) :
    l1Norm r (Φ ^ k) ≤ l1Norm r Φ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (l1Norm_mul_le hr (hΦ.pow hr k) hΦ).trans
      (mul_le_mul_of_nonneg_right ih (l1Norm_nonneg hr Φ))

theorem hasL1Bound_finset_sum {ι : Type*} (s : Finset ι) {v : ι → MvPowerSeries (Fin n) ℂ}
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i ∈ s, HasL1Bound r (v i)) : HasL1Bound r (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasL1Bound_zero r
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hv a (Finset.mem_insert_self a s)).add hr
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

theorem l1Norm_finset_sum_le {ι : Type*} (s : Finset ι) {v : ι → MvPowerSeries (Fin n) ℂ}
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i ∈ s, HasL1Bound r (v i)) :
    l1Norm r (∑ i ∈ s, v i) ≤ ∑ i ∈ s, l1Norm r (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [l1Norm]
  | insert a s has ih =>
    have hs : ∀ i ∈ s, HasL1Bound r (v i) := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (l1Norm_add_le hr (hv a (Finset.mem_insert_self a s))
      (hasL1Bound_finset_sum s hr hs)).trans (add_le_add le_rfl (ih hs))

/-- Shrinking a polyradius with nonnegative entries keeps the weighted `ℓ¹` norm finite. -/
theorem HasL1Bound.mono {r' : Fin n → ℝ} (hr' : ∀ i, 0 ≤ r' i) (hle : ∀ i, r' i ≤ r i)
    (hΦ : HasL1Bound r Φ) : HasL1Bound r' Φ :=
  Summable.of_nonneg_of_le (term_nonneg hr' Φ)
    (fun m => mul_le_mul_of_nonneg_left (polyradiusWeight_le_of_le hr' hle m) (norm_nonneg _)) hΦ

/-- Shrinking a polyradius with nonnegative entries does not increase the weighted `ℓ¹` norm of a
series of finite norm. -/
theorem l1Norm_le_of_le {r' : Fin n → ℝ} (hr' : ∀ i, 0 ≤ r' i) (hle : ∀ i, r' i ≤ r i)
    (hΦ : HasL1Bound r Φ) : l1Norm r' Φ ≤ l1Norm r Φ :=
  (hΦ.mono hr' hle).tsum_le_tsum
    (fun m => mul_le_mul_of_nonneg_left (polyradiusWeight_le_of_le hr' hle m) (norm_nonneg _)) hΦ

/-- If `r'` has nonnegative entries, `Φ` has finite weighted `ℓ¹` norm for `r`, and on the support
of `Φ` the weights for `r'` are at most `K` times those for `r`, then `Φ` has finite norm for `r'`
and `‖Φ‖_{r'} ≤ K ‖Φ‖_r`. -/
theorem l1Norm_le_of_polyradiusWeight_le {r' : Fin n → ℝ} (hr' : ∀ i, 0 ≤ r' i)
    (hΦ : HasL1Bound r Φ) {K : ℝ}
    (hK : ∀ m, MvPowerSeries.coeff m Φ ≠ 0 → polyradiusWeight r' m ≤ K * polyradiusWeight r m) :
    HasL1Bound r' Φ ∧ l1Norm r' Φ ≤ K * l1Norm r Φ := by
  have hterm : ∀ m, ‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight r' m ≤
      K * (‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight r m) := by
    intro m
    by_cases hm : MvPowerSeries.coeff m Φ = 0
    · simp [hm]
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hK m hm) (norm_nonneg _)
  have hΦ' : HasL1Bound r' Φ := Summable.of_nonneg_of_le (term_nonneg hr' Φ) hterm (hΦ.mul_left K)
  exact ⟨hΦ', (hΦ'.tsum_le_tsum hterm (hΦ.mul_left K)).trans_eq tsum_mul_left⟩

end Basic

/-- For a polyradius with nonnegative entries, the power series with finite weighted `ℓ¹` norm form
a subring. -/
def l1Subring (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) : Subring (MvPowerSeries (Fin n) ℂ) where
  carrier := {Φ | HasL1Bound r Φ}
  zero_mem' := hasL1Bound_zero r
  one_mem' := hasL1Bound_one r
  add_mem' hΦ hΨ := HasL1Bound.add hr hΦ hΨ
  mul_mem' hΦ hΨ := HasL1Bound.mul hr hΦ hΨ
  neg_mem' hΦ := HasL1Bound.neg hΦ

/-! ### Sequences with geometrically decreasing differences -/

private theorem exists_l1Limit_of_geometric_aux {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (u : ℕ → MvPowerSeries (Fin n) ℂ) (hu : ∀ k, HasL1Bound r (u k)) {C θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hdiff : ∀ k, l1Norm r (u (k + 1) - u k) ≤ C * θ ^ k) :
    ∃ Φ : MvPowerSeries (Fin n) ℂ, HasL1Bound r Φ ∧
      ∀ K : ℕ, HasL1Bound r (Φ - u K) ∧ l1Norm r (Φ - u K) ≤ C * θ ^ K / (1 - θ) := by
  classical
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hdiffL1 : ∀ k, HasL1Bound r (u (k + 1) - u k) := fun k => (hu _).sub hr0 (hu _)
  set d : ℕ → MvPowerSeries (Fin n) ℂ := fun k => u (k + 1) - u k
  have hsumm : ∀ m, Summable fun k => MvPowerSeries.coeff m (d k) := by
    intro m
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hθ0 hθ1).mul_left
      (C / polyradiusWeight r m)) fun k => ?_
    calc ‖MvPowerSeries.coeff m (d k)‖ ≤ l1Norm r (d k) / polyradiusWeight r m :=
          norm_coeff_le_l1Norm_div hr (hdiffL1 k) m
      _ ≤ C * θ ^ k / polyradiusWeight r m :=
          div_le_div_of_nonneg_right (hdiff k) (polyradiusWeight_nonneg hr0 m)
      _ = C / polyradiusWeight r m * θ ^ k := by ring
  set Φ : MvPowerSeries (Fin n) ℂ := fun m => MvPowerSeries.coeff m (u 0) +
    ∑' k, MvPowerSeries.coeff m (d k)
  have hshift : ∀ P K, u (P + K) - u K = ∑ k ∈ Finset.range P, d (k + K) := by
    intro P K
    induction P with
    | zero => simp
    | succ P ih =>
      rw [Finset.sum_range_succ, ← ih, show P + 1 + K = P + K + 1 by omega]
      simp only [d]
      abel
  have htail : ∀ K m, MvPowerSeries.coeff m (Φ - u K) =
      ∑' k, MvPowerSeries.coeff m (d (k + K)) := by
    intro K m
    have h1 := (hsumm m).sum_add_tsum_nat_add K
    have h2 : MvPowerSeries.coeff m (u K) = MvPowerSeries.coeff m (u 0) +
        ∑ k ∈ Finset.range K, MvPowerSeries.coeff m (d k) := by
      have := congrArg (MvPowerSeries.coeff m) (hshift K 0)
      simp only [add_zero, map_sub, map_sum] at this
      rw [← this]
      ring
    change MvPowerSeries.coeff m (u 0) + ∑' k, MvPowerSeries.coeff m (d k) -
      MvPowerSeries.coeff m (u K) = _
    rw [h2, ← h1]
    ring
  have hgeom : ∀ P, ∑ k ∈ Finset.range P, θ ^ k ≤ 1 / (1 - θ) := fun P => by
    rw [geom_sum_eq hθ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ0 P]) (by linarith)
  have hfin : ∀ (F : Finset (Fin n →₀ ℕ)) (K : ℕ),
      ∑ m ∈ F, ‖MvPowerSeries.coeff m (Φ - u K)‖ * polyradiusWeight r m ≤
        C * θ ^ K / (1 - θ) := by
    intro F K
    have hlim : Tendsto (fun P => ∑ m ∈ F,
        ‖MvPowerSeries.coeff m (u (P + K) - u K)‖ * polyradiusWeight r m) atTop
        (𝓝 (∑ m ∈ F, ‖MvPowerSeries.coeff m (Φ - u K)‖ * polyradiusWeight r m)) := by
      refine tendsto_finsetSum _ fun m _ => (Tendsto.norm ?_).mul_const _
      rw [htail K m]
      simp only [hshift, map_sum]
      exact ((summable_nat_add_iff K).2 (hsumm m)).hasSum.tendsto_sum_nat
    refine le_of_tendsto' hlim fun P => ?_
    calc ∑ m ∈ F, ‖MvPowerSeries.coeff m (u (P + K) - u K)‖ * polyradiusWeight r m
        ≤ l1Norm r (u (P + K) - u K) :=
          ((hu _).sub hr0 (hu _)).sum_le_tsum F fun m _ => term_nonneg hr0 _ m
      _ ≤ ∑ k ∈ Finset.range P, l1Norm r (d (k + K)) := by
          rw [hshift]
          exact l1Norm_finset_sum_le _ hr0 fun k _ => hdiffL1 _
      _ ≤ ∑ k ∈ Finset.range P, C * θ ^ K * θ ^ k :=
          Finset.sum_le_sum fun k _ => (hdiff _).trans_eq (by rw [pow_add]; ring)
      _ = C * θ ^ K * ∑ k ∈ Finset.range P, θ ^ k := by rw [Finset.mul_sum]
      _ ≤ C * θ ^ K * (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left (hgeom P) (mul_nonneg hC (pow_nonneg hθ0 K))
      _ = C * θ ^ K / (1 - θ) := by rw [mul_one_div]
  have hK : ∀ K, HasL1Bound r (Φ - u K) := fun K =>
    summable_of_sum_le (term_nonneg hr0 _) fun F => hfin F K
  refine ⟨Φ, by simpa using (hK 0).add hr0 (hu 0), fun K => ⟨hK K, ?_⟩⟩
  exact (hK K).tsum_le_of_sum_le fun F => hfin F K

/-- **Sequences with geometric differences converge.** For a polyradius `r` with positive entries,
if the consecutive differences of a sequence of power series with finite weighted `ℓ¹` norm satisfy
`‖u (k + 1) - u k‖_r ≤ C θ ^ k` with `θ < 1`, the sequence has a limit `Φ` with finite norm and
`‖Φ - u K‖_r ≤ C θ ^ K / (1 - θ)` for every `K`. -/
theorem exists_l1Limit_of_geometric {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (u : ℕ → MvPowerSeries (Fin n) ℂ) (hu : ∀ k, HasL1Bound r (u k)) {C θ : ℝ}
    (hθ1 : θ < 1) (hdiff : ∀ k, l1Norm r (u (k + 1) - u k) ≤ C * θ ^ k) :
    ∃ Φ : MvPowerSeries (Fin n) ℂ, HasL1Bound r Φ ∧
      ∀ K : ℕ, HasL1Bound r (Φ - u K) ∧ l1Norm r (Φ - u K) ≤ C * θ ^ K / (1 - θ) := by
  rcases sign_cases_of_C_mul_pow_nonneg
      (fun k => (l1Norm_nonneg (fun i => (hr i).le) _).trans (hdiff k)) with rfl | ⟨hC, hθ0⟩
  · obtain ⟨Φ, hΦ, hK⟩ := exists_l1Limit_of_geometric_aux hr u hu (C := 0) (θ := 0) le_rfl
      zero_lt_one le_rfl (fun k => (hdiff k).trans (by simp))
    exact ⟨Φ, hΦ, fun K => ⟨(hK K).1, (hK K).2.trans (by simp)⟩⟩
  · exact exists_l1Limit_of_geometric_aux hr u hu hθ0 hθ1 hC.le hdiff

/-! ### Comparison with Cauchy bounds -/

theorem HasL1Bound.hasCauchyBound {Φ : MvPowerSeries (Fin n) ℂ} {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hΦ : HasL1Bound r Φ) : HasCauchyBound Φ := by
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ r i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r,
        (Finset.lt_inf'_iff _).2 fun i _ => hr i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨l1Norm r Φ, ρ, hρ, fun m => ?_⟩
  calc ‖MvPowerSeries.coeff m Φ‖ * ρ ^ m.degree
      = ‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight (fun _ => ρ) m := by
        rw [polyradiusWeight_const]
    _ ≤ ‖MvPowerSeries.coeff m Φ‖ * polyradiusWeight r m :=
        mul_le_mul_of_nonneg_left (polyradiusWeight_le_of_le (fun _ => hρ.le) hρr m)
          (norm_nonneg _)
    _ ≤ l1Norm r Φ := norm_coeff_mul_polyradiusWeight_le_l1Norm (fun i => (hr i).le) hΦ m

/-- The multi-indices of total degree `k` in `n` variables number at most `(k + 1) ^ n`. -/
private theorem card_filter_degree_le (F : Finset (Fin n →₀ ℕ)) (k : ℕ) :
    (F.filter fun m => m.degree = k).card ≤ (k + 1) ^ n := by
  classical
  have h := Finset.card_le_card_of_injOn (fun m i _ => m i)
    (s := F.filter fun m => m.degree = k)
    (t := Finset.univ.pi fun _ : Fin n => Finset.range (k + 1))
    (fun m hm => by
      rw [Finset.mem_coe, Finset.mem_pi]
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff, ← (Finset.mem_filter.1 hm).2]
      exact Finsupp.le_degree i m)
    (fun m₁ _ m₂ _ h => Finsupp.ext fun i => congrFun (congrFun h i) (Finset.mem_univ i))
  rwa [Finset.card_pi, Finset.prod_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin] at h

private theorem summable_half_pow_degree :
    Summable fun m : Fin n →₀ ℕ => (1 / 2 : ℝ) ^ m.degree := by
  classical
  have hpoly : Summable fun k : ℕ => ((k : ℝ) + 1) ^ n * (1 / 2 : ℝ) ^ k := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n (r := 1 / 2) (by norm_num)
    have h1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ n * (1 / 2 : ℝ) ^ (k + 1) :=
      (summable_nat_add_iff 1).2 h
    refine (h1.mul_left 2).congr fun k => ?_
    push_cast
    ring
  refine summable_of_sum_le (fun m => by positivity)
    (c := ∑' k : ℕ, ((k : ℝ) + 1) ^ n * (1 / 2 : ℝ) ^ k) fun F => ?_
  have hmaps : ∀ m ∈ F, m.degree ∈ Finset.range (F.sup Finsupp.degree + 1) := fun m hm =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (hpoly.sum_le_tsum _ fun k _ => by positivity)
  rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2], Finset.sum_const,
    nsmul_eq_mul]
  gcongr
  exact_mod_cast card_filter_degree_le F k

theorem HasCauchyBound.exists_hasL1Bound {Φ : MvPowerSeries (Fin n) ℂ}
    (h : HasCauchyBound Φ) : ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ HasL1Bound r Φ := by
  obtain ⟨C, r, hr, hbound⟩ := h
  refine ⟨fun _ => r / 2, fun _ => by positivity, ?_⟩
  refine Summable.of_nonneg_of_le (term_nonneg (fun _ => by positivity) Φ) (fun m => ?_)
    (summable_half_pow_degree.mul_left C)
  rw [polyradiusWeight_const, div_pow, ← mul_div_assoc, div_eq_mul_one_div _ ((2 : ℝ) ^ _),
    one_div_pow]
  exact mul_le_mul_of_nonneg_right (hbound m) (by positivity)

/-- A power series has a Cauchy bound if and only if it has a finite weighted `ℓ¹` norm for some
polyradius with positive entries. -/
theorem hasCauchyBound_iff_exists_hasL1Bound {Φ : MvPowerSeries (Fin n) ℂ} :
    HasCauchyBound Φ ↔ ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ HasL1Bound r Φ :=
  ⟨HasCauchyBound.exists_hasL1Bound, fun ⟨_, hr, h⟩ => h.hasCauchyBound hr⟩

/-- The Taylor series of convergent germs are the power series with a finite weighted `ℓ¹` norm
for some polyradius with positive entries. -/
theorem holomorphicGerms.mem_range_taylorMap_iff_exists_hasL1Bound
    {Φ : MvPowerSeries (Fin n) ℂ} :
    Φ ∈ (holomorphicGerms.taylorMap (n := n)).range ↔
      ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ HasL1Bound r Φ := by
  rw [holomorphicGerms.mem_range_taylorMap_iff, hasCauchyBound_iff_exists_hasL1Bound]

end MathlibExt.SeveralComplexVariables
