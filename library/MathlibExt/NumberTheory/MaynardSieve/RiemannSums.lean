/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.MaynardSieve.Weights
public import Mathlib.Topology.EMetricSpace.Lipschitz
import MathlibExt.NumberTheory.MaynardSieve.TotientSums
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Riemann sums over Maynard's simplex

A Lipschitz profile is a function on `ℝ^k` that vanishes off the open simplex
`{tᵢ > 0, ∑ tᵢ < 1}` and is Lipschitz on it up to the boundary. For weights `a(n) ≥ 0` with
`∑_{n ≤ M} a(n) = c log M + O(1)`, sums of `∏ a(uᵢ)` against a Lipschitz profile at the points
`log uᵢ / log R` converge, after division by `(c log R)^k`, to the integral of the profile.

## Main results

* `isLipschitzProfile_of_contDiff`: continuously differentiable functions, cut off at the open
  simplex, are Lipschitz profiles.
* `exists_abs_sum_profile_insertNth_sub_le`: the sum over one coordinate, with an error uniform
  in the other coordinates.
* `IsLipschitzProfile.marginal`: integrating out a coordinate of a Lipschitz profile gives a
  Lipschitz profile.
* `tendsto_sum_prod_mul_profile`: convergence of the sums over all coordinates.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology
open MathlibExt.NumberTheory.GPYMaynard

/-- A Lipschitz profile on `ℝ^k`: a function that vanishes off the open simplex `{tᵢ > 0, ∑ tᵢ < 1}`
and agrees there with a function that is Lipschitz on the closed simplex. -/
def IsLipschitzProfile (k : ℕ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  ∃ (P : (Fin k → ℝ) → ℝ) (L : NNReal), LipschitzOnWith L P (maynardSimplex k) ∧
    ∀ x, F x = if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then P x else 0

/-- **Points of the closed simplex have sup norm at most `1`.** -/
private theorem mem_maynardSimplex_norm_le {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ maynardSimplex k) :
    ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    _ ≤ 1 := hx.2

/-- **The origin lies in the closed simplex.** -/
private theorem zero_mem_maynardSimplex (k : ℕ) : (0 : Fin k → ℝ) ∈ maynardSimplex k :=
  ⟨fun _ => le_rfl, by simp⟩

/-- **A function Lipschitz on the closed simplex is bounded there by `|P 0| + L`.** -/
private theorem exists_bound_of_lipschitzOn {k : ℕ} {P : (Fin k → ℝ) → ℝ} {L : NNReal}
    (hP : LipschitzOnWith L P (maynardSimplex k)) :
    ∀ x ∈ maynardSimplex k, |P x| ≤ |P 0| + L := by
  intro x hx
  have h := hP.dist_le_mul x hx 0 (zero_mem_maynardSimplex k)
  rw [dist_zero_right, Real.dist_eq] at h
  have hn := mem_maynardSimplex_norm_le hx
  have : |P x| - |P 0| ≤ |P x - P 0| := abs_sub_abs_le_abs_sub _ _
  have : (L : ℝ) * ‖x‖ ≤ L := by
    calc (L : ℝ) * ‖x‖ ≤ L * 1 := by gcongr
      _ = L := mul_one _
  linarith

theorem IsLipschitzProfile.sq {k : ℕ} {F : (Fin k → ℝ) → ℝ} (hF : IsLipschitzProfile k F) :
    IsLipschitzProfile k (fun x => F x ^ 2) := by
  obtain ⟨P, L, hP, hFP⟩ := hF
  set M : ℝ := |P 0| + L with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨fun x => P x ^ 2, (⟨2 * M * L, by positivity⟩ : NNReal), ?_, fun x => ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hx' := exists_bound_of_lipschitzOn hP x hx
    have hy' := exists_bound_of_lipschitzOn hP y hy
    have hxy := hP.dist_le_mul x hx y hy
    rw [Real.dist_eq] at hxy ⊢
    have e : P x ^ 2 - P y ^ 2 = (P x - P y) * (P x + P y) := by ring
    rw [e, abs_mul]
    have hs : |P x + P y| ≤ 2 * M := by
      have := abs_add_le (P x) (P y)
      linarith
    calc |P x - P y| * |P x + P y| ≤ (L * dist x y) * (2 * M) := by
          exact mul_le_mul hxy hs (abs_nonneg _) (by positivity)
      _ = 2 * M * L * dist x y := by ring
  · simp only [hFP x]
    split_ifs <;> simp

theorem IsLipschitzProfile.exists_bound {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsLipschitzProfile k F) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |F x| ≤ B := by
  obtain ⟨P, L, hP, hFP⟩ := hF
  refine ⟨|P 0| + L, by positivity, fun x => ?_⟩
  rw [hFP x]
  split_ifs with h
  · exact exists_bound_of_lipschitzOn hP x ⟨fun i => (h.1 i).le, h.2.le⟩
  · simp only [abs_zero]
    positivity

theorem IsLipschitzProfile.sum_lt_one {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsLipschitzProfile k F) {x : Fin k → ℝ} (hx : F x ≠ 0) : ∑ i, x i < 1 := by
  obtain ⟨P, L, -, hP⟩ := hF
  rw [hP x] at hx
  split_ifs at hx with h
  · exact h.2
  · exact absurd rfl hx

/-- **The closed simplex is convex.** -/
private theorem convex_maynardSimplex (k : ℕ) : Convex ℝ (maynardSimplex k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i
    have := hy.1 i
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have := hx.2
    have := hy.2
    nlinarith

/-- **The closed simplex is compact.** -/
private theorem isCompact_maynardSimplex (k : ℕ) : IsCompact (maynardSimplex k) := by
  refine (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1)).of_isClosed_subset ?_ (fun x hx => ?_)
  · have h1 : IsClosed {x : Fin k → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin k → ℝ | ∑ i, x i ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  · refine ⟨fun i => hx.1 i, fun i => ?_⟩
    calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      _ ≤ 1 := hx.2

/-- **Smooth functions cut off at the simplex are Lipschitz profiles.** If `P : ℝ^k → ℝ` is
continuously differentiable, then the function equal to `P` on the open simplex `{tᵢ > 0, ∑ tᵢ < 1}`
and to `0` elsewhere is a Lipschitz profile. -/
theorem isLipschitzProfile_of_contDiff {k : ℕ} {P : (Fin k → ℝ) → ℝ} (hP : ContDiff ℝ 1 P) :
    IsLipschitzProfile k fun x => if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then P x else 0 := by
  obtain ⟨L, hL⟩ := hP.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_maynardSimplex k)
    (isCompact_maynardSimplex k)
  exact ⟨P, L, hL, fun _ => rfl⟩

/-- **Abel summation, as a bound.** If every partial sum of `e` is at most `D` in absolute value,
then `|∑_{i < m} eᵢ gᵢ| ≤ D (|g_{m-1}| + ∑_{i < m - 1} |gᵢ - g_{i+1}|)`. -/
private theorem abs_sum_mul_le_of_partial_sums {e g : ℕ → ℝ} {D : ℝ}
    (hE : ∀ j, |∑ i ∈ Finset.range j, e i| ≤ D) (m : ℕ) :
    |∑ i ∈ Finset.range m, e i * g i| ≤
      D * (|g (m - 1)| + ∑ i ∈ Finset.range (m - 1), |g i - g (i + 1)|) := by
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hE 0)
  rcases m with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  rw [Nat.add_sub_cancel]
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), e i * g i =
      (∑ i ∈ Finset.range (n + 1), e i) * g n +
        ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), e j) * (g i - g (i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ (fun i => e i * g i), ih, Finset.sum_range_succ e (n + 1),
        Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range (i + 1), e j) * (g i - g (i + 1))) n]
      ring
  rw [key n, mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hE _) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hE _) (abs_nonneg _)

/-- **Riemann sums of a Lipschitz function.** For points `0 = x₀ ≤ x₁ ≤ …` with gaps at most `η`
and `g` Lipschitz with constant `L`,
`|∑_{i < m} (x_{i+1} - xᵢ) g(x_{i+1}) - ∫_0^{x_m} g| ≤ L η x_m`. -/
private theorem abs_riemannSum_sub_integral_le (x : ℕ → ℝ) (hx0 : x 0 = 0) (hxm : Monotone x)
    {η : ℝ} (hη : ∀ i, x (i + 1) - x i ≤ η) (g : ℝ → ℝ) {L : NNReal} (hg : LipschitzWith L g)
    (m : ℕ) :
    |∑ i ∈ Finset.range m, (x (i + 1) - x i) * g (x (i + 1)) - ∫ t in (0 : ℝ)..(x m), g t| ≤
      L * η * x m := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b =>
    hg.continuous.intervalIntegrable a b
  induction m with
  | zero => simp [hx0]
  | succ m ih =>
    have hstep : |(x (m + 1) - x m) * g (x (m + 1)) - ∫ t in (x m)..(x (m + 1)), g t| ≤
        L * η * (x (m + 1) - x m) := by
      have hle : x m ≤ x (m + 1) := hxm (Nat.le_succ m)
      have e1 : (x (m + 1) - x m) * g (x (m + 1)) = ∫ _t in (x m)..(x (m + 1)), g (x (m + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [e1, ← intervalIntegral.integral_sub intervalIntegrable_const (hint _ _)]
      have hb : ∀ t ∈ Set.uIoc (x m) (x (m + 1)), ‖g (x (m + 1)) - g t‖ ≤ L * η := by
        intro t ht
        rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
        have h1 := hg.dist_le_mul (x (m + 1)) t
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ x (m + 1) - t)] at h1
        rw [Real.norm_eq_abs]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
        have := hη m
        linarith
      have := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x (m + 1) - x m)] at this
      exact this
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (x m))
      (hint (x m) (x (m + 1)))]
    have e2 : ∑ i ∈ Finset.range m, (x (i + 1) - x i) * g (x (i + 1)) +
        (x (m + 1) - x m) * g (x (m + 1)) -
        ((∫ t in (0 : ℝ)..(x m), g t) + ∫ t in (x m)..(x (m + 1)), g t) =
        (∑ i ∈ Finset.range m, (x (i + 1) - x i) * g (x (i + 1)) - ∫ t in (0 : ℝ)..(x m), g t) +
        ((x (m + 1) - x m) * g (x (m + 1)) - ∫ t in (x m)..(x (m + 1)), g t) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ L * η * x m + L * η * (x (m + 1) - x m) := add_le_add ih hstep
      _ = L * η * x (m + 1) := by ring

/-- **One-dimensional weighted Riemann sums, uniformly in the function and the end point.** Let
`∑_{n ≤ M} a(n) = c log M + O(1)`. There is `K` such that for all `R ≥ 2`,
`0 < s ≤ 1` and every `g` with Lipschitz constant `L` and `|g| ≤ B` on `[0, 1]`, the sum of
`a(n) g(log n / log R)` over `n ≤ R` with `0 < log n / log R < s` is within `K (B + L)` of
`c log R ∫_0^s g`. -/
private theorem exists_abs_sum_mul_sub_integral_le (a : ℕ → ℝ) {c C₀ : ℝ} (hc : 0 < c)
    (hA : ∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Icc 1 M, a n - c * Real.log M| ≤ C₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 2 ≤ R → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ (g : ℝ → ℝ) (B : ℝ) (L : NNReal), (∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ B) →
        LipschitzWith L g →
        |∑ n ∈ Finset.Icc 1 ⌊R⌋₊, a n *
            (if 0 < Real.log n / Real.log R ∧ Real.log n / Real.log R < s then
              g (Real.log n / Real.log R) else 0) -
          c * Real.log R * ∫ t in (0 : ℝ)..s, g t| ≤ K * (B + L) := by
  classical
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) (hA 1 le_rfl)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * C₀ + c * Real.log 2, by positivity, fun R hR s hs0 hs1 g B L hB hL => ?_⟩
  set ℓ := Real.log R with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hL0 : (0 : ℝ) ≤ L := L.2
  set M := ⌊R⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  set V := Nat.findGreatest (fun n => Real.log n < s * ℓ) M with hV
  have hP1 : Real.log ((1 : ℕ) : ℝ) < s * ℓ := by
    rw [Nat.cast_one, Real.log_one]
    positivity
  have hV1 : 1 ≤ V := Nat.le_findGreatest hM1 hP1
  have hVM : V ≤ M := Nat.findGreatest_le M
  have hVlt : Real.log V < s * ℓ := Nat.findGreatest_spec (P := fun n => Real.log n < s * ℓ) hM1 hP1
  have hiff : ∀ n, 1 ≤ n → n ≤ M → (Real.log n < s * ℓ ↔ n ≤ V) := by
    intro n hn hnM
    constructor
    · intro h
      exact Nat.le_findGreatest hnM h
    · intro h
      refine lt_of_le_of_lt (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)) hVlt
  have hVs : s * ℓ ≤ Real.log ((V + 1 : ℕ) : ℝ) := by
    by_cases hVM' : V + 1 ≤ M
    · by_contra hcon
      push Not at hcon
      have := (hiff (V + 1) (by omega) hVM').mp hcon
      omega
    · have hR' : R ≤ ((V + 1 : ℕ) : ℝ) := by
        have h1 : M < V + 1 := by omega
        have h2 := Nat.lt_floor_add_one R
        have h3 : M ≤ V := by omega
        have h4 : ((M : ℕ) : ℝ) ≤ V := by exact_mod_cast h3
        push_cast
        rw [← hM] at h2
        linarith
      have h1 : ℓ ≤ Real.log ((V + 1 : ℕ) : ℝ) := Real.log_le_log (by linarith) hR'
      nlinarith
  obtain ⟨m, hm⟩ : ∃ m, V = m + 1 := ⟨V - 1, by omega⟩
  set x : ℕ → ℝ := fun i => Real.log ((i + 1 : ℕ) : ℝ) / ℓ with hx
  have hx0 : x 0 = 0 := by simp [hx]
  have hxm : Monotone x := by
    intro i j hij
    simp only [hx]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hℓ0.le
    exact_mod_cast (by omega : i + 1 ≤ j + 1)
  have hgap : ∀ i, x (i + 1) - x i ≤ Real.log 2 / ℓ := by
    intro i
    simp only [hx]
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hℓ0.le
    rw [← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  have hxV : x m = Real.log V / ℓ := by simp only [hx, hm]
  have hxms : x m < s := by
    rw [hxV, div_lt_iff₀ hℓ0]; exact hVlt
  have hxms' : s ≤ x (m + 1) := by
    simp only [hx]
    rw [le_div_iff₀ hℓ0, ← hm]
    exact hVs
  have hxnn : ∀ i, 0 ≤ x i := fun i => by rw [← hx0]; exact hxm (Nat.zero_le i)
  -- rewriting the sum
  have hsum : ∑ n ∈ Finset.Icc 1 M, a n *
      (if 0 < Real.log n / ℓ ∧ Real.log n / ℓ < s then g (Real.log n / ℓ) else 0) =
      ∑ i ∈ Finset.range m, a (i + 2) * g (x (i + 1)) := by
    have h1 : ∀ n ∈ Finset.Icc 1 M, a n *
        (if 0 < Real.log n / ℓ ∧ Real.log n / ℓ < s then g (Real.log n / ℓ) else 0) =
        if n ∈ Finset.Ico 2 (m + 2) then a n * g (Real.log n / ℓ) else 0 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hcond : (0 < Real.log n / ℓ ∧ Real.log n / ℓ < s) ↔ n ∈ Finset.Ico 2 (m + 2) := by
        rw [Finset.mem_Ico, div_lt_iff₀ hℓ0, hiff n hn.1 hn.2, div_pos_iff_of_pos_right hℓ0]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, by omega⟩
          by_contra h3
          have : n = 1 := by omega
          subst this
          simp at h1
        · rintro ⟨h1, h2⟩
          exact ⟨Real.log_pos (by exact_mod_cast h1), by omega⟩
      simp only [hcond, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (fun n hn => by
        rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega),
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by rw [Nat.add_sub_cancel]) fun i _ => ?_
    simp only [hx]
    rw [show 2 + i = i + 2 by ring]
  rw [hsum]
  -- the error sequence
  set e : ℕ → ℝ := fun i => a (i + 2) - c * ℓ * (x (i + 1) - x i) with he
  have hE : ∀ j, |∑ i ∈ Finset.range j, e i| ≤ 2 * C₀ := by
    intro j
    have h1 : ∑ i ∈ Finset.range j, e i =
        (∑ n ∈ Finset.Icc 1 (j + 1), a n - c * Real.log ((j + 1 : ℕ) : ℝ)) - a 1 := by
      simp only [he]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub, hx0, sub_zero]
      have h2 : ∑ n ∈ Finset.Icc 1 (j + 1), a n = a 1 + ∑ i ∈ Finset.range j, a (i + 2) := by
        rw [show Finset.Icc 1 (j + 1) = Finset.Ico 1 (j + 2) from rfl,
          Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_Ico_eq_sum_range]
        congr 1
        refine Finset.sum_congr (by congr 1) fun i _ => ?_
        rw [show 1 + 1 + i = i + 2 by ring]
      rw [h2]
      simp only [hx]
      field_simp
      ring
    have h3 := hA (j + 1) (by omega)
    have h4 := hA 1 le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one, mul_zero,
      sub_zero] at h4
    rw [h1]
    refine (abs_sub _ _).trans ?_
    linarith
  have hdec : ∑ i ∈ Finset.range m, a (i + 2) * g (x (i + 1)) =
      ∑ i ∈ Finset.range m, e i * g (x (i + 1)) +
        c * ℓ * ∑ i ∈ Finset.range m, (x (i + 1) - x i) * g (x (i + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [he]
    ring
  have hAbel : |∑ i ∈ Finset.range m, e i * g (x (i + 1))| ≤ 2 * C₀ * (B + L) := by
    rcases Nat.eq_zero_or_pos m with h0 | hmpos
    · subst h0
      simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
      positivity
    refine (abs_sum_mul_le_of_partial_sums (g := fun i => g (x (i + 1))) hE m).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine hB _ ⟨hxnn _, ?_⟩
      rw [Nat.sub_add_cancel hmpos]
      linarith
    · calc ∑ i ∈ Finset.range (m - 1), |g (x (i + 1)) - g (x (i + 1 + 1))|
          ≤ ∑ i ∈ Finset.range (m - 1), (L : ℝ) * (x (i + 1 + 1) - x (i + 1)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := hL.dist_le_mul (x (i + 1)) (x (i + 1 + 1))
            rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (x (i + 1)) (x (i + 1 + 1)),
              abs_of_nonneg (sub_nonneg.mpr (hxm (Nat.le_succ (i + 1))))] at h1
            exact h1
        _ = L * (x (m - 1 + 1) - x (0 + 1)) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => x (i + 1))]
        _ ≤ L * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hL0
            rw [Nat.sub_add_cancel hmpos]
            have := hxnn (0 + 1)
            linarith
        _ = L := mul_one _
  have hRiem := abs_riemannSum_sub_integral_le x hx0 hxm hgap g hL m
  have hint : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b =>
    hL.continuous.intervalIntegrable a b
  have hlast : |∫ t in (x m)..s, g t| ≤ B * (Real.log 2 / ℓ) := by
    have h1 : ∀ t ∈ Set.uIoc (x m) s, ‖g t‖ ≤ B := by
      intro t ht
      rw [Set.uIoc_of_le hxms.le, Set.mem_Ioc] at ht
      exact hB t ⟨by have := hxnn m; linarith, by linarith⟩
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ s - x m)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    have := hgap m
    linarith
  rw [hdec, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (x m)) (hint (x m) s)]
  set S₁ := ∑ i ∈ Finset.range m, e i * g (x (i + 1)) with hS₁
  set S₂ := ∑ i ∈ Finset.range m, (x (i + 1) - x i) * g (x (i + 1)) with hS₂
  set I₁ := ∫ t in (0 : ℝ)..(x m), g t with hI₁
  set I₂ := ∫ t in (x m)..s, g t with hI₂
  have e3 : S₁ + c * ℓ * S₂ - c * ℓ * (I₁ + I₂) = S₁ + c * ℓ * (S₂ - I₁) - c * ℓ * I₂ := by ring
  rw [e3]
  have hcℓ : 0 ≤ c * ℓ := by positivity
  have hb1 : |c * ℓ * (S₂ - I₁)| ≤ c * Real.log 2 * L := by
    rw [abs_mul, abs_of_nonneg hcℓ]
    calc c * ℓ * |S₂ - I₁| ≤ c * ℓ * (L * (Real.log 2 / ℓ) * x m) := by gcongr
      _ = c * Real.log 2 * L * x m := by field_simp
      _ ≤ c * Real.log 2 * L * 1 := by
          have : x m ≤ 1 := by linarith
          gcongr
      _ = c * Real.log 2 * L := mul_one _
  have hb2 : |c * ℓ * I₂| ≤ c * Real.log 2 * B := by
    rw [abs_mul, abs_of_nonneg hcℓ]
    calc c * ℓ * |I₂| ≤ c * ℓ * (B * (Real.log 2 / ℓ)) := by gcongr
      _ = c * Real.log 2 * B := by field_simp
  calc |S₁ + c * ℓ * (S₂ - I₁) - c * ℓ * I₂|
      ≤ |S₁| + |c * ℓ * (S₂ - I₁)| + |c * ℓ * I₂| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 2 * C₀ * (B + L) + c * Real.log 2 * L + c * Real.log 2 * B := by gcongr
    _ = (2 * C₀ + c * Real.log 2) * (B + L) := by ring

/-- **Lipschitz profiles come from globally Lipschitz functions.** -/
private theorem IsLipschitzProfile.exists_lipschitzWith {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsLipschitzProfile k F) :
    ∃ (P : (Fin k → ℝ) → ℝ) (L : NNReal), LipschitzWith L P ∧
      ∀ x, F x = if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then P x else 0 := by
  obtain ⟨P, L, hP, hFP⟩ := hF
  obtain ⟨Q, hQ, hPQ⟩ := hP.extend_real
  refine ⟨Q, L, hQ, fun x => ?_⟩
  rw [hFP x]
  split_ifs with h
  · exact hPQ ⟨fun i => (h.1 i).le, h.2.le⟩
  · rfl

theorem IsLipschitzProfile.measurable {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsLipschitzProfile k F) : Measurable F := by
  obtain ⟨P, L, hP, hFP⟩ := hF.exists_lipschitzWith
  have hset : MeasurableSet {x : Fin k → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by
    have h1 : IsOpen {x : Fin k → ℝ | ∀ i, 0 < x i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have h2 : IsOpen {x : Fin k → ℝ | ∑ i, x i < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact (h1.inter h2).measurableSet
  have : F = fun x => if x ∈ {x : Fin k → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} then P x else 0 := by
    funext x
    rw [hFP x]
    rfl
  rw [this]
  exact Measurable.ite hset hP.continuous.measurable measurable_const

/-- **Distance of points agreeing in the inserted coordinate.** -/
private theorem dist_insertNth_le {k : ℕ} (m : Fin (k + 1)) (t : ℝ) (y z : Fin k → ℝ) :
    dist (Fin.insertNth m t y : Fin (k + 1) → ℝ) (Fin.insertNth m t z) ≤ dist y z := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.succAboveCases m ?_ (fun j => ?_) i
  · simp
  · simpa using dist_le_pi_dist y z j

/-- **Lipschitz dependence on the inserted coordinate.** -/
private theorem lipschitzWith_insertNth {k : ℕ} (m : Fin (k + 1)) (y : Fin k → ℝ)
    {P : (Fin (k + 1) → ℝ) → ℝ} {L : NNReal} (hP : LipschitzWith L P) :
    LipschitzWith L fun t : ℝ => P (Fin.insertNth m t y) := by
  refine LipschitzWith.of_dist_le_mul fun s t => (hP.dist_le_mul _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ L.2
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.succAboveCases m ?_ (fun j => ?_) i
  · simp
  · simp

/-- **Points of the cube have sup norm at most `1`.** -/
private theorem norm_insertNth_le_one {k : ℕ} (m : Fin (k + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {y : Fin k → ℝ} (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ‖(Fin.insertNth m t y : Fin (k + 1) → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  refine Fin.succAboveCases m ?_ (fun j => ?_) i
  · simp only [Fin.insertNth_apply_same, Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1]; exact ht.2
  · simp only [Fin.insertNth_apply_succAbove, Real.norm_eq_abs]
    rw [abs_of_nonneg (hy j).1]; exact (hy j).2

/-- **A Lipschitz function on the cube is bounded by `|P 0| + L`.** -/
private theorem abs_le_of_lipschitzWith {k : ℕ} {P : (Fin k → ℝ) → ℝ} {L : NNReal}
    (hP : LipschitzWith L P) {x : Fin k → ℝ} (hx : ‖x‖ ≤ 1) : |P x| ≤ |P 0| + L := by
  have h := hP.dist_le_mul x 0
  rw [dist_zero_right, Real.dist_eq] at h
  have h1 : |P x| - |P 0| ≤ |P x - P 0| := abs_sub_abs_le_abs_sub _ _
  have h2 : (L : ℝ) * ‖x‖ ≤ L * 1 := mul_le_mul_of_nonneg_left hx L.2
  linarith

/-- **A profile on a line.** For a profile given by `P`, inserting `t` at `m` into `y` gives
`P` when `y` lies in the open simplex and `0 < t < 1 - ∑ yᵢ`, and `0` otherwise. -/
private theorem profile_insertNth {k : ℕ} (m : Fin (k + 1)) {F P : (Fin (k + 1) → ℝ) → ℝ}
    (hFP : ∀ x, F x = if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then P x else 0) (t : ℝ)
    (y : Fin k → ℝ) :
    F (Fin.insertNth m t y) =
      if ((∀ i, 0 < y i) ∧ ∑ i, y i < 1) ∧ 0 < t ∧ t < 1 - ∑ i, y i then
        P (Fin.insertNth m t y) else 0 := by
  rw [hFP]
  have hiff : ((∀ i, 0 < (Fin.insertNth m t y : Fin (k + 1) → ℝ) i) ∧
      ∑ i, (Fin.insertNth m t y : Fin (k + 1) → ℝ) i < 1) ↔
      ((∀ i, 0 < y i) ∧ ∑ i, y i < 1) ∧ 0 < t ∧ t < 1 - ∑ i, y i := by
    rw [Fin.sum_univ_succAbove _ m]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    constructor
    · rintro ⟨h1, h2⟩
      have ht : 0 < t := by simpa using h1 m
      have hy : ∀ i, 0 < y i := fun i => by simpa using h1 (m.succAbove i)
      exact ⟨⟨hy, by linarith⟩, ht, by linarith⟩
    · rintro ⟨⟨hy, -⟩, ht, hs⟩
      refine ⟨fun i => ?_, by linarith⟩
      refine Fin.succAboveCases m ?_ (fun j => ?_) i
      · simpa using ht
      · simpa using hy j
  simp only [hiff]

/-- **Integrating a profile along a line.** For `y` in the open simplex,
`∫_0^1 F(y with t inserted at m) dt = ∫_0^{1 - ∑ yᵢ} P(y with t inserted at m) dt`; the integral
is `0` for every other `y`. -/
private theorem integral_profile_insertNth {k : ℕ} (m : Fin (k + 1)) {F P : (Fin (k + 1) → ℝ) → ℝ}
    (hFP : ∀ x, F x = if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then P x else 0) (y : Fin k → ℝ) :
    ∫ t in (0 : ℝ)..1, F (Fin.insertNth m t y) =
      if (∀ i, 0 < y i) ∧ ∑ i, y i < 1 then
        ∫ t in (0 : ℝ)..(1 - ∑ i, y i), P (Fin.insertNth m t y) else 0 := by
  have hpt := fun t => profile_insertNth m hFP t y
  simp_rw [hpt]
  by_cases hy : (∀ i, 0 < y i) ∧ ∑ i, y i < 1
  · rw [ite_eq_left hy]
    simp only [and_iff_right hy]
    set s := 1 - ∑ i, y i with hs
    have hs0 : 0 < s := by rw [hs]; linarith [hy.2]
    have hs1 : s ≤ 1 := by
      have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hy.1 i).le
      rw [hs]; linarith
    have hind : (fun t : ℝ => if 0 < t ∧ t < s then P (Fin.insertNth m t y) else 0) =
        (Set.Ioo 0 s).indicator fun t => P (Fin.insertNth m t y) := by
      funext t
      by_cases ht : 0 < t ∧ t < s
      · rw [ite_eq_left ht, Set.indicator_of_mem (show t ∈ Set.Ioo 0 s from ht)]
      · rw [ite_eq_right ht, Set.indicator_of_notMem (show t ∉ Set.Ioo 0 s from ht)]
    rw [hind, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hs0.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    congr 2
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨h.1, by linarith [h.2]⟩, h⟩
  · rw [ite_eq_right hy]
    simp only [hy, false_and, ite_false]
    simp

/-- **Marginals of Lipschitz profiles are Lipschitz profiles.** If `F` is a Lipschitz profile in
`k + 1` variables, then `y ↦ ∫_0^1 F(y with t inserted at m) dt` is one in `k` variables. -/
theorem IsLipschitzProfile.marginal {k : ℕ} {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsLipschitzProfile (k + 1) F) (m : Fin (k + 1)) :
    IsLipschitzProfile k fun y => ∫ t in (0 : ℝ)..1, F (Fin.insertNth m t y) := by
  obtain ⟨P, L, hP, hFP⟩ := hF.exists_lipschitzWith
  set B : ℝ := |P 0| + L with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨fun y => ∫ t in (0 : ℝ)..(1 - ∑ i, y i), P (Fin.insertNth m t y),
    ⟨L + B * k, by positivity⟩, ?_, fun y => integral_profile_insertNth m hFP y⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  have hcube : ∀ x ∈ maynardSimplex k, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun x hx i =>
    ⟨hx.1 i, le_trans (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)) hx.2⟩
  have hsum : ∀ x ∈ maynardSimplex k, 1 - ∑ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hx.1 i]⟩
  have hint : ∀ (x : Fin k → ℝ) (a b : ℝ), IntervalIntegrable
      (fun t : ℝ => P (Fin.insertNth m t x)) MeasureTheory.volume a b := fun x a b =>
    (lipschitzWith_insertNth m x hP).continuous.intervalIntegrable a b
  set sy := 1 - ∑ i, y i with hsy
  set sz := 1 - ∑ i, z i with hsz
  have hsy' := hsum y hy
  have hsz' := hsum z hz
  rw [← hsy] at hsy'
  rw [← hsz] at hsz'
  have e1 : (∫ t in (0 : ℝ)..sy, P (Fin.insertNth m t y)) -
      ∫ t in (0 : ℝ)..sz, P (Fin.insertNth m t z) =
      (∫ t in (0 : ℝ)..sy, (P (Fin.insertNth m t y) - P (Fin.insertNth m t z))) +
        ∫ t in sz..sy, P (Fin.insertNth m t z) := by
    rw [intervalIntegral.integral_sub (hint y _ _) (hint z _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hint z 0 sz) (hint z sz sy)]
    ring
  have h1 : |∫ t in (0 : ℝ)..sy, (P (Fin.insertNth m t y) - P (Fin.insertNth m t z))| ≤
      L * dist y z := by
    have hb : ∀ t ∈ Set.uIoc 0 sy, ‖P (Fin.insertNth m t y) - P (Fin.insertNth m t z)‖ ≤
        L * dist y z := fun t _ => by
      rw [← dist_eq_norm]
      exact (hP.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_insertNth_le m t y z) L.2)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hsy'.1] at this
    refine this.trans (mul_le_of_le_one_right (by positivity) hsy'.2)
  have h2 : |∫ t in sz..sy, P (Fin.insertNth m t z)| ≤ B * k * dist y z := by
    have hb : ∀ t ∈ Set.uIoc sz sy, ‖P (Fin.insertNth m t z)‖ ≤ B := by
      intro t ht
      refine abs_le_of_lipschitzWith hP (norm_insertNth_le_one m ?_ (hcube z hz))
      have ht' := Set.uIoc_subset_uIcc ht
      exact Set.uIcc_subset_Icc hsz' hsy' ht'
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have e2 : sy - sz = ∑ i, (z i - y i) := by
      rw [hsy, hsz, Finset.sum_sub_distrib]; ring
    rw [e2]
    calc |∑ i, (z i - y i)| ≤ ∑ i, |z i - y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, dist y z := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_sub_comm, ← Real.dist_eq]
          exact dist_le_pi_dist y z i
      _ = k * dist y z := by simp
  rw [Real.dist_eq, e1]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ L * dist y z + B * k * dist y z := add_le_add h1 h2
    _ = (L + B * k) * dist y z := by ring

/-- **Lebesgue measure on the unit cube as a product measure.** -/
private theorem volume_restrict_Icc_zero_one_eq_pi (k : ℕ) :
    MeasureTheory.volume.restrict (Set.Icc (0 : Fin k → ℝ) 1) =
      MeasureTheory.Measure.pi fun _ => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have h : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [← Set.pi_univ_Icc]
    rfl
  rw [h, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]

/- Fubini on the unit cube. For `H : ℝ^{k+1} → ℝ` measurable and bounded,
`∫_{[0,1]^k} ∫_0^1 H(y with t inserted at m) dt dy = ∫_{[0,1]^{k+1}} H`. -/
theorem integral_integral_insertNth {k : ℕ} (m : Fin (k + 1)) {H : (Fin (k + 1) → ℝ) → ℝ}
    (hH : Measurable H) {C : ℝ} (hC : ∀ x, |H x| ≤ C) :
    ∫ y in Set.Icc (0 : Fin k → ℝ) 1, (∫ t in (0 : ℝ)..1, H (Fin.insertNth m t y)) =
      ∫ x in Set.Icc (0 : Fin (k + 1) → ℝ) 1, H x := by
  have hprob : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  rw [volume_restrict_Icc_zero_one_eq_pi, volume_restrict_Icc_zero_one_eq_pi]
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) m
  have h2 := hmp.integral_comp'
    (fun p => H ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h2
  rw [h2, MeasureTheory.integral_prod_symm]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rfl
  · refine MeasureTheory.Integrable.of_bound
      ((hH.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun p => ?_)
    simpa [Real.norm_eq_abs] using hC _

/-- A Lipschitz profile summed along one coordinate. Let `∑_{n ≤ M} a(n) = c log M + O(1)` with
`c > 0`, and let `F` be a Lipschitz profile in `k + 1` variables. There is `K` such that, for all
`R ≥ 2` and all `y ∈ ℝ^k`, the sum `∑_{n ≤ R} a(n) F(y with log n / log R inserted at m)` is within
`K` of `c log R ∫_0^1 F(y with t inserted at m) dt`. -/
theorem exists_abs_sum_profile_insertNth_sub_le {k : ℕ} (a : ℕ → ℝ) {c C₀ : ℝ} (hc : 0 < c)
    (hA : ∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Icc 1 M, a n - c * Real.log M| ≤ C₀)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : IsLipschitzProfile (k + 1) F) (m : Fin (k + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 2 ≤ R → ∀ y : Fin k → ℝ,
      |∑ n ∈ Finset.Icc 1 ⌊R⌋₊, a n * F (Fin.insertNth m (Real.log n / Real.log R) y) -
        c * Real.log R * ∫ t in (0 : ℝ)..1, F (Fin.insertNth m t y)| ≤ K := by
  obtain ⟨P, L, hP, hFP⟩ := hF.exists_lipschitzWith
  obtain ⟨K, hK0, hK⟩ := exists_abs_sum_mul_sub_integral_le a hc hA
  set B : ℝ := |P 0| + L with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨K * (B + L), by positivity, fun R hR y => ?_⟩
  rw [integral_profile_insertNth m hFP y]
  simp_rw [profile_insertNth m hFP]
  by_cases hy : (∀ i, 0 < y i) ∧ ∑ i, y i < 1
  · rw [ite_eq_left hy]
    simp only [and_iff_right hy]
    have hs0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hy.1 i).le
    have hcube : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨(hy.1 i).le, le_trans (Finset.single_le_sum (fun j _ => (hy.1 j).le) (Finset.mem_univ i))
        hy.2.le⟩
    exact hK R hR (1 - ∑ i, y i) (by linarith [hy.2]) (by linarith)
      (fun t => P (Fin.insertNth m t y)) B L
      (fun t ht => abs_le_of_lipschitzWith hP (norm_insertNth_le_one m ht hcube))
      (lipschitzWith_insertNth m y hP)
  · rw [ite_eq_right hy]
    simp only [hy, false_and, ite_false, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
    positivity

/-- **Weighted Riemann sums over the simplex.** Let `a ≥ 0` with `∑_{n ≤ M} a(n) = c log M + O(1)`
and `c > 0`, and let `G` be a Lipschitz profile. As `R → ∞`,
`(c log R)^{-k} ∑_u ∏ a(uᵢ) G(log u₁ / log R, …, log u_k / log R) → ∫_{[0,1]^k} G`, where `u` runs
over the tuples with `1 ≤ uᵢ ≤ R`. -/
theorem tendsto_sum_prod_mul_profile {k : ℕ} (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {c C₀ : ℝ}
    (hc : 0 < c) (hA : ∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Icc 1 M, a n - c * Real.log M| ≤ C₀)
    (G : (Fin k → ℝ) → ℝ) (hG : IsLipschitzProfile k G) :
    Tendsto (fun R : ℝ => (∑ u ∈ tupleBox k ⌊R⌋₊,
        (∏ i, a (u i)) * G (fun i => Real.log (u i) / Real.log R)) / (c * Real.log R) ^ k)
      atTop (nhds (∫ x in Set.Icc (0 : Fin k → ℝ) 1, G x)) := by
  induction k with
  | zero =>
    have h1 : ∫ x in Set.Icc (0 : Fin 0 → ℝ) 1, G x = G 0 := by
      have : Set.Icc (0 : Fin 0 → ℝ) 1 = Set.univ := by
        ext x
        simp only [Set.mem_Icc, Set.mem_univ, iff_true]
        exact ⟨fun i => i.elim0, fun i => i.elim0⟩
      rw [this, MeasureTheory.Measure.restrict_univ, MeasureTheory.volume_pi,
        MeasureTheory.Measure.pi_of_empty _ (0 : Fin 0 → ℝ), MeasureTheory.integral_dirac]
    rw [h1]
    refine tendsto_const_nhds.congr fun R => ?_
    have h2 : tupleBox 0 ⌊R⌋₊ = {fun i => i.elim0} := by
      ext u
      simp only [tupleBox, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [h2, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero, div_one]
    congr 1
    funext i
    exact i.elim0
  | succ k ih =>
    obtain ⟨K, hK0, hK⟩ := exists_abs_sum_profile_insertNth_sub_le a hc hA hG 0
    set G' : (Fin k → ℝ) → ℝ := fun y => ∫ t in (0 : ℝ)..1, G (Fin.insertNth 0 t y) with hG'
    have hG'p : IsLipschitzProfile k G' := hG.marginal 0
    have hih := ih G' hG'p
    obtain ⟨B, hB0, hB⟩ := hG.exists_bound
    have hfub : ∫ y in Set.Icc (0 : Fin k → ℝ) 1, G' y =
        ∫ x in Set.Icc (0 : Fin (k + 1) → ℝ) 1, G x :=
      integral_integral_insertNth 0 hG.measurable hB
    rw [hfub] at hih
    have hratio := tendsto_sum_div_log hc hA
    have hlog : Tendsto (fun R : ℝ => c * Real.log R) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hc
    have herr : Tendsto (fun R : ℝ => K / (c * Real.log R) *
        ((∑ n ∈ Finset.Icc 1 ⌊R⌋₊, a n) / (c * Real.log R)) ^ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => K / (c * Real.log R)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      simpa using h1.mul (hratio.pow k)
    have hdiff : ∀ᶠ R : ℝ in atTop, ‖(∑ u ∈ tupleBox (k + 1) ⌊R⌋₊,
          (∏ i, a (u i)) * G (fun i => Real.log (u i) / Real.log R)) / (c * Real.log R) ^ (k + 1) -
        (∑ u ∈ tupleBox k ⌊R⌋₊, (∏ i, a (u i)) * G' (fun i => Real.log (u i) / Real.log R)) /
          (c * Real.log R) ^ k‖ ≤ K / (c * Real.log R) *
        ((∑ n ∈ Finset.Icc 1 ⌊R⌋₊, a n) / (c * Real.log R)) ^ k := by
      filter_upwards [eventually_ge_atTop (2 : ℝ), hlog.eventually (eventually_gt_atTop 0)]
        with R hR hcl
      set ℓ := Real.log R with hℓ
      have hsplit : ∑ u ∈ tupleBox (k + 1) ⌊R⌋₊,
          (∏ i, a (u i)) * G (fun i => Real.log (u i) / ℓ) =
          ∑ v ∈ tupleBox k ⌊R⌋₊, (∏ i, a (v i)) * ∑ n ∈ Finset.Icc 1 ⌊R⌋₊,
            a n * G (Fin.insertNth 0 (Real.log n / ℓ) fun i => Real.log (v i) / ℓ) := by
        rw [sum_tupleBox_succ 0]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Fin.prod_univ_succAbove _ 0]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have hfun : (fun i => Real.log ((Fin.insertNth 0 n v : Fin (k + 1) → ℕ) i) / ℓ) =
            (Fin.insertNth 0 (Real.log n / ℓ) fun i => Real.log (v i) / ℓ :
              Fin (k + 1) → ℝ) := by
          funext i
          refine Fin.succAboveCases 0 ?_ (fun j => ?_) i
          · simp
          · simp only [Fin.insertNth_apply_succAbove]
        rw [hfun]
        ring
      have hbound : |∑ v ∈ tupleBox k ⌊R⌋₊, (∏ i, a (v i)) * ∑ n ∈ Finset.Icc 1 ⌊R⌋₊,
            a n * G (Fin.insertNth 0 (Real.log n / ℓ) fun i => Real.log (v i) / ℓ) -
          c * ℓ * ∑ v ∈ tupleBox k ⌊R⌋₊, (∏ i, a (v i)) * G' (fun i => Real.log (v i) / ℓ)| ≤
          K * (∑ n ∈ Finset.Icc 1 ⌊R⌋₊, a n) ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← sum_tupleBox_prod, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        have hw : 0 ≤ ∏ i, a (v i) := Finset.prod_nonneg fun i _ => ha _
        have e1 : (∏ i, a (v i)) * ∑ n ∈ Finset.Icc 1 ⌊R⌋₊,
              a n * G (Fin.insertNth 0 (Real.log n / ℓ) fun i => Real.log (v i) / ℓ) -
            c * ℓ * ((∏ i, a (v i)) * G' (fun i => Real.log (v i) / ℓ)) =
            (∏ i, a (v i)) * (∑ n ∈ Finset.Icc 1 ⌊R⌋₊,
              a n * G (Fin.insertNth 0 (Real.log n / ℓ) fun i => Real.log (v i) / ℓ) -
              c * ℓ * G' (fun i => Real.log (v i) / ℓ)) := by ring
        rw [e1, abs_mul, abs_of_nonneg hw, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hK R hR _) hw
      rw [hsplit, Real.norm_eq_abs]
      set S₁ := ∑ v ∈ tupleBox k ⌊R⌋₊, (∏ i, a (v i)) * ∑ n ∈ Finset.Icc 1 ⌊R⌋₊,
            a n * G (Fin.insertNth 0 (Real.log n / ℓ) fun i => Real.log (v i) / ℓ) with hS₁
      set S₂ := ∑ v ∈ tupleBox k ⌊R⌋₊, (∏ i, a (v i)) * G' (fun i => Real.log (v i) / ℓ) with hS₂
      have e2 : S₁ / (c * ℓ) ^ (k + 1) - S₂ / (c * ℓ) ^ k =
          (S₁ - c * ℓ * S₂) / (c * ℓ) ^ (k + 1) := by
        have hℓ0 : ℓ ≠ 0 := fun h => by simp [h] at hcl
        rw [pow_succ]
        field_simp
      rw [e2, abs_div, abs_of_pos (pow_pos hcl (k + 1)), div_pow, div_mul_div_comm, ← pow_succ']
      exact div_le_div_of_nonneg_right hbound (pow_pos hcl (k + 1)).le
    have h0 := squeeze_zero_norm' hdiff herr
    have := h0.add hih
    simpa using this

end MathlibExt.NumberTheory.MaynardSieve
