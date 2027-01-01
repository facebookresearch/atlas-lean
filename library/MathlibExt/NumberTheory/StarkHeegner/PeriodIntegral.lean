/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.AbelContinuation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# An integral for a periodic Dirichlet series at one

Integrate the generating polynomial for a whole number of periods. The integral of the tail tends
to zero while Abel continuation identifies the ordered sums with the right-hand Dirichlet limit.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Asymptotics MeasureTheory Finset Set
open scoped Topology

private lemma block_formula {k : ℕ} (w : ℕ → ℤ) (hp : ∀ n, w (n + k) = w n)
    (g : ℝ → ℝ) (hg : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 - x ^ k) * g x = ∑ a ∈ range k, (w (a + 1) : ℝ) * x ^ a) (N : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1, (∑ a ∈ range (k * N), (w (a + 1) : ℝ) * x ^ a) =
      (1 - x ^ (k * N)) * g x := by
  have hp' (j n : ℕ) : w (k * j + n) = w n := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Nat.add_right_comm (k * j) k n, hp, ih]
  intro x hx
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, pow_add]
    simp_rw [add_assoc, hp', pow_add, mul_left_comm (w _ : ℝ) (x ^ (k * N)), ← Finset.mul_sum]
    rw [← hg x hx]
    ring

/-- **Integrating the period polynomial.** Let $w$ be periodic modulo $k>0$. If a continuous
function $g$ on $[0,1]$ satisfies $(1-x^k)g(x)=\sum_{a=0}^{k-1}w(a+1)x^a$, then the ordered
harmonic sums through $kN$ converge to $\int_0^1g(x)\,dx$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§2, Dirichlet series at one)][openmaths2026classnumbersi]. The integral is derived here. -/
public theorem period_harmonic_integral {k : ℕ} (hk : 0 < k) (w : ℕ → ℤ)
    (hp : ∀ n, w (n + k) = w n)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1)) (hg : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 - x ^ k) * g x = ∑ a ∈ range k, (w (a + 1) : ℝ) * x ^ a) :
    Tendsto (fun N ↦ ∑ a ∈ range (k * N), (w (a + 1) : ℝ) / (a + 1)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  let F (N : ℕ) (x : ℝ) := ∑ a ∈ range (k * N), (w (a + 1) : ℝ) * x ^ a
  have hF (N : ℕ) : Continuous (F N) := by dsimp only [F]; fun_prop
  have hN : Tendsto (fun N : ℕ ↦ k * N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id
  have hi : IntervalIntegrable (fun x ↦ ‖g x‖) volume 0 1 :=
    (by simpa only [Set.uIcc_of_le zero_le_one] using hc.norm :
      ContinuousOn (fun x ↦ ‖g x‖) (Set.uIcc 0 1)).intervalIntegrable
  have hlim : Tendsto (fun N ↦ ∫ x in (0 : ℝ)..1, F N x) atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun N ↦ (hF N).aestronglyMeasurable) ?_ hi ?_
    · exact Eventually.of_forall fun N ↦ Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le zero_le_one] at hx
        rw [show F N x = _ from block_formula w hp g hg N x ⟨hx.1.le, hx.2⟩, norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2))]
        linarith [pow_nonneg hx.1.le (k*N)]
    · have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx hI
      rw [uIoc_of_le zero_le_one] at hI
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hI.1.le (lt_of_le_of_ne hI.2 hx)).comp hN
      simpa only [Function.comp_apply, F, block_formula w hp g hg _ x ⟨hI.1.le, hI.2⟩,
        sub_zero, one_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul_const (g x)
  apply hlim.congr
  intro N
  rw [show (∫ x in (0 : ℝ)..1, F N x) = _ from intervalIntegral.integral_finsetSum
    (fun a _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ (w (a+1) : ℝ) * x^a).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

private lemma icc_as_range {E : Type*} [AddCommMonoid E] (v : ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, v j) = ∑ j ∈ range n, v (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' v, zero_add, Finset.Ico_add_one_right_eq_Icc]

private lemma period_partial_bound {k : ℕ} (hk : 0 < k) (w : ℕ → ℤ)
    (hp : ∀ n, w (n + k) = w n) (hw : ∀ n, ‖(w n : ℂ)‖ ≤ 1)
    (hz : (∑ a ∈ range k, w (a + 1)) = 0) :
    (fun n ↦ abelPartialSum (fun j ↦ (w j : ℂ)) n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) := by
  let S (n : ℕ) := ∑ a ∈ range n, (w (a + 1) : ℂ)
  have he (n : ℕ) : S (n + k) = S n := by
    dsimp only [S]
    rw [Nat.add_comm n k, Finset.sum_range_add, show (∑ a ∈ range k, (w (a + 1) : ℂ)) = 0 by
      exact_mod_cast hz, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show k + j + 1 = j + 1 + k by omega, hp]
  have hb (n : ℕ) : ‖S n‖ ≤ k := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < k
      · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ ↦ hw (j + 1))).trans
          (by simpa using (show (n : ℝ) ≤ k by exact_mod_cast hn.le)))
      · rw [show n = (n - k) + k by omega, he]
        exact ih _ (by omega)
  apply Asymptotics.IsBigO.of_bound (k : ℝ)
  exact Eventually.of_forall fun n ↦ by simpa [abelPartialSum, icc_as_range, S] using hb n

/-- **Right-hand Dirichlet limit from the period polynomial.** Let $w$ be a periodic integer
sequence with sum zero over a period and $|w|\le1$. If $(1-x^k)g(x)$ is its one-period
generating polynomial, with $g$ continuous on $[0,1]$, then the Dirichlet series has right limit
$\int_0^1g(x)\,dx$ at one. No unconditional summability at one is assumed.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§2, Dirichlet series at one)][openmaths2026classnumbersi]. -/
public theorem period_dirichlet_limit {k : ℕ} (hk : 0 < k) (w : ℕ → ℤ) (hp : ∀ n, w (n + k) = w n)
    (hw : ∀ n, ‖(w n : ℂ)‖ ≤ 1) (hz : (∑ a ∈ range k, w (a + 1)) = 0)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Set.Icc 0 1)) (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (1 - x ^ k) * g x = ∑ a ∈ range k, (w (a + 1) : ℝ) * x ^ a) :
    Tendsto (fun t : ℝ ↦ LSeries (fun n ↦ (w n : ℂ)) t) (𝓝[>] 1)
      (𝓝 (Complex.ofReal (∫ x in (0 : ℝ)..1, g x))) := by
  let f := fun n : ℕ ↦ (w n : ℂ)
  have hb := period_partial_bound hk w hp hw hz
  have hN : Tendsto (fun N : ℕ ↦ k * N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id
  have h1 := (tendsto_abelContinuation_Icc f (s := 1) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
    hb).comp hN
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (period_harmonic_integral hk w hp hc hg)
  have he : abelContinuation f 1 = Complex.ofReal (∫ x in (0 : ℝ)..1, g x) := by
    apply tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
    simp [Function.comp_apply, icc_as_range, LSeries.term_of_ne_zero, f]
  rw [← he]
  have hcont := (differentiableAt_abelContinuation f (s := 1) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
    hb).continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto (1 : ℝ))
  apply (tendsto_nhdsWithin_of_tendsto_nhds hcont).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hgt : 1 < t := ht
  exact abelContinuation_eq_LSeries f (by norm_num : (0 : ℝ) ≤ 0)
    (by simpa using zero_lt_one.trans hgt)
    (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hw n) hgt) hb

end MetaMathlibExt.StarkHeegner
