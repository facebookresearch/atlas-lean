/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponent bounds for the Buchstab decomposition

The finite-sum inequalities of Baker, Harman and Pintz, *The difference between
consecutive primes, II* (2001), §3, Lemmas 10–11.
-/

namespace MetaMathlibExt
namespace Buchstab

private theorem sum_range_le_mul {a : ℕ → ℝ} {k : ℕ} {u : ℝ}
    (h : ∀ i < k, a i ≤ u) : (∑ i ∈ Finset.range k, a i) ≤ k * u := by
  calc
    _ ≤ ∑ _i ∈ Finset.range k, u := Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = _ := by simp

private theorem last_le_of_stop {a : ℕ → ℝ} {h k : ℕ} {α θ : ℝ}
    (hh : 0 < h) (hk : h ≤ k) (ha : ∀ i < k, 0 ≤ a i)
    (hanti : ∀ i j, i ≤ j → j < k → a j ≤ a i)
    (hstop : α + (∑ i ∈ Finset.range (k - 1), a i) + a (k - 1) / 2 ≤ 1 - θ) :
    α + ((h : ℝ) - 1 / 2) * a (k - 1) ≤ 1 - θ := by
  have hk₀ : 0 < k := hh.trans_le hk
  have hlast : k - 1 < k := by omega
  have hsum : ((k - 1 : ℕ) : ℝ) * a (k - 1) ≤ ∑ i ∈ Finset.range (k - 1), a i := by
    calc
      _ = ∑ _i ∈ Finset.range (k - 1), a (k - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        hanti i (k - 1) (Finset.mem_range.mp hi).le hlast
  have hk' : (h : ℝ) - 1 ≤ ((k - 1 : ℕ) : ℝ) := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k from hk₀), Nat.cast_one]
    rw [hcast]
    exact sub_le_sub_right (by exact_mod_cast hk) 1
  have hm := mul_le_mul_of_nonneg_right hk' (ha _ hlast)
  linarith

/-- **Bound on the combined exponent.** Let $h\ge1$ and $k\ge0$ be integers, and let
$\alpha\le\theta$. Suppose $a_0,\ldots,a_{k-1}$ is a nonincreasing sequence of
nonnegative reals bounded above by $2(\theta-\alpha)/(2h-1)$. If $k>0$, suppose
$\alpha+\sum_{i<k-1}a_i+a_{k-1}/2\le1-\theta$. Then $\alpha+\sum_{i<k}a_i$ is
at most the maximum of $(2h(1-\theta)-\alpha)/(2h-1)$ and
$(2(h-1)\theta+\alpha)/(2h-1)$. This is the bound in Lemma 10, without requiring
that $h$ be minimal. -/
public theorem combined_exponent_le {a : ℕ → ℝ} {h k : ℕ} {α θ : ℝ}
    (hh : 0 < h) (hα : α ≤ θ)
    (ha : ∀ i < k, 0 ≤ a i) (hanti : ∀ i j, i ≤ j → j < k → a j ≤ a i)
    (hcap : ∀ i < k, a i ≤ 2 * (θ - α) / (2 * (h : ℝ) - 1))
    (hstop : 0 < k → α + (∑ i ∈ Finset.range (k - 1), a i) + a (k - 1) / 2 ≤ 1 - θ) :
    α + (∑ i ∈ Finset.range k, a i) ≤ max
      ((2 * h * (1 - θ) - α) / (2 * h - 1)) ((2 * ((h : ℝ) - 1) * θ + α) / (2 * h - 1)) := by
  have hh₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  let d : ℝ := 2 * h - 1
  have hd : 0 < d := by dsimp [d]; linarith
  rcases lt_or_ge k h with hkh | hkh
  · have hk : (k : ℝ) ≤ h - 1 := by
      have hr : (k : ℝ) + 1 ≤ h := by exact_mod_cast (Nat.succ_le_of_lt hkh)
      linarith
    have hu : 0 ≤ 2 * (θ - α) / d := div_nonneg (by linarith) hd.le
    apply le_max_of_le_right
    apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ (α + ((h : ℝ) - 1) * (2 * (θ - α) / d)) * d :=
        mul_le_mul_of_nonneg_right (add_le_add_right
          ((sum_range_le_mul hcap).trans (mul_le_mul_of_nonneg_right hk hu)) _) hd.le
      _ = α * d + ((h : ℝ) - 1) * ((2 * (θ - α) / d) * d) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd.ne']; dsimp [d]; ring
  · have hk : 0 < k := hh.trans_le hkh
    have hs := hstop hk
    have hm := last_le_of_stop hh hkh ha hanti hs
    have hsum : (∑ i ∈ Finset.range k, a i) =
        (∑ i ∈ Finset.range (k - 1), a i) + a (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    apply le_max_of_le_left
    apply (le_div_iff₀ hd).mpr
    rw [hsum]
    have hb := mul_le_mul_of_nonneg_right (show α + (∑ i ∈ Finset.range (k - 1), a i) +
        a (k - 1) ≤ 1 - θ + a (k - 1) / 2 by linarith) hd.le
    dsimp [d] at hb
    dsimp [d]
    nlinarith only [hb, hm]

/-- **Balanced exponents at the first crossing.** Let $h\ge1$, $k\ge0$, and
$\tfrac12-2h(\theta-\tfrac12)\le\alpha\le\theta$. Suppose $a_0,\ldots,a_k$ is
nonincreasing, nonnegative, and bounded above by $2(\theta-\alpha)/(2h-1)$.
If $k>0$, suppose $\alpha+\sum_{i<k-1}a_i+a_{k-1}/2\le1-\theta$. Write
$\gamma_1=\alpha+\sum_{i<k}a_i$ and $\gamma_2=1-(\gamma_1+a_k)$. If
$1-\theta\le\gamma_1+a_k/2$, then $|\gamma_1-\gamma_2|\le2\theta-1$.
This is the bound in Lemma 11. -/
public theorem abs_sub_exponents_le {a : ℕ → ℝ} {h k : ℕ} {α θ : ℝ}
    (hh : 0 < h) (hα : α ≤ θ) (hθ : 1 / 2 - 2 * h * (θ - 1 / 2) ≤ α)
    (ha : ∀ i ≤ k, 0 ≤ a i) (hanti : ∀ i j, i ≤ j → j ≤ k → a j ≤ a i)
    (hcap : ∀ i ≤ k, a i ≤ 2 * (θ - α) / (2 * (h : ℝ) - 1))
    (hstop : 0 < k → α + (∑ i ∈ Finset.range (k - 1), a i) + a (k - 1) / 2 ≤ 1 - θ)
    (hcross : 1 - θ ≤ α + (∑ i ∈ Finset.range k, a i) + a k / 2) :
    |(α + ∑ i ∈ Finset.range k, a i) - (1 - (α + ∑ i ∈ Finset.range k, a i) - a k)| ≤
      2 * θ - 1 := by
  have hh₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  let d : ℝ := 2 * h - 1
  have hd : 0 < d := by dsimp [d]; linarith
  apply abs_le.mpr
  refine ⟨by linarith, ?_⟩
  rcases lt_or_ge k h with hkh | hkh
  · have hk : 2 * (k : ℝ) + 1 ≤ d := by
      have hr : (k : ℝ) + 1 ≤ h := by exact_mod_cast (Nat.succ_le_of_lt hkh)
      dsimp [d]
      linarith
    let u := 2 * (θ - α) / d
    have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
    have hsum : (∑ i ∈ Finset.range k, a i) ≤ k * u :=
      sum_range_le_mul fun i hi => hcap i hi.le
    have hl := hcap k le_rfl
    have hm := mul_le_mul_of_nonneg_right hk hu
    have hdu : d * u = 2 * (θ - α) := by dsimp [u]; field_simp
    linarith
  · have hk : 0 < k := hh.trans_le hkh
    have hm := last_le_of_stop hh hkh (fun i hi => ha i hi.le)
      (fun i j hij hj => hanti i j hij hj.le) (hstop hk)
    have hv : a (k - 1) ≤ 2 * θ - 1 := by
      by_contra! hlt
      have hprod := mul_lt_mul_of_pos_left hlt (show 0 < (h : ℝ) - 1 / 2 by linarith)
      nlinarith only [hm, hθ, hprod]
    have hv' := hanti (k - 1) k (Nat.sub_le _ _) le_rfl
    have hsum : (∑ i ∈ Finset.range k, a i) =
        (∑ i ∈ Finset.range (k - 1), a i) + a (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    rw [hsum]
    linarith [hstop hk]

end Buchstab
end MetaMathlibExt
