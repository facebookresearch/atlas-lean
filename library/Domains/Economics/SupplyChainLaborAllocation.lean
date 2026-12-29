/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Efficient labor allocation along a supply chain

Throughout, $0 < \alpha < 1$, the total labor is $l > 0$, and the productivities $z_n > 0$ of the
stages $n = 0, 1, 2, \dots$ of a single supply chain satisfy
$\sum_n \alpha^n \lvert \log z_n \rvert < \infty$. Stage $n$ receives labor $l_n > 0$, and the
consumption the chain delivers is
$c = \prod_n \bigl(z_n l_n^{1-\alpha} / (\alpha^\alpha (1-\alpha)^{1-\alpha})\bigr)^{\alpha^n}$,
the infinite product being read through the series of logarithms. Under these assumptions the
maximal consumption with total labor at most $l$ is $l \prod_n z_n^{\alpha^n}$, attained by the
allocation $l_n = (1-\alpha)\alpha^n l$.

## Main results

* `Domains.Economics.SupplyChainLaborAllocation.efficient_labor_allocation`: under the assumptions
  above, the maximum of $c$ over the allocations with total labor at most $l$ is
  $l \prod_n z_n^{\alpha^n}$.

## Implementation notes

* The condition $\sum_n l_n \le l$ on positive terms is stated as: the series converges and its sum
  is at most $l$.
* The page reads $c$ through the series of logarithms
  $\sum_n \alpha^n \log\bigl(z_n l_n^{1-\alpha} / (\alpha^\alpha (1-\alpha)^{1-\alpha})\bigr)$,
  which, under the assumptions above, converges or diverges to $-\infty$; $c$ is the exponential
  of its sum, and $c = 0$ when it diverges. The theorem states this without a value for a
  divergent series: for every allocation, either the series converges and the exponential of its
  sum is at most the bound, or its partial sums tend to $-\infty$. The bound
  $l \prod_n z_n^{\alpha^n}$ is written $l \exp \sum_n \alpha^n \log z_n$, the same reading of the
  infinite product.
* The proof compares each allocation with the optimal one through $\log y \le y - 1$.
* The card's sibling page *Random techniques and supply chains* is modelled on main by
  `MathlibExt.Economics.RandomTechniquesAndSupplyChainsWanted.randomTechniquesAndSupplyChains`.

## References

* [E. Oberfield, *A theory of input–output architecture*][oberfield2018architecture] (not read;
  unverified)
-/

public section

open Filter Finset Real Topology

namespace Domains.Economics.SupplyChainLaborAllocation

/-- **Efficient labor allocation along a supply chain.** Let $\alpha \in (0, 1)$, let
$z_0, z_1, \dots > 0$ satisfy $\sum_n \alpha^n \lvert \log z_n \rvert < \infty$, and let $l > 0$.
For labor allocations $(l_n)_{n \ge 0}$ with $l_n > 0$ and $\sum_n l_n \le l$, let
$c\bigl((l_n)\bigr) = \prod_{n=0}^\infty \bigl(z_n l_n^{1-\alpha} /
(\alpha^\alpha (1-\alpha)^{1-\alpha})\bigr)^{\alpha^n}$, the infinite product being understood
through the series of logarithms, which converges or diverges to $-\infty$. The maximum of $c$ over
such allocations is $l \prod_{n=0}^\infty z_n^{\alpha^n}$.

Here, for every allocation, either the series of logarithms converges and $c$, the exponential of
its sum, is at most $l \prod_n z_n^{\alpha^n} = l \exp \sum_n \alpha^n \log z_n$, or its partial
sums tend to $-\infty$ (and $c = 0$); and some allocation attains the bound.

Source: [E. Oberfield, *A theory of input–output architecture* (Section 2.4, the discussion of
efficiency after Proposition 1, page 570)][oberfield2018architecture] (not read; unverified). -/
theorem efficient_labor_allocation {α l : ℝ} {z : ℕ → ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hz : ∀ n, 0 < z n) (hzs : Summable fun n => α ^ n * |log (z n)|) (hl : 0 < l) :
    (∀ L : ℕ → ℝ, (∀ n, 0 < L n) → Summable L → ∑' n, L n ≤ l →
      (¬ Summable (fun n => α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) →
        Tendsto (fun N => ∑ n ∈ range N,
          α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) atTop atBot) ∧
      (Summable (fun n => α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) →
        exp (∑' n, α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) ≤
          l * exp (∑' n, α ^ n * log (z n)))) ∧
    ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧ Summable L ∧ ∑' n, L n ≤ l ∧
      Summable (fun n => α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) ∧
      exp (∑' n, α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) =
        l * exp (∑' n, α ^ n * log (z n)) := by
  have hα₁' : 0 < 1 - α := sub_pos.2 hα₁
  set c₀ := α * log α + (1 - α) * log (1 - α) with hc₀
  -- The logarithm of a factor of `c`.
  have hterm : ∀ (L : ℕ → ℝ), (∀ n, 0 < L n) → ∀ n,
      α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α))) =
        α ^ n * log (z n) + (1 - α) * (α ^ n * log (L n)) - c₀ * α ^ n := by
    intro L hL n
    have h₁ : 0 < L n ^ (1 - α) := rpow_pos_of_pos (hL n) _
    have h₂ : 0 < α ^ α := rpow_pos_of_pos hα₀ _
    have h₃ : 0 < (1 - α) ^ (1 - α) := rpow_pos_of_pos hα₁' _
    rw [log_div (mul_pos (hz n) h₁).ne' (mul_pos h₂ h₃).ne', log_mul (hz n).ne' h₁.ne',
      log_mul h₂.ne' h₃.ne', log_rpow (hL n), log_rpow hα₀, log_rpow hα₁', hc₀]
    ring
  -- The geometric series and the series of the logarithms of the productivities.
  have hgeo : HasSum (fun n : ℕ => α ^ n) (1 - α)⁻¹ := hasSum_geometric_of_lt_one hα₀.le hα₁
  have hngeo : HasSum (fun n : ℕ => (n : ℝ) * α ^ n) (α / (1 - α) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [norm_eq_abs, abs_of_pos hα₀])
  have hza : Summable fun n => α ^ n * log (z n) :=
    hzs.of_norm_bounded fun n => by rw [norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα₀.le n)]
  set A := ∑' n, α ^ n * log (z n) with hA
  have hzA : HasSum (fun n => α ^ n * log (z n)) A := hza.hasSum
  -- The optimal allocation `(1 - α) α ^ n l` and the series of its logarithms.
  have hstar : ∀ n, 0 < (1 - α) * α ^ n * l := fun n => mul_pos (mul_pos hα₁' (pow_pos hα₀ n)) hl
  have hustar : HasSum (fun n : ℕ => α ^ n * log ((1 - α) * α ^ n * l))
      ((log (1 - α) + log l) * (1 - α)⁻¹ + log α * (α / (1 - α) ^ 2)) := by
    have h := (hgeo.mul_left (log (1 - α) + log l)).add (hngeo.mul_left (log α))
    convert h using 1
    funext n
    rw [log_mul (mul_pos hα₁' (pow_pos hα₀ n)).ne' hl.ne', log_mul hα₁'.ne' (pow_pos hα₀ n).ne',
      log_pow]
    ring
  have e₁ : (1 - α) * (1 - α)⁻¹ = 1 := mul_inv_cancel₀ hα₁'.ne'
  have e₂ : (1 - α) * ((log (1 - α) + log l) * (1 - α)⁻¹ + log α * (α / (1 - α) ^ 2)) =
      log (1 - α) + log l + α * log α / (1 - α) := by
    field_simp
  have e₃ : c₀ * (1 - α)⁻¹ = α * log α / (1 - α) + log (1 - α) := by
    rw [hc₀]
    field_simp
  refine ⟨fun L hL hLs hLl => ⟨fun hns => ?_, fun hs => ?_⟩, ?_⟩
  · -- A divergent series of logarithms diverges to `-∞`.
    have hLle : ∀ n, L n ≤ l := fun n =>
      (hLs.le_tsum n fun j _ => (hL j).le).trans hLl
    have hv : ∀ n, 0 ≤ α ^ n * log l - α ^ n * log (L n) := fun n => by
      rw [← mul_sub]
      exact mul_nonneg (pow_nonneg hα₀.le n) (sub_nonneg.2 (log_le_log (hL n) (hLle n)))
    have hvns : ¬ Summable fun n => α ^ n * log l - α ^ n * log (L n) := by
      intro hvs
      apply hns
      have hu : Summable fun n => α ^ n * log (L n) := by
        have h := (hgeo.summable.mul_right (log l)).sub hvs
        convert h using 1
        funext n
        ring
      have h := (hza.add (hu.mul_left (1 - α))).sub (hgeo.summable.mul_left c₀)
      convert h using 1
      funext n
      exact hterm L hL n
    have hvtop := (not_summable_iff_tendsto_nat_atTop_of_nonneg hv).1 hvns
    have hconv := ((hzA.add ((hgeo.mul_right (log l)).mul_left (1 - α))).sub
      (hgeo.mul_left c₀)).tendsto_sum_nat
    have hsplit : ∀ N, ∑ n ∈ range N,
        α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α))) =
          ∑ n ∈ range N, (α ^ n * log (z n) + (1 - α) * (α ^ n * log l) - c₀ * α ^ n) +
            -((1 - α) * ∑ n ∈ range N, (α ^ n * log l - α ^ n * log (L n))) := by
      intro N
      rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [hterm L hL n]
      ring
    simp_rw [hsplit]
    exact hconv.add_atBot (tendsto_neg_atTop_atBot.comp (hvtop.const_mul_atTop hα₁'))
  · -- A convergent series of logarithms is at most the bound.
    have hu : Summable fun n => α ^ n * log (L n) := by
      have h := ((hs.sub hza).add (hgeo.summable.mul_left c₀)).mul_left (1 - α)⁻¹
      convert h using 1
      funext n
      rw [hterm L hL n]
      field_simp
      ring
    have hineq : ∀ n : ℕ, (1 - α) * (α ^ n * log (L n)) -
        (1 - α) * (α ^ n * log ((1 - α) * α ^ n * l)) ≤ L n / l - (1 - α) * α ^ n := by
      intro n
      have hw : 0 < (1 - α) * α ^ n := mul_pos hα₁' (pow_pos hα₀ n)
      have h := log_le_sub_one_of_pos (div_pos (hL n) (hstar n))
      rw [log_div (hL n).ne' (hstar n).ne'] at h
      calc _ = (1 - α) * α ^ n * (log (L n) - log ((1 - α) * α ^ n * l)) := by ring
        _ ≤ (1 - α) * α ^ n * (L n / ((1 - α) * α ^ n * l) - 1) :=
          mul_le_mul_of_nonneg_left h hw.le
        _ = L n / l - (1 - α) * α ^ n := by
          field_simp
    have hle := hasSum_le hineq ((hu.hasSum.mul_left (1 - α)).sub (hustar.mul_left (1 - α)))
      ((hLs.hasSum.div_const l).sub (hgeo.mul_left (1 - α)))
    rw [e₁, e₂] at hle
    have hLl' : (∑' n, L n) / l ≤ 1 := (div_le_one hl).2 hLl
    have hsum : ∑' n, α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α))) =
        A + (1 - α) * ∑' n, α ^ n * log (L n) - c₀ * (1 - α)⁻¹ := by
      refine HasSum.tsum_eq ?_
      have h := (hzA.add (hu.hasSum.mul_left (1 - α))).sub (hgeo.mul_left c₀)
      convert h using 1
      funext n
      exact hterm L hL n
    calc exp (∑' n, α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α))))
        ≤ exp (log l + A) := by
          rw [exp_le_exp, hsum, e₃]
          linarith
      _ = l * exp A := by rw [exp_add, exp_log hl]
  · -- The allocation `(1 - α) α ^ n l` attains the bound.
    have hLstar : HasSum (fun n : ℕ => (1 - α) * α ^ n * l) l := by
      have h := (hgeo.mul_left (1 - α)).mul_right l
      rwa [e₁, one_mul] at h
    have hT : HasSum
        (fun n => α ^ n * log (z n * ((1 - α) * α ^ n * l) ^ (1 - α) /
          (α ^ α * (1 - α) ^ (1 - α))))
        (A + (1 - α) * ((log (1 - α) + log l) * (1 - α)⁻¹ + log α * (α / (1 - α) ^ 2)) -
          c₀ * (1 - α)⁻¹) := by
      have h := (hzA.add (hustar.mul_left (1 - α))).sub (hgeo.mul_left c₀)
      convert h using 1
      funext n
      exact hterm _ hstar n
    refine ⟨fun n => (1 - α) * α ^ n * l, hstar, hLstar.summable, hLstar.tsum_eq.le,
      hT.summable, ?_⟩
    rw [hT.tsum_eq, e₂, e₃, show A + (log (1 - α) + log l + α * log α / (1 - α)) -
      (α * log α / (1 - α) + log (1 - α)) = log l + A by ring, exp_add, exp_log hl]

end Domains.Economics.SupplyChainLaborAllocation
