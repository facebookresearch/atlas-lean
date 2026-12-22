/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Actuarial.CappedLossLayer
public import Domains.Economics.Finance.ValueAtRisk
import Mathlib.Tactic.Linarith

/-!
# Value at risk of the total cost under a stop-loss treaty

The value at risk of an insurer's total cost, retained loss plus premium, under a stop-loss
treaty (`valueAtRisk_totalCost_stopLoss`).
-/

public section

namespace Domains.Economics.Actuarial

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Finance.ValueAtRisk (valueAtRisk)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

-- The survival function of `X` is one minus its distribution function.
private theorem measureReal_lt_eq (hX : AEMeasurable X P) (x : ℝ) :
    P.real {ω | x < X ω} = 1 - cdf (P.map X) x := by
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
  rfl

omit [IsProbabilityMeasure P] in
-- Below `b > 0`, the distribution function is strictly below its value at `b`.
private theorem cdf_lt_cdf (hinj : InjOn (cdf (P.map X)) (Ioi 0)) {b z : ℝ} (hb : 0 < b)
    (hz : z < b) : cdf (P.map X) z < cdf (P.map X) b := by
  have hstrict : ∀ {y : ℝ}, 0 < y → y < b → cdf (P.map X) y < cdf (P.map X) b := fun hy hyb =>
    lt_of_le_of_ne (monotone_cdf _ hyb.le)
      fun e => hyb.ne (hinj (mem_Ioi.2 hy) (mem_Ioi.2 hb) e)
  rcases lt_or_ge 0 z with h0 | h0
  · exact hstrict h0 hz
  · exact (monotone_cdf _ (h0.trans (half_pos hb).le)).trans_lt (hstrict (half_pos hb)
      (half_lt_self hb))

-- The distribution function of `min X d + δ`: `1` from `d + δ` on, and that of `X` at `y - δ`
-- below it.
private theorem cdf_map_totalCost (hX : AEMeasurable X P) (d δ y : ℝ) :
    cdf (P.map fun ω => min (X ω) d + δ) y =
      if d + δ ≤ y then 1 else cdf (P.map X) (y - δ) := by
  have hT : AEMeasurable (fun ω => min (X ω) d + δ) P :=
    ((continuous_id.min continuous_const).add continuous_const).measurable.comp_aemeasurable hX
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hT measurableSet_Iic]
  split_ifs with hy
  · have : (fun ω => min (X ω) d + δ) ⁻¹' Iic y = univ :=
      eq_univ_of_forall fun ω => by
        simp only [mem_preimage, mem_Iic]
        linarith [min_le_right (X ω) d]
    rw [this, probReal_univ]
  · rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hX measurableSet_Iic]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Iic]
    constructor
    · intro h
      rcases le_total (X ω) d with hXd | hXd
      · rw [min_eq_left hXd] at h
        linarith
      · rw [min_eq_right hXd] at h
        linarith
    · intro h
      linarith [min_le_left (X ω) d]

-- A level in `(0, 1)` whose cdf is reached at `v` and not below it has quantile `v`.
private theorem cdfQuantile_eq_of (μ : Measure ℝ) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (h1 : u ≤ cdf μ v) (h2 : ∀ y < v, cdf μ y < u) : cdfQuantile μ u = v := by
  refine le_antisymm ((cdfQuantile_le_iff μ hu).2 h1) (not_lt.1 fun h => ?_)
  exact (h2 _ h).not_ge ((cdfQuantile_le_iff μ hu).1 le_rfl)

/-- **Value at risk of the total cost under a stop-loss treaty.** Let $X$ be a real random
variable on a probability space $(\Omega, P)$ whose distribution function $F_X$ is one-to-one
on $(0, \infty)$, and let $S_X(x) = \Pr\{X > x\}$ be its survival function. Let $d > 0$ and
$\rho \in \mathbb{R}$, let $\delta(d) = (1 + \rho)\,\mathbb E[(X - d)_+]$ be the premium of a
stop-loss treaty with retention $d$, and let $T = X \wedge d + \delta(d)$ be the total cost,
where $X \wedge d = \min(X, d)$. For $0 < \alpha < S_X(0)$ let
$\mathrm{VaR}_T(d, \alpha) = \inf\{x : \Pr\{T > x\} \le \alpha\}$, and let $q$ be a real number
with $S_X(q) = \alpha$, that is, $q = S_X^{-1}(\alpha)$. Then

$$
\mathrm{VaR}_T(d, \alpha) =
\begin{cases} d + \delta(d), & d \le q, \\ q + \delta(d), & d > q, \end{cases}
$$

and, for fixed $d$, $\mathrm{VaR}_T(d, \alpha') = d + \delta(d)$ for every
$\alpha' \in (0, S_X(d)]$.

Conventions: $\mathrm{VaR}_T(d, \alpha)$ is the repository's value at risk of the law of $T$ at
level $1 - \alpha$, its lower $(1 - \alpha)$-quantile, and $\mathbb E[(X - d)_+]$ is the
repository's stop-loss transform of $X$ at $d$, which is $0$ when $(X - d)_+$ is not integrable.
Expressing $S_X^{-1}(\alpha)$ through a real $q$ with $S_X(q) = \alpha$ is introduced here. The
theorem does not require the page's assumptions $X \ge 0$ and $\rho > 0$, nor the continuity of
$F_X$ on $(0, \infty)$.

Source: as stated on the repository page [Value at risk of the total cost under a stop-loss
treaty](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/optimal-stop-loss-retention-under-var-and-cte/value-at-risk-of-the-total-cost-under-stop-loss.md),
which credits [J. Cai and K. S. Tan, *Optimal retention for a stop-loss reinsurance under the
VaR and CTE risk measures* (equations (2.1)–(2.3) and Proposition 2.1, formula
(2.4))][cai2007optimal] (not read; unverified). -/
theorem valueAtRisk_totalCost_stopLoss (hX : AEMeasurable X P)
    (hinj : InjOn (cdf (P.map X)) (Ioi 0)) {d : ℝ} (hd : 0 < d) (ρ : ℝ) {α q : ℝ} (hα : 0 < α)
    (hαS : α < P.real {ω | 0 < X ω}) (hq : P.real {ω | q < X ω} = α) :
    valueAtRisk (P.map fun ω => min (X ω) d + (1 + ρ) * stopLossTransform P X d) (1 - α) =
        (if d ≤ q then d + (1 + ρ) * stopLossTransform P X d
          else q + (1 + ρ) * stopLossTransform P X d) ∧
      ∀ α' ∈ Ioc 0 (P.real {ω | d < X ω}),
        valueAtRisk (P.map fun ω => min (X ω) d + (1 + ρ) * stopLossTransform P X d)
          (1 - α') = d + (1 + ρ) * stopLossTransform P X d := by
  set δ := (1 + ρ) * stopLossTransform P X d
  rw [measureReal_lt_eq hX] at hαS hq
  have hq0 : 0 < q := by
    by_contra h
    have := monotone_cdf (P.map X) (not_lt.1 h)
    linarith
  have hcdf1 : cdf (P.map X) d ≤ 1 := cdf_le_one _ _
  refine ⟨?_, fun α' hα' => ?_⟩
  · have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [cdf_nonneg (P.map X) 0], by linarith⟩
    refine cdfQuantile_eq_of _ hu ?_ fun y hy => ?_
    · split_ifs with hdq
      · rw [cdf_map_totalCost hX, ite_eq_left le_rfl]
        linarith
      · rw [cdf_map_totalCost hX, ite_eq_right (by linarith), add_sub_cancel_right]
        linarith
    · rw [cdf_map_totalCost hX]
      have hy' : y - δ < q := by split_ifs at hy <;> linarith
      have hyd : ¬ d + δ ≤ y := by split_ifs at hy <;> linarith
      rw [ite_eq_right hyd]
      linarith [cdf_lt_cdf hinj hq0 hy']
  · rw [measureReal_lt_eq hX] at hα'
    obtain ⟨h0, hle⟩ := hα'
    have hlt := cdf_lt_cdf hinj hd (half_lt_self hd)
    have hu : 1 - α' ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [cdf_nonneg (P.map X) (d / 2)], by linarith⟩
    refine cdfQuantile_eq_of _ hu ?_ fun y hy => ?_
    · rw [cdf_map_totalCost hX, ite_eq_left le_rfl]
      linarith
    · rw [cdf_map_totalCost hX, ite_eq_right (by linarith)]
      linarith [cdf_lt_cdf hinj hd (show y - δ < d by linarith)]

end Domains.Economics.Actuarial
