/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Revenue bounds at all anonymous prices are closed under weak limits

Let finitely many bidders `ι` have independent values whose laws `ν x i` depend on a parameter
`x`. At a common price `p`, ties accepting, the expected receipt is
`∫ v, anonymousReceipt p v ∂Measure.pi (ν x) = p * (1 - ∏ i, (ν x i) (-∞, p))`
(`expectedAnonymousRevenue_eq`).

A bound at one fixed price need not define a closed set. For a bidder with deterministic value
`t`, the receipt at price `2` is `0` for `t < 2` and `2` for `t = 2`. The point masses converge
weakly as `t` increases to `2`, but the expected receipt jumps up at the limit. A bound at
*every* price strictly above a threshold does define a closed set.

* `isClosed_setOf_forall_integral_anonymousReceipt_le`: for every real threshold `c` and bound
  `B`, the parameters `x` with `∫ v, anonymousReceipt p v ∂Measure.pi (ν x) ≤ B` for all `p > c`
  form a closed set, whenever each marginal `x ↦ ν x i` is continuous for the weak topology on
  probability measures. No moment, regularity, density or atom-free assumption is made.

The proof compares the tie-accepting receipt at `p` with strict-sale receipts
`q * P(some value > q)` at prices `q < p`. The strict-sale event is open, so by the portmanteau
theorem its probability is lower semicontinuous in the product law, and the product of
probability measures is weakly continuous in its factors. As `q` increases to `p`, the strict
receipt tends to the tie-accepting receipt at `p`, because the left limit of the CDF
`y ↦ μ (-∞, y]` at `p` is `μ (-∞, p)`.

For `c = B = 1` this is the finite-price part of the normalized pricing constraint (C0) of
Program (P0) in Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.4. They write `p ∈ (1, ∞]`
and use left-continuous CDFs (§2.1). Here the price is real. The paper motivates the constraint;
the closedness theorem is proved here from weak convergence, not quoted from the paper.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The strict-sale event `{v | ∃ i, q < v i}` has probability `1 - ∏ i, μ i ((-∞, q])`. -/
private lemma measureReal_strictSale {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (q : ℝ) :
    (Measure.pi μ).real {v | ∃ i, q < v i} = 1 - ∏ i, (μ i).real (Iic q) := by
  classical
  let N := univ.pi (fun _ : ι => Iic q)
  have hm : MeasurableSet N :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Iic)
  have hsale : {v : ι → ℝ | ∃ i, q < v i} = Nᶜ := by
    ext v
    simp only [N, mem_compl_iff, mem_univ_pi, mem_Iic, mem_ofPred_eq, not_forall, not_le]
  rw [hsale, measureReal_compl hm, probReal_univ]
  simp only [N, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

/-- The left limit of `y ↦ μ ((-∞, y])` at `p` is `μ ((-∞, p))`. -/
private lemma tendsto_measureReal_Iic_nhdsLT (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    Tendsto (fun y => μ.real (Iic y)) (𝓝[<] p) (𝓝 (μ.real (Iio p))) := by
  have hl : Function.leftLim (cdf μ) p = μ.real (Iio p) := by
    have h := (cdf μ).measure_Iio (tendsto_cdf_atBot μ) p
    rw [measure_cdf, sub_zero] at h
    have h0 : 0 ≤ Function.leftLim (cdf μ) p :=
      (cdf_nonneg μ (p - 1)).trans ((monotone_cdf μ).le_leftLim (by linarith))
    rw [measureReal_def, h, ENNReal.toReal_ofReal h0]
  have h := (monotone_cdf μ).tendsto_leftLim p
  rw [hl] at h
  have he : (fun y => μ.real (Iic y)) = cdf μ := funext fun y => (cdf_eq_real μ y).symm
  rw [he]
  exact h

/-- **Bounds at all anonymous prices above a threshold are closed under weak limits.** Let
finitely many bidders `ι` have independent values, bidder `i`'s value having law `ν x i`, a
probability measure on `ℝ` that depends on a parameter `x` in a topological space `X`; assume each
`x ↦ ν x i` is continuous for the weak topology on probability measures. For every real threshold
`c` and bound `B`, the set of `x` such that the expected receipt at every common price `p > c`,
ties accepting, is at most `B`,
`∫ v, anonymousReceipt p v ∂Measure.pi (fun i => ν x i) ≤ B`, is closed. The laws may be
unbounded, need no finite moments, regularity or densities, and may have atoms.

The conclusion need not hold for a single fixed price or for all `p ≥ c`: with one bidder of
deterministic value `t`, the bound `B = 0` at price `2`, or at every price `p ≥ 2`, holds exactly
when `t < 2`. At equality the bidder buys. For independent values, the refusal factors at a
tie-accepting price use `(-∞, p)`, not `(-∞, p]`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.4, Program (P0), constraint (C0),
for the motivating normalized price bound. Its finite-price part takes `c = B = 1`. The closedness
statement here is a consequence of weak convergence, not a theorem quoted from that paper. -/
theorem isClosed_setOf_forall_integral_anonymousReceipt_le {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] {ν : X → ι → ProbabilityMeasure ℝ} (hν : ∀ i, Continuous fun x => ν x i)
    (c B : ℝ) :
    IsClosed {x | ∀ p > c,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => (ν x i : Measure ℝ)) ≤ B} := by
  classical
  simp only [expectedAnonymousRevenue_eq]
  have hprod (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (s : Set ℝ) :
      ∏ i, (μ i).real s ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun _ _ => measureReal_le_one
  -- the complement is open: a price beating `B` at `x` beats it near `x`
  have key (x : X) (hx : ∃ p > c, B < p * (1 - ∏ i, ((ν x i : Measure ℝ)).real (Iio p))) :
      ∀ᶠ y in 𝓝 x, ∃ p > c, B < p * (1 - ∏ i, ((ν y i : Measure ℝ)).real (Iio p)) := by
    obtain ⟨p, hpc, hpB⟩ := hx
    rcases lt_or_ge B 0 with hB | hB
    · -- A negative bound fails at every positive price above `c`, whatever the laws.
      refine Eventually.of_forall fun y => ⟨max c 0 + 1, by linarith [le_max_left c 0], ?_⟩
      have h1 := hprod (fun i => (ν y i : Measure ℝ)) (Iio (max c 0 + 1))
      have : 0 ≤ max c 0 + 1 := by linarith [le_max_right c 0]
      nlinarith
    -- Here `p > 0`, and a strict-sale price `q ∈ (max c 0, p)` already beats `B`.
    have hp0 : 0 < p := by
      by_contra h
      push Not at h
      have h1 := hprod (fun i => (ν x i : Measure ℝ)) (Iio p)
      nlinarith
    have hlim : Tendsto (fun q => q * (1 - ∏ i, ((ν x i : Measure ℝ)).real (Iic q))) (𝓝[<] p)
        (𝓝 (p * (1 - ∏ i, ((ν x i : Measure ℝ)).real (Iio p)))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_const_nhds.sub
        (tendsto_finsetProd _ fun i _ => tendsto_measureReal_Iic_nhdsLT _ p))
    obtain ⟨q, hqB, hq⟩ :=
      ((hlim.eventually (lt_mem_nhds hpB)).and (Ioo_mem_nhdsLT (max_lt hpc hp0))).exists
    have hq0 : 0 < q := lt_of_le_of_lt (le_max_right _ _) hq.1
    have hqc : c < q := lt_of_le_of_lt (le_max_left _ _) hq.1
    let U : Set (ι → ℝ) := {v | ∃ i, q < v i}
    have hU : IsOpen U := by
      have : U = ⋃ i, {v : ι → ℝ | q < v i} := by ext; simp [U]
      rw [this]
      exact isOpen_iUnion fun i => isOpen_lt continuous_const (continuous_apply i)
    let P : X → ProbabilityMeasure (ι → ℝ) := fun y => ProbabilityMeasure.pi (ν y)
    have hP : Continuous P := ProbabilityMeasure.continuous_pi.comp (continuous_pi hν)
    have hPU (y : X) : ((P y : Measure (ι → ℝ))).real U =
        1 - ∏ i, ((ν y i : Measure ℝ)).real (Iic q) := measureReal_strictSale _ q
    have hBq : 0 ≤ B / q := div_nonneg hB hq0.le
    have hx : ENNReal.ofReal (B / q) < (P x : Measure (ι → ℝ)) U := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal hBq (measure_ne_top _ _), ← measureReal_def, hPU,
        div_lt_iff₀ hq0]
      linarith
    have hev := eventually_lt_of_lt_liminf (lt_of_lt_of_le hx
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hP.tendsto x) hU))
    filter_upwards [hev] with y hy
    refine ⟨q, hqc, ?_⟩
    rw [ENNReal.ofReal_lt_iff_lt_toReal hBq (measure_ne_top _ _), ← measureReal_def,
      div_lt_iff₀ hq0] at hy
    have hsub : U ⊆ {v : ι → ℝ | ∃ i, q ≤ v i} := fun v ⟨i, hi⟩ => ⟨i, hi.le⟩
    have hmono := measureReal_mono (μ := (P y : Measure (ι → ℝ))) hsub
    have hsale := anonymousSaleProbability_eq (fun i => (ν y i : Measure ℝ)) q
    change (Measure.pi fun i => (ν y i : Measure ℝ)).real U ≤
      (Measure.pi fun i => (ν y i : Measure ℝ)).real {v | ∃ i, q ≤ v i} at hmono
    rw [hsale] at hmono
    change B < (Measure.pi fun i => (ν y i : Measure ℝ)).real U * q at hy
    nlinarith
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : ∃ p > c, B < p * (1 - ∏ i, ((ν x i : Measure ℝ)).real (Iio p)) := by
    simpa using hx
  filter_upwards [key x hx'] with y hy
  simpa using hy

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
