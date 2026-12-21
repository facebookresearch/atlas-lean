/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiProgram
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The ex ante upper bound `ρ M` for raw-regular laws

Finitely many bidders `i` have independent values: bidder `i`'s value has probability law `ν i` on
`[0, ∞)` (`ν i (Iio 0) = 0`), and the profile has law `Measure.pi ν`. The quantile price is `P(q) =
quantilePrice (ν i) q = sSup {v | q ≤ ν i [v, ∞)}`, a real supremum with the convention of `sSup` in
`ℝ`, and the raw revenue curve is `R q = q P(q)` (`revenueCurve`). Bidder `i` is regular when `R` is
concave on `(0, 1]` (`SingleItemPricing.IsRegular`). Posting the common price `p` earns the expected
receipt `∫ anonymousReceipt p d(∏ ν)`, a sale when some value is at least `p`. Here `alaeiRho = 1 +
V(Q⁻¹(1))`, where `Q⁻¹(1) = alaeiThreshold` is the unique `p > 1` with `alaeiQ p = 1`, and `M` is
any real bounding the expected receipt at every price `p > 0`.

This file proves only upper bounds:

* `triSale_le_acceptProb`: for `q ∈ [0, 1]` and every price `p > 0`, the triangular sale formula
  `triSale (P(q)) q p` is at most `ν [p, ∞)`. When `P(q) > 0` and `q > 0` it is the probability that
  `Tri(P(q), q)` accepts `p`; when `q = 0` or `P(q) = 0` it is `0` at every positive price.
* `sum_revenueCurve_le_alaeiRho_mul`: `∑ R_i (q_i) ≤ ρ M` at every ex ante feasible `q`, and
  `exAnteRevenue_revenueCurve_le_alaeiRho_mul`: the supremum `exAnteRevenue` of these sums over
  feasible `q`, for the fixed curves `R_i`, is at most `ρ M`.
* `integral_sum_payment_le_alaeiRho_mul_law`: under the formal mechanism hypotheses stated there
  (interim incentive compatibility at all nonnegative types against all nonnegative reports,
  nonnegative truthful interim utility at type `0`, measurable ex post feasible allocations, jointly
  integrable payments), the expected revenue is at most `ρ M`. Its interim rules are Bochner
  integrals, totalized at a report whose slice is not integrable;
  `integral_sum_payment_le_alaeiRho_mul_law_of_slices` adds integrable report slices, under which
  they are the ordinary interim expectations.

Sources. S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1 (numbering of that version; published in Games and Economic
Behavior 118 (2019)). Theorem 1.1 (p. 2) states that for one item and independent regular values the
worst-case ratio of the ex ante relaxation, program (3), to the optimal anonymous pricing revenue
(2) is `1 + V(Q⁻¹(1))`; the source writes both (2) and (3) as maxima. In §2 (p. 5) the source's
triangular bidder `Tri(v̄, q̄)` has a point mass `q̄` at `v̄`, and its pricing revenue (5) counts
the bidders with `v̄ᵢ ≥ p`; `triSale` uses the same inclusive top. Lemma 3.1 (p. 6; proof pp. 6–7)
chooses an optimal ex ante assignment `q̄` and replaces each bidder by `Tri(v̄ᵢ, q̄ᵢ)`, with the
same ex ante revenue and weakly smaller pricing revenue; `triSale_le_acceptProb` is its domination
step. The formal statements differ in these ways: regularity and the curve are the raw ones above,
with the `sSup` convention; the domination holds at every `q ∈ [0, 1]`, not only at the proof's
chosen optimizer; the ex ante revenue is the supremum `exAnteRevenue` of the fixed curves; and the
comparison is with any bound `M` on the positive-price receipts, not with an attained optimum. That
`ρ` is the least such constant is the source's Theorem 1.1; it is not proved in this file.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (acceptProb quantilePrice revenueCurve IsRegular anonymousReceipt acceptProb_nonneg
    acceptProb_le_one quantilePrice_nonneg quantilePrice_eq_zero_of_nonpos
    le_acceptProb_quantilePrice revenueCurve_mul_refusal_le real_Iio_eq_one_sub_acceptProb
    expectedAnonymousRevenue_eq)

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Triangular domination, raw curves.** Let `μ` be a probability law on `[0, ∞)` whose raw
revenue curve is concave on `(0, 1]` (`IsRegular μ`). For `q ∈ [0, 1]` and every price `p > 0`,
`triSale (quantilePrice μ q) q p ≤ acceptProb μ p = μ [p, ∞)`. When `P(q) = quantilePrice μ q > 0`
and `q > 0`, the left side is the probability that `Tri(P(q), q)`, with its point mass `q` at
`P(q)`, accepts `p`; it is `q` at `p = P(q)`. When `q = 0` or `P(q) = 0` the left side is `0` at
every positive price. At `p = P(q)` a strict tail `μ (p, ∞)` need not dominate `q`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous
pricing, arXiv:1507.02615v1, §2 (p. 5, the point mass of `Tri(v̄, q̄)` and (5)) and the domination
step in the proof of Lemma 3.1 (pp. 6–7), there at an optimal ex ante assignment; here at every `q ∈
[0, 1]`, for raw curves. -/
theorem triSale_le_acceptProb (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {q p : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : 0 < p) :
    triSale (quantilePrice μ q) q p ≤ acceptProb μ p := by
  have ht0 := acceptProb_nonneg (μ := μ) p
  rcases eq_or_lt_of_le hq.1 with hq0 | hq0
  · rw [← hq0]; simp [triSale, ht0]
  set v := quantilePrice μ q
  unfold triSale
  split_ifs with hvp
  · exact ht0
  push Not at hvp
  rcases eq_or_lt_of_le hvp with hpv | hpv
  · -- the inclusive top: `p = P(q)`, where the point mass `q` buys
    rw [← hpv]
    have hden : p * (1 - q) + p * q = p := by ring
    rw [hden, mul_div_cancel_left₀ _ hp.ne']
    rw [hpv]; exact le_acceptProb_quantilePrice h0 hq.2
  · -- below the top: the chord bound
    have hch := revenueCurve_mul_refusal_le h0 hreg hq0 hq.2 hp.le hpv
    have hR : revenueCurve μ q = q * v := rfl
    rw [hR] at hch
    have hvq : 0 < v * q := mul_pos (lt_trans hp hpv) hq0
    have hD : 0 < p * (1 - q) + v * q := by nlinarith [hq.2]
    rw [div_le_iff₀ hD]
    nlinarith

/-- **Expected receipt through acceptance probabilities.** Let finitely many bidders have
independent values with probability laws `ν i` on `ℝ`. For every real price `p`, a sale occurring
when some value is at least `p`, the expected receipt `∫ anonymousReceipt p d(∏ ν)` equals `priceRev
(fun i => acceptProb (ν i) p) p = p (1 - ∏ i, (1 - ν i [p, ∞)))`. No support, regularity or density
assumption is used. -/
theorem expectedAnonymousRevenue_eq_priceRev {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi ν = priceRev (fun i => acceptProb (ν i) p) p := by
  rw [expectedAnonymousRevenue_eq, priceRev]
  simp only [real_Iio_eq_one_sub_acceptProb]

end Law

/-! ### The upper bound -/

variable {ι : Type*} [Fintype ι]

/-- **From the triangular program to raw-regular laws.** Let finitely many bidders have independent
values with probability laws `ν i` on `[0, ∞)`, each regular (`IsRegular`, raw curve concave on `(0,
1]`). Let `c` satisfy `IsTriangularAPBound c`, and let the real `M` bound the expected receipt `∫
anonymousReceipt p d(∏ ν)` at every price `p > 0`. Then for every ex ante feasible `q` (`q i ≥ 0`,
`∑ i, q i ≤ 1`), `∑ i, revenueCurve (ν i) (q i) ≤ c M`. This is the objective at the one point `q`;
its supremum is `exAnteRevenue_revenueCurve_le_alaeiRho_mul`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous
pricing, arXiv:1507.02615v1, Lemma 3.1 (p. 6) and its proof (pp. 6–7), there at an optimal ex ante
assignment; here at every feasible `q`, for raw curves. -/
theorem sum_revenueCurve_le_mul (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) {c : ℝ}
    (hc : IsTriangularAPBound c) {M : ℝ}
    (hM : ∀ p, 0 < p → ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ M)
    {q : ι → ℝ} (hq : IsExAnteFeasible q) :
    ∑ i, revenueCurve (ν i) (q i) ≤ c * M := by
  classical
  set e := Fintype.equivFin ι
  set n := Fintype.card ι
  have hqi := hq.mem_Icc
  set vb : Fin n → ℝ := fun k => quantilePrice (ν (e.symm k)) (q (e.symm k))
  set qb : Fin n → ℝ := fun k => q (e.symm k)
  have hvb0 : ∀ k, 0 ≤ vb k := fun k => by
    rcases eq_or_lt_of_le (hqi (e.symm k)).1 with h | h
    · simp only [vb, ← h, quantilePrice_eq_zero_of_nonpos le_rfl, le_refl]
    · exact quantilePrice_nonneg (h0 _) h (hqi _).2
  have hqb0 : ∀ k, 0 ≤ qb k := fun k => (hqi _).1
  have hsum : ∑ k, qb k = ∑ i, q i := e.symm.sum_comp q
  have hobj : ∑ k, vb k * qb k = ∑ i, revenueCurve (ν i) (q i) := by
    have : ∀ i, quantilePrice (ν i) (q i) * q i = revenueCurve (ν i) (q i) := fun i =>
      mul_comm _ _
    simp only [vb, qb, this]
    exact e.symm.sum_comp fun i => revenueCurve (ν i) (q i)
  rw [← hobj]
  refine hc n vb qb hvb0 hqb0 (hsum ▸ hq.2) M fun p hp => ?_
  have hdom : ∀ k, triSale (vb k) (qb k) p ≤ acceptProb (ν (e.symm k)) p := fun k =>
    triSale_le_acceptProb (h0 _) (hreg _) (hqi _) hp
  have hle := priceRev_le_priceRev hp.le hdom fun k => acceptProb_le_one (μ := ν (e.symm k)) p
  refine hle.trans (le_of_eq_of_le ?_ (hM p hp))
  rw [expectedAnonymousRevenue_eq_priceRev]
  simp only [priceRev]
  congr 2
  exact e.symm.prod_comp fun i => 1 - acceptProb (ν i) p

/-- **`∑ R_i (q_i) ≤ ρ M` at a feasible point.** Let finitely many bidders have independent values
with probability laws `ν i` on `[0, ∞)`, each regular (`IsRegular`, raw curve concave on `(0, 1]`),
and let the real `M` bound the expected receipt `∫ anonymousReceipt p d(∏ ν)` at every price `p >
0`. Then for every ex ante feasible `q` (`q i ≥ 0`, `∑ i, q i ≤ 1`), `∑ i, revenueCurve (ν i) (q i)
≤ alaeiRho * M`, with `alaeiRho = 1 + V(Q⁻¹(1))`, where `Q⁻¹(1) = alaeiThreshold` is the unique `p >
1` with `alaeiQ p = 1`. Only this upper bound is proved; the source's Theorem 1.1 also states that
`alaeiRho` cannot be lowered.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous
pricing, arXiv:1507.02615v1, Theorem 1.1 (p. 2, upper bound) with Lemma 3.1 (p. 6), there with the
optimal anonymous pricing revenue (2) in place of `M`. -/
theorem sum_revenueCurve_le_alaeiRho_mul (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) {M : ℝ}
    (hM : ∀ p, 0 < p → ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ M)
    {q : ι → ℝ} (hq : IsExAnteFeasible q) :
    ∑ i, revenueCurve (ν i) (q i) ≤ alaeiRho * M :=
  sum_revenueCurve_le_mul ν h0 hreg isTriangularAPBound_alaeiRho hM hq

/-- **The ex ante revenue is at most `ρ M`.** Let finitely many bidders have independent values with
probability laws `ν i` on `[0, ∞)`, each regular (`IsRegular`, raw curve concave on `(0, 1]`), and
let the real `M` bound the expected receipt `∫ anonymousReceipt p d(∏ ν)` at every price `p > 0`.
Then `exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * M`, with `alaeiRho = 1 + V(Q⁻¹(1))`,
where `Q⁻¹(1) = alaeiThreshold` is the unique `p > 1` with `alaeiQ p = 1`. Here `exAnteRevenue` is
the real supremum of `∑ i, revenueCurve (ν i) (q i)` over ex ante feasible `q` for these fixed
curves; no maximizing `q` is asserted.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous
pricing, arXiv:1507.02615v1, Theorem 1.1 (p. 2, upper bound) with Lemma 3.1 (p. 6); the source
writes the ex ante relaxation (3) and the optimal pricing revenue (2) (p. 4) as maxima, and compares
with (2) rather than with a bound `M`. -/
theorem exAnteRevenue_revenueCurve_le_alaeiRho_mul (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {M : ℝ} (hM : ∀ p, 0 < p → ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ M) :
    exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * M :=
  exAnteRevenue_le fun _ hq => sum_revenueCurve_le_alaeiRho_mul ν h0 hreg hM hq

variable [DecidableEq ι]

/-- **Mechanism revenue is at most `ρ M`, formal interim hypotheses.** Let finitely many bidders
have independent values with probability laws `ν i` on `[0, ∞)`, each regular (`IsRegular`, raw
curve concave on `(0, 1]`), and let the real `M` bound the expected receipt `∫ anonymousReceipt r
d(∏ ν)` at every price `r > 0`, with `alaeiRho = 1 + V(Q⁻¹(1))`, where `Q⁻¹(1) = alaeiThreshold` is
the unique `p > 1` with `alaeiQ p = 1`. Let a mechanism have nonnegative allocations `p t i`,
measurable in the profile `t`, with `∑ i, p t i ≤ 1` at every profile, and payments `x t i` that are
integrable under `∏ ν` as functions of the whole profile. For each bidder `i`, let `interimAlloc`
and `interimPayment` be the Bochner integrals over the other bidders' values, at each report. Assume
that they are incentive compatible at every nonnegative true type against every nonnegative report
(`IsIncentiveCompatibleOn … 0 b` for every `b`), and that the truthful interim utility at type `0`
is nonnegative. Then `∫ ∑ i, x t i d(∏ ν) ≤ alaeiRho * M`.

The source takes allocations in `[0, 1]`; nonnegativity and feasibility force `p t i ≤ 1`, which is
derived here.

The Bochner integral is `0` at a report whose slice is not integrable, and joint integrability of
the payments does not make every slice integrable. So these hypotheses are formal conditions on the
totalized interim rules; they are not derived here from Bayesian incentive compatibility stated
almost everywhere. `integral_sum_payment_le_alaeiRho_mul_law_of_slices` adds integrable report
slices, under which the interim rules are the ordinary expectations. The bound holds for each
mechanism satisfying the hypotheses; no optimal mechanism is asserted to exist. The proof goes
through the ex ante revenue (`integral_sum_payment_le_exAnteRevenue_raw`).

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous
pricing, arXiv:1507.02615v1, §2 (p. 4: the ex ante relaxation bounds the revenue of the optimal
auction) and Theorem 1.1 (p. 2, upper bound). -/
theorem integral_sum_payment_le_alaeiRho_mul_law (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, 0 ≤ p t i) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0)
    {M : ℝ} (hM : ∀ r, 0 < r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ M) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ alaeiRho * M := by
  -- Each allocation is at most the total allocation, which feasibility bounds by `1`.
  have hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1 := fun t i =>
    ⟨hp t i, (Finset.single_le_sum (fun j _ => hp t j) (Finset.mem_univ i)).trans (hfeas t)⟩
  have hbdd : BddAbove (exAnteValues fun i => revenueCurve (ν i)) := by
    refine ⟨alaeiRho * M, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact sum_revenueCurve_le_alaeiRho_mul ν h0 hreg hM hq
  exact (integral_sum_payment_le_exAnteRevenue_raw ν h0 hpm hp hfeas hx hIC hIR
    (fun i => (hreg i).concaveOn_Icc (h0 i)) hbdd).trans
    (exAnteRevenue_revenueCurve_le_alaeiRho_mul ν h0 hreg hM)

/-- **Mechanism revenue is at most `ρ M`, with integrable report slices.** Assume the hypotheses of
`integral_sum_payment_le_alaeiRho_mul_law`: independent regular laws `ν i` on `[0, ∞)`; `M` bounding
the expected receipt at every price `r > 0`; nonnegative allocations, measurable and ex post
feasible (so at most `1`); jointly integrable payments; interim incentive compatibility at every
nonnegative true type against every nonnegative report; and a nonnegative truthful interim utility
at type `0`. Assume moreover that every report slice `t ↦ x (update t i s) i` with `s ≥ 0` is
integrable (`HasIntegrableReportSlices`). Then `∫ ∑ i, x t i d(∏ ν) ≤ alaeiRho * M`, with
`alaeiRho = 1 + V(Q⁻¹(1))`, where `Q⁻¹(1) = alaeiThreshold` is the unique `p > 1` with
`alaeiQ p = 1`.

The proof does not use the slice hypothesis. Its role is interpretive: with it, `interimPayment` is
the ordinary expected payment at every nonnegative report, so the incentive and participation
hypotheses compare actual expected payments.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous
pricing, arXiv:1507.02615v1, §2 (p. 4) and Theorem 1.1 (p. 2, upper bound). -/
theorem integral_sum_payment_le_alaeiRho_mul_law_of_slices (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, 0 ≤ p t i) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hxs : MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.HasIntegrableReportSlices
      (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0)
    {M : ℝ} (hM : ∀ r, 0 < r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ M) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ alaeiRho * M :=
  integral_sum_payment_le_alaeiRho_mul_law ν h0 hreg hpm hp hfeas hx hIC hIR hM

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
