/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OptimalStopping.SnellEnvelope
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Martingale duality for optimal stopping

Let `G` be an integrable reward sequence adapted to a filtration `𝒢` on a finite measure space,
fix a horizon `N`, and let `S` be the Snell envelope of `MathlibExt.Probability.OptimalStopping.
SnellEnvelope`, so that `E[S 0]` is the value `sup_{τ ≤ N} E[G τ]` of the stopping problem. The
value has a dual description as a minimum over martingales of the expected largest reward
penalized by the martingale:

* `snellEnvelope_martingale_duality`: for every supermartingale `M`,
  `E[S 0] ≤ E[max_{t ≤ N} (G t - M t)] + E[M 0]`; for the martingale part
  `M* t = ∑_{s < t} (S (s + 1) - E[S (s + 1) | 𝒢 s])` of the envelope,
  `max_{t ≤ N} (G t - M* t) = S 0` at every point.
* `snellEnvelope_dual_of_approx`: the same construction applied to any adapted integrable
  approximation `Û` of the envelope gives a martingale `M̂` with
  `E[S 0] ≤ E[max_{t ≤ N} (G t - M̂ t)] ≤ E[S 0] + ∑_{s < N} E|Û (s + 1) - S (s + 1)|`.

So every approximation of the value gives an upper bound on the value of the stopping problem,
just as every stopping rule gives a lower bound, with an excess at most the total expected
approximation error.

## Implementation notes

The largest of finitely many values is written `(Finset.range (N + 1)).sup'`. The pathwise
identity holds at every point because the martingale part uses the same version of the
conditional expectation as the definition of the envelope: `S t - M* t` decreases by
`S t - E[S (t + 1) | 𝒢 t] ≥ 0` at each step and stays equal to `S 0` up to the first time the
envelope meets the reward, where `G = S`. The first item applies bounded optional stopping
(`Submartingale.expected_stoppedValue_mono`) at that time.

## References

* M. B. Haugh and L. Kogan, *Pricing American options: a duality approach*, Operations Research
  52(2), 258–270, 2004.
* L. C. G. Rogers, *Monte Carlo valuation of American options*, Mathematical Finance 12(3),
  271–286, 2002.
* M. H. A. Davis and I. Karatzas, *A deterministic approach to optimal stopping*, in
  *Probability, Statistics and Optimisation: A Tribute to Peter Whittle* (F. P. Kelly, editor),
  455–466, Wiley, 1994.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {G : ℕ → Ω → ℝ} {N : ℕ}

-- The largest of finitely many integrable functions is integrable.
private theorem integrable_finset_sup' {s : Finset ℕ} (hs : s.Nonempty) {f : ℕ → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun ω => s.sup' hs fun i => f i ω) μ := by
  have e : (fun ω => s.sup' hs fun i => f i ω) = s.sup' hs f :=
    funext fun ω => (Finset.sup'_apply hs f ω).symm
  rw [e]
  exact Finset.sup'_induction hs f (p := fun g => Integrable g μ)
    (fun _ ha _ hb => ha.sup hb) fun i _ => hf i

-- The sum of the innovations `U (s + 1) - E[U (s + 1) | 𝒢 s]` of an adapted integrable sequence
-- is a martingale.
private theorem martingale_sum_innovations [IsFiniteMeasure μ] {U : ℕ → Ω → ℝ}
    (hU : StronglyAdapted 𝒢 U) (hUint : ∀ k, Integrable (U k) μ) :
    Martingale (fun t => ∑ s ∈ Finset.range t, (U (s + 1) - μ[U (s + 1) | 𝒢 s])) 𝒢 μ := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun t => ?_) (fun t => ?_) fun i => ?_
  · refine Finset.stronglyMeasurable_sum _ fun s hs => ?_
    have hst : s + 1 ≤ t := Finset.mem_range.1 hs
    exact ((hU (s + 1)).mono (𝒢.mono hst)).sub
      (stronglyMeasurable_condExp.mono (𝒢.mono (by omega)))
  · exact integrable_finsetSum' _ fun s _ => (hUint (s + 1)).sub integrable_condExp
  · have e : ∑ s ∈ Finset.range (i + 1), (U (s + 1) - μ[U (s + 1) | 𝒢 s]) -
        ∑ s ∈ Finset.range i, (U (s + 1) - μ[U (s + 1) | 𝒢 s]) =
          U (i + 1) - μ[U (i + 1) | 𝒢 i] := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [e]
    filter_upwards [condExp_sub (hUint (i + 1)) (integrable_condExp (f := U (i + 1)) (m := 𝒢 i))
      (𝒢 i)] with ω hω
    rw [hω, condExp_of_stronglyMeasurable (𝒢.le i) stronglyMeasurable_condExp integrable_condExp]
    simp

-- Along every path, `S t - M* t ≤ S 0` up to the horizon, with equality up to the first time
-- the envelope meets the reward.
private theorem snellEnvelope_sub_sum_le (ω : Ω) :
    ∀ t ≤ N, snellEnvelope 𝒢 μ G N t ω - ∑ s ∈ Finset.range t,
        (snellEnvelope 𝒢 μ G N (s + 1) ω - μ[snellEnvelope 𝒢 μ G N (s + 1) | 𝒢 s] ω) ≤
          snellEnvelope 𝒢 μ G N 0 ω ∧
      (t ≤ snellStoppingTime 𝒢 μ G N ω → snellEnvelope 𝒢 μ G N t ω - ∑ s ∈ Finset.range t,
        (snellEnvelope 𝒢 μ G N (s + 1) ω - μ[snellEnvelope 𝒢 μ G N (s + 1) | 𝒢 s] ω) =
          snellEnvelope 𝒢 μ G N 0 ω) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hc : μ[snellEnvelope 𝒢 μ G N (t + 1) | 𝒢 t] ω ≤ snellEnvelope 𝒢 μ G N t ω := by
      rw [snellEnvelope_of_lt (show t < N by omega)]
      exact le_max_right _ _
    rw [Finset.sum_range_succ]
    refine ⟨by linarith, fun hτ => ?_⟩
    have heq := snellEnvelope_eq_condExp_of_lt_snellStoppingTime (𝒢 := 𝒢) (μ := μ) (G := G)
      (N := N) (k := t) (ω := ω) (by omega)
    linarith [h2 (by omega)]

/-- **Martingale duality for optimal stopping.** Let $\mu$ be a finite measure on $\Omega$,
$(\mathcal G_t)_{t \ge 0}$ a filtration and $(G_t)_{t \ge 0}$ an adapted sequence of integrable
real rewards, fix a horizon $N$, and write $\mathbb E$ for integration against $\mu$. Let $S$ be
the Snell envelope, defined by $S_N = G_N$ and $S_t = \max(G_t, \mathbb E[S_{t+1} \mid
\mathcal G_t])$ for $t < N$, so that $\mathbb E[S_0]$ is the largest expected reward
$\mathbb E[G_\tau]$ over the stopping times $\tau \le N$. Then:

1. for every supermartingale $M$,
   $\mathbb E[S_0] \le \mathbb E\big[\max_{0 \le t \le N} (G_t - M_t)\big] + \mathbb E[M_0]$;
2. the process $M^*_t = \sum_{s=1}^{t} \big(S_s - \mathbb E[S_s \mid \mathcal G_{s-1}]\big)$,
   with $M^*_0 = 0$ and the same version of the conditional expectations as in the definition of
   $S$, is a martingale, and $\max_{0 \le t \le N} (G_t - M^*_t) = S_0$ at every point of
   $\Omega$.

Source: item 1 is inequality (4) in the proof of Theorem 1 of M. B. Haugh and L. Kogan,
*Pricing American options: a duality approach*, Operations Research 52(2), 258–270, 2004, where
the rewards are the discounted payoffs of an option with finitely many exercise dates on a
Brownian filtration. Their Theorems 1 and 2 (pp. 260–261), with the approximation equal to the
value process, give $\mathbb E[\max_{0 \le t \le N} (G_t - M^*_t)] = \mathbb E[S_0]$ in that
setting; the identity of item 2 at every point, for a general filtration on a finite measure
space, is derived here. Background: L. C. G. Rogers, *Monte Carlo valuation of
American options*, Mathematical Finance 12(3), 271–286, 2002 (not read; unverified);
M. H. A. Davis and I. Karatzas, *A deterministic approach to optimal stopping*, in *Probability,
Statistics and Optimisation: A Tribute to Peter Whittle* (F. P. Kelly, editor), 455–466, Wiley,
1994 (not read; unverified). -/
theorem snellEnvelope_martingale_duality [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) :
    (∀ M : ℕ → Ω → ℝ, Supermartingale M 𝒢 μ →
      ∫ ω, snellEnvelope 𝒢 μ G N 0 ω ∂μ ≤
        ∫ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun t => G t ω - M t ω) ∂μ + ∫ ω, M 0 ω ∂μ) ∧
    let S := snellEnvelope 𝒢 μ G N
    let Mstar : ℕ → Ω → ℝ := fun t => ∑ s ∈ Finset.range t, (S (s + 1) - μ[S (s + 1) | 𝒢 s])
    Martingale Mstar 𝒢 μ ∧ ∀ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun t => G t ω - Mstar t ω) = S 0 ω := by
  refine ⟨fun M hM => ?_, ?_⟩
  · set τ : Ω → WithTop ℕ := fun ω => (snellStoppingTime 𝒢 μ G N ω : WithTop ℕ)
    have hτ : IsStoppingTime 𝒢 τ := isStoppingTime_snellStoppingTime hG
    have hbdd : ∀ ω, τ ω ≤ N := fun ω =>
      WithTop.coe_le_coe.2 (show snellStoppingTime 𝒢 μ G N ω ≤ N from hittingBtwn_le ω)
    have hMint := hM.integrable
    -- Bounded optional stopping for the supermartingale `M` at `τ`.
    have hopt : ∫ ω, stoppedValue M τ ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
      have h := hM.neg.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hτ
        (fun ω => by simp) hbdd
      simp only [stoppedValue_const] at h
      have e : stoppedValue (-M) τ = fun ω => -stoppedValue M τ ω := rfl
      rw [e, integral_neg, Pi.neg_apply] at h
      simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using h
    have hGM : ∀ ω, stoppedValue G τ ω - stoppedValue M τ ω ≤
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t => G t ω - M t ω) :=
      fun ω => by
        have hk : snellStoppingTime 𝒢 μ G N ω ∈ Finset.range (N + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_le (hittingBtwn_le ω))
        have h := Finset.le_sup' (fun t => G t ω - M t ω) hk
        have hk' : (τ ω).untopA = snellStoppingTime 𝒢 μ G N ω := by
          simp only [τ, WithTop.untopA, Nat.cast_withTop, WithTop.untopD_coe]
        change G (τ ω).untopA ω - M (τ ω).untopA ω ≤ _
        rw [hk']
        exact h
    have hGint := integrable_stoppedValue ℕ hτ hint hbdd
    have hMτint := integrable_stoppedValue ℕ hτ hMint hbdd
    have hmax := integrable_finset_sup' (μ := μ) (s := Finset.range (N + 1))
      Finset.nonempty_range_add_one
      (fun t => (hint t).sub (hMint t))
    rw [← integral_stoppedValue_snellStoppingTime hG hint]
    calc ∫ ω, stoppedValue G τ ω ∂μ
        = ∫ ω, (stoppedValue G τ ω - stoppedValue M τ ω) ∂μ + ∫ ω, stoppedValue M τ ω ∂μ := by
          rw [← integral_add (f := fun ω => stoppedValue G τ ω - stoppedValue M τ ω)
            (hGint.sub hMτint) hMτint]
          simp
      _ ≤ _ := add_le_add (integral_mono (hGint.sub hMτint) hmax hGM) hopt
  · intro S Mstar
    refine ⟨martingale_sum_innovations (fun k => stronglyMeasurable_snellEnvelope hG k)
      (integrable_snellEnvelope hint), fun ω => le_antisymm ?_ ?_⟩
    · refine Finset.sup'_le _ _ fun t ht => ?_
      have htN : t ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      have h := (snellEnvelope_sub_sum_le (𝒢 := 𝒢) (μ := μ) (G := G) ω t htN).1
      have hGS := le_snellEnvelope (𝒢 := 𝒢) (μ := μ) (G := G) htN ω
      simp only [Mstar, S, Finset.sum_apply, Pi.sub_apply]
      linarith
    · set k := snellStoppingTime 𝒢 μ G N ω
      have hk : k ∈ Finset.range (N + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (hittingBtwn_le ω))
      have h := (snellEnvelope_sub_sum_le (𝒢 := 𝒢) (μ := μ) (G := G) ω k
        (hittingBtwn_le ω)).2 le_rfl
      have hGS := snellEnvelope_snellStoppingTime (𝒢 := 𝒢) (μ := μ) (G := G) (N := N) ω
      refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun t => G t ω - Mstar t ω) hk)
      simp only [Mstar, S, Finset.sum_apply, Pi.sub_apply]
      rw [← hGS]
      linarith

/-- **Approximate values give upper bounds with a controlled gap.** Let $\mu$ be a finite measure
on $\Omega$, $(\mathcal G_t)_{t \ge 0}$ a filtration and $(G_t)_{t \ge 0}$ an adapted sequence of
integrable real rewards, fix a horizon $N$, and write $\mathbb E$ for integration against $\mu$.
Let $S$ be the Snell envelope, defined by $S_N = G_N$ and $S_t = \max(G_t, \mathbb E[S_{t+1}
\mid \mathcal G_t])$ for $t < N$, so that $\mathbb E[S_0]$ is the largest expected reward
$\mathbb E[G_\tau]$ over the stopping times $\tau \le N$. Let $(\widehat U_t)_{t \ge 0}$ be any
adapted sequence of integrable real functions, an approximation of $S$ ($\widehat U_0$ is not
used), and let $\widehat M_0 = 0$ and
$\widehat M_t = \sum_{s=1}^{t} \big(\widehat U_s - \mathbb E[\widehat U_s \mid
\mathcal G_{s-1}]\big)$. Then $\widehat M$ is a martingale, and
$$\mathbb E[S_0] \le \mathbb E\Big[\max_{0 \le t \le N} (G_t - \widehat M_t)\Big] \le
  \mathbb E[S_0] + \sum_{s=1}^{N} \mathbb E\big|\widehat U_s - S_s\big|.$$

Source: derived here. Background: M. B. Haugh and L. Kogan, *Pricing American options: a
duality approach*, Operations Research 52(2), 258–270, 2004, whose Theorem 2 proves this bound
with the factor $2$ in front of the sum, the sum running from time $0$, and an approximation that
dominates the rewards (for discounted payoffs of an option with finitely many exercise
dates). -/
theorem snellEnvelope_dual_of_approx [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) {U : ℕ → Ω → ℝ} (hU : StronglyAdapted 𝒢 U)
    (hUint : ∀ k, Integrable (U k) μ) :
    let S := snellEnvelope 𝒢 μ G N
    let M : ℕ → Ω → ℝ := fun t => ∑ s ∈ Finset.range t, (U (s + 1) - μ[U (s + 1) | 𝒢 s])
    Martingale M 𝒢 μ ∧
    ∫ ω, S 0 ω ∂μ ≤ ∫ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun t => G t ω - M t ω) ∂μ ∧
    ∫ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun t => G t ω - M t ω) ∂μ ≤
      ∫ ω, S 0 ω ∂μ + ∑ s ∈ Finset.range N, ∫ ω, |U (s + 1) ω - S (s + 1) ω| ∂μ := by
  intro S M
  have hM : Martingale M 𝒢 μ := martingale_sum_innovations hU hUint
  obtain ⟨hdual, -, hpath⟩ := snellEnvelope_martingale_duality (N := N) hG hint
  have hSint := integrable_snellEnvelope (𝒢 := 𝒢) (μ := μ) (N := N) hint
  have hM0 : ∫ ω, M 0 ω ∂μ = 0 := by simp [M]
  refine ⟨hM, by simpa [hM0] using hdual M hM.supermartingale, ?_⟩
  -- The pathwise comparison with the martingale part of the envelope: the difference of the two
  -- martingales is a sum of increments `ξ s`, bounded by the sum of their positive parts.
  set ξ : ℕ → Ω → ℝ := fun s ω => (S (s + 1) ω - μ[S (s + 1) | 𝒢 s] ω) -
    (U (s + 1) ω - μ[U (s + 1) | 𝒢 s] ω)
  have hpt : ∀ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun t => G t ω - M t ω) ≤ S 0 ω + ∑ s ∈ Finset.range N, max (ξ s ω) 0 := by
    intro ω
    refine Finset.sup'_le _ _ fun t ht => ?_
    have htN : t ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    have h1 : G t ω - (∑ s ∈ Finset.range t, (S (s + 1) - μ[S (s + 1) | 𝒢 s])) ω ≤ S 0 ω :=
      (Finset.le_sup' (fun t => G t ω - (∑ s ∈ Finset.range t,
        (S (s + 1) - μ[S (s + 1) | 𝒢 s])) ω) ht).trans (le_of_eq (hpath ω))
    have h2 : ∑ s ∈ Finset.range t, ξ s ω ≤ ∑ s ∈ Finset.range N, max (ξ s ω) 0 :=
      (Finset.sum_le_sum fun s _ => le_max_left _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 htN)
          fun s _ _ => le_max_right _ _)
    have e : G t ω - M t ω = (G t ω - (∑ s ∈ Finset.range t, (S (s + 1) - μ[S (s + 1) | 𝒢 s])) ω)
        + ∑ s ∈ Finset.range t, ξ s ω := by
      simp only [M, ξ, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
      ring
    linarith
  -- Integrate: `∫ ξ s = 0`, so `∫ max (ξ s) 0 = ∫ |ξ s| / 2`, and `∫ |ξ s| ≤ 2 ∫ |Û - S|` since
  -- `E |E[f | 𝒢 s]| ≤ E |f|`.
  have hξint : ∀ s, Integrable (ξ s) μ := fun s =>
    ((hSint (s + 1)).sub integrable_condExp).sub ((hUint (s + 1)).sub integrable_condExp)
  have hpos : ∀ s, ∫ ω, max (ξ s ω) 0 ∂μ ≤ ∫ ω, |U (s + 1) ω - S (s + 1) ω| ∂μ := fun s => by
    have hξ0 : ∫ ω, ξ s ω ∂μ = 0 := by
      have h1 := integral_sub (f := fun ω => S (s + 1) ω - μ[S (s + 1) | 𝒢 s] ω)
        (g := fun ω => U (s + 1) ω - μ[U (s + 1) | 𝒢 s] ω)
        ((hSint (s + 1)).sub integrable_condExp) ((hUint (s + 1)).sub integrable_condExp)
      have h2 := integral_sub (f := S (s + 1)) (g := μ[S (s + 1) | 𝒢 s]) (hSint (s + 1))
        integrable_condExp
      have h3 := integral_sub (f := U (s + 1)) (g := μ[U (s + 1) | 𝒢 s]) (hUint (s + 1))
        integrable_condExp
      have h4 := integral_condExp (μ := μ) (f := S (s + 1)) (𝒢.le s)
      have h5 := integral_condExp (μ := μ) (f := U (s + 1)) (𝒢.le s)
      simp only [ξ]
      linarith
    have hmax : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := fun x => by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have e1 : ∫ ω, max (ξ s ω) 0 ∂μ = (∫ ω, |ξ s ω| ∂μ + ∫ ω, ξ s ω ∂μ) / 2 := by
      simp_rw [hmax]
      rw [integral_div, integral_add (hξint s).abs (hξint s)]
    have hc : ∫ ω, |μ[U (s + 1) | 𝒢 s] ω - μ[S (s + 1) | 𝒢 s] ω| ∂μ =
        ∫ ω, |μ[U (s + 1) - S (s + 1) | 𝒢 s] ω| ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [condExp_sub (hUint (s + 1)) (hSint (s + 1)) (𝒢 s)] with ω hω
      rw [hω, Pi.sub_apply]
    have h := integral_abs_condExp_le (μ := μ) (m := 𝒢 s) (U (s + 1) - S (s + 1))
    simp only [Pi.sub_apply] at h
    have hle : ∫ ω, |ξ s ω| ∂μ ≤ ∫ ω, |U (s + 1) ω - S (s + 1) ω| ∂μ +
        ∫ ω, |μ[U (s + 1) | 𝒢 s] ω - μ[S (s + 1) | 𝒢 s] ω| ∂μ := by
      have e2 : ∫ ω, (|U (s + 1) ω - S (s + 1) ω| +
          |μ[U (s + 1) | 𝒢 s] ω - μ[S (s + 1) | 𝒢 s] ω|) ∂μ =
          ∫ ω, |U (s + 1) ω - S (s + 1) ω| ∂μ +
            ∫ ω, |μ[U (s + 1) | 𝒢 s] ω - μ[S (s + 1) | 𝒢 s] ω| ∂μ :=
        integral_add (f := fun ω => |U (s + 1) ω - S (s + 1) ω|)
          (g := fun ω => |μ[U (s + 1) | 𝒢 s] ω - μ[S (s + 1) | 𝒢 s] ω|)
          ((hUint (s + 1)).sub (hSint (s + 1))).abs (integrable_condExp.sub integrable_condExp).abs
      rw [← e2]
      refine integral_mono (hξint s).abs
        (((hUint (s + 1)).sub (hSint (s + 1))).abs.add
          (integrable_condExp.sub integrable_condExp).abs) fun ω => ?_
      have e : ξ s ω = (S (s + 1) ω - U (s + 1) ω) -
          (μ[S (s + 1) | 𝒢 s] ω - μ[U (s + 1) | 𝒢 s] ω) := by
        simp only [ξ]
        ring
      rw [e]
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_sub_comm (S (s + 1) ω), abs_sub_comm (μ[S (s + 1) | 𝒢 s] ω)]
    rw [e1, hξ0, hc] at *
    linarith
  have hmax := integrable_finset_sup' (μ := μ) (s := Finset.range (N + 1))
    Finset.nonempty_range_add_one
    (fun t => (hint t).sub (hM.integrable t))
  have hposint : ∀ s, Integrable (fun ω => max (ξ s ω) 0) μ := fun s => (hξint s).pos_part
  calc ∫ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun t => G t ω - M t ω) ∂μ
      ≤ ∫ ω, (S 0 ω + ∑ s ∈ Finset.range N, max (ξ s ω) 0) ∂μ :=
        integral_mono hmax ((hSint 0).add (integrable_finsetSum _ fun s _ => hposint s)) hpt
    _ = ∫ ω, S 0 ω ∂μ + ∑ s ∈ Finset.range N, ∫ ω, max (ξ s ω) 0 ∂μ := by
        rw [integral_add (hSint 0) (integrable_finsetSum _ fun s _ => hposint s),
          integral_finsetSum _ fun s _ => hposint s]
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun s _ => hpos s)

end MeasureTheory
