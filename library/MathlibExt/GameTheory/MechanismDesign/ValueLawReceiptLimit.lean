/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform
import MathlibExt.GameTheory.MechanismDesign.SellQuantileLimit
import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-! # Expected receipt of a common posted price under limits of revenue curves

Independent buyers `i` have the value laws `valueLaw rᵢ` of revenue curves `rᵢ`, continuous and
concave on `[0, 1]` with `rᵢ(0) ≥ 0`. The expected receipt of a common posted price `p`, with ties
accepting, is `∫ anonymousReceipt p ∂(Measure.pi (fun i => valueLaw rᵢ))`.

* `eventually_integral_anonymousReceipt_lt_add` (upper semicontinuity): if the curves `Rₙᵢ → rᵢ`
  uniformly on `[0, 1]` and prices `Pₙ → p > 0`, then for every `ε > 0` the receipt of `Pₙ` under
  the laws of `Rₙ` is eventually below the receipt of `p` under the laws of `r` plus `ε`: the limit
  superior along the sequence is at most the value at the limit, which may be strictly larger.
* `exists_eventually_integral_anonymousReceipt_lt_one` (tail): if `∑ᵢ rᵢ(0) < 1` and `R_Δ → r`
  uniformly along a filter, there is `M > 0` such that eventually every price `p ≥ M` has receipt
  below `1`.
* `eventually_integral_anonymousReceipt_le_one` (small raises stay feasible): if, in addition, the
  receipt under `r` is below `1` at every price `≥ v₀` and the receipts under `R_Δ` are at most `1`
  on `(1, v₀]` for small `Δ > 0`, then for small `Δ > 0` every finite price `p > 1` has receipt at
  most `1`. Nothing is stated about prices at infinity or about limits of receipts.
* `integral_anonymousReceipt_mono`: for a price `p ≥ 0` (negative prices are not covered), the
  receipt is monotone under pointwise domination of the curves.

The values `rᵢ(0)` are endpoint revenues, `rᵢ(0) = lim_{p → ∞} p Pr[vᵢ ≥ p]`, not probability
masses; they enter only through `∑ᵢ rᵢ(0) < 1`. Nothing is assumed or claimed about attainment of a
supremum.

The proofs rewrite each receipt as `p (1 - ∏ᵢ (1 - sellQuantile rᵢ p))`
(`expectedAnonymousRevenue_eq` and `valueLaw_real_Iio`) and argue on that scalar form, which is
kept as a private intermediate: the uniform bounds on the selling quantiles and the union bound
that carry the limits are statements about it, so the rewriting identifies the receipt with it but
does not remove that work.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3 (Case I.1, the one-step argument).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private theorem prod_sub_prod_le_sum : ∀ {n : ℕ} (x y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
    (∀ i, y i ≤ x i) → (∀ i, x i ≤ 1) → ∏ i, x i - ∏ i, y i ≤ ∑ i, (x i - y i)
  | 0, _, _, _, _, _ => by simp
  | n + 1, x, y, hy, hyx, hx1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := prod_sub_prod_le_sum (fun i => x i.succ) (fun i => y i.succ) (fun i => hy _)
      (fun i => hyx _) (fun i => hx1 _)
    have hX : ∏ i : Fin n, x i.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hy _).trans (hyx _)) (fun i _ => hx1 _)
    have hY : 0 ≤ ∏ i : Fin n, y i.succ := Finset.prod_nonneg fun i _ => hy _
    have h0 := hy 0
    have h01 := hyx 0
    have hx0 := hx1 0
    have hS : 0 ≤ ∑ i : Fin n, (x i.succ - y i.succ) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hyx _)
    have e : x 0 * ∏ i : Fin n, x i.succ - y 0 * ∏ i : Fin n, y i.succ =
        (x 0 - y 0) * ∏ i : Fin n, x i.succ +
          y 0 * (∏ i : Fin n, x i.succ - ∏ i : Fin n, y i.succ) := by
      ring
    have h1 := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h01)
    have h2 := mul_le_mul_of_nonneg_left ih h0
    have h3 : y 0 * ∑ i : Fin n, (x i.succ - y i.succ) ≤ ∑ i : Fin n, (x i.succ - y i.succ) := by
      nlinarith
    linarith

/-- Anonymous revenue at price `p` of independent buyers with curves `rr i`. -/
private noncomputable def apCurve {N : ℕ} (rr : Fin N → ℝ → ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ i, (1 - sellQuantile (rr i) p))

/-- `1 - ∏ (1 - xᵢ) ≤ 1 - ∏ (1 - yᵢ) + Σ (xᵢ - yᵢ)₊` for `xᵢ, yᵢ ∈ [0, 1]`. -/
private lemma one_sub_prod_le {N : ℕ} (x y : Fin N → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i, (1 - x i) ≤ 1 - ∏ i, (1 - y i) + ∑ i, (max (x i) (y i) - y i) := by
  have h1 := prod_sub_prod_le_sum (fun i => 1 - y i) (fun i => 1 - max (x i) (y i))
    (fun i => by linarith [max_le (hx i).2 (hy i).2])
    (fun i => by linarith [le_max_right (x i) (y i)])
    (fun i => by linarith [(hy i).1])
  have h2 : ∏ i, (1 - max (x i) (y i)) ≤ ∏ i, (1 - x i) :=
    Finset.prod_le_prod₀ (fun i _ => by linarith [max_le (hx i).2 (hy i).2])
      (fun i _ => by linarith [le_max_left (x i) (y i)])
  simp only [sub_sub_sub_cancel_left] at h1
  linarith

/-- Union bound: `1 - ∏ (1 - xᵢ) ≤ Σ xᵢ` for `xᵢ ∈ [0, 1]`. -/
private lemma one_sub_prod_le_sum {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i, (1 - x i) ≤ ∑ i, x i := by
  have := prod_sub_prod_le_sum (fun _ => (1 : ℝ)) (fun i => 1 - x i)
    (fun i => by linarith [(hx i).2]) (fun i => by linarith [(hx i).1]) (fun _ => le_rfl)
  simpa using this

/-- **Joint upper semicontinuity of anonymous revenue** under uniform convergence of curves. -/
private theorem eventually_apCurve_lt {N : ℕ} {ι : Type*} {l : Filter ι} {R : ι → Fin N → ℝ → ℝ}
    {P : ι → ℝ} {rr : Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ Icc (0 : ℝ) 1, |R n i q - rr i q| < ε)
    (hR0 : ∀ n i, 0 ≤ R n i 0) (hRc : ∀ n i, ContinuousOn (R n i) (Icc 0 1)) {p : ℝ}
    (hp : 0 < p) (hP : Tendsto P l (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, apCurve (R n) (P n) < apCurve rr p + ε := by
  set δ := ε / (4 * (p + ε) * (N + 1))
  have hδ : 0 < δ := by positivity
  have hs : ∀ i, ∀ᶠ n in l, sellQuantile (R n i) (P n) < sellQuantile (rr i) p + δ :=
    fun i => eventually_sellQuantile_lt_add (hc i) (h0 i) (hR i) hP (fun n => hR0 n i)
      (fun n => hRc n i) hδ
  have hall : ∀ᶠ n in l, ∀ i, sellQuantile (R n i) (P n) < sellQuantile (rr i) p + δ :=
    eventually_all.mpr hs
  have hPn : ∀ᶠ n in l, P n < p + ε / 2 ∧ 0 < P n := by
    have h1 := hP.eventually (gt_mem_nhds (show p < p + ε / 2 by linarith))
    have h2 := hP.eventually (lt_mem_nhds hp)
    exact h1.and h2
  filter_upwards [hall, hPn] with n hn hpn
  set x : Fin N → ℝ := fun i => sellQuantile (R n i) (P n)
  set y : Fin N → ℝ := fun i => sellQuantile (rr i) p
  have hx : ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun i => (sellQuantile_mem (hRc n i) (hR0 n i) _).1
  have hy : ∀ i, y i ∈ Icc (0 : ℝ) 1 := fun i => (sellQuantile_mem (hc i) (h0 i) _).1
  have hb := one_sub_prod_le x y hx hy
  have hsum : ∑ i, (max (x i) (y i) - y i) ≤ N * δ := by
    have : ∀ i, max (x i) (y i) - y i ≤ δ := fun i => by
      rcases le_total (x i) (y i) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith [hn i]
    calc ∑ i, (max (x i) (y i) - y i) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
      _ = N * δ := by simp
  have hf0 : 0 ≤ 1 - ∏ i, (1 - y i) := by
    have : ∏ i, (1 - y i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [(hy i).2])
      (fun i _ => by linarith [(hy i).1])
    linarith
  have hf1 : 1 - ∏ i, (1 - y i) ≤ 1 := by
    have : 0 ≤ ∏ i, (1 - y i) := Finset.prod_nonneg fun i _ => by linarith [(hy i).2]
    linarith
  have hfx0 : 0 ≤ 1 - ∏ i, (1 - x i) := by
    have : ∏ i, (1 - x i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [(hx i).2])
      (fun i _ => by linarith [(hx i).1])
    linarith
  unfold apCurve
  change P n * (1 - ∏ i, (1 - x i)) < p * (1 - ∏ i, (1 - y i)) + ε
  have hNδ : (p + ε / 2) * (N * δ) ≤ ε / 4 := by
    have hN : (N : ℝ) ≤ N + 1 := by linarith
    have hpe : p + ε / 2 ≤ p + ε := by linarith
    have hNn : (0 : ℝ) ≤ N := N.cast_nonneg
    calc (p + ε / 2) * (N * δ) ≤ (p + ε) * ((N + 1) * δ) := by
          apply mul_le_mul hpe (mul_le_mul_of_nonneg_right hN hδ.le) (by positivity) (by positivity)
      _ = ε / 4 := by simp only [δ]; field_simp
  have hPf : P n * (1 - ∏ i, (1 - x i)) ≤ P n * (1 - ∏ i, (1 - y i)) + P n * (N * δ) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hb.trans (by linarith)) hpn.2.le
  have h2 : P n * (1 - ∏ i, (1 - y i)) ≤ (p + ε / 2) * (1 - ∏ i, (1 - y i)) :=
    mul_le_mul_of_nonneg_right hpn.1.le hf0
  have h3 : P n * (N * δ) ≤ (p + ε / 2) * (N * δ) :=
    mul_le_mul_of_nonneg_right hpn.1.le (by positivity)
  have h4 : (p + ε / 2) * (1 - ∏ i, (1 - y i)) ≤ p * (1 - ∏ i, (1 - y i)) + ε / 2 := by
    nlinarith
  linarith

/-! ## Small raises stay feasible away from `β` -/

section Raise

variable {N : ℕ} {rr : Fin N → ℝ → ℝ} {R : ℝ → Fin N → ℝ → ℝ}

private lemma apCurve_le_sum (rr' : Fin N → ℝ → ℝ) (hc : ∀ i, ContinuousOn (rr' i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr' i 0) {p : ℝ} (hp : 0 ≤ p) :
    apCurve rr' p ≤ ∑ i, p * sellQuantile (rr' i) p := by
  unfold apCurve
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (one_sub_prod_le_sum _
    fun i => (sellQuantile_mem (hc i) (h0 i) p).1) hp

/-- Tail control: for small raises, every high enough price earns less than `1`. -/
private theorem eventually_tail (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (htail : ∑ i, rr i 0 < 1) {l : Filter ℝ}
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in l, ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hR0 : ∀ Δ i, 0 ≤ R Δ i 0) (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1)) :
    ∃ M > 0, ∀ᶠ Δ in l, ∀ p ≥ M, apCurve (R Δ) p < 1 := by
  set gap := 1 - ∑ i, rr i 0
  have hgap : 0 < gap := by simp only [gap]; linarith
  set η := gap / (3 * (N + 1))
  have hη : 0 < η := by positivity
  -- continuity at `0`, uniformly over the finitely many buyers
  have hev : ∀ᶠ q in 𝓝[Icc 0 1] (0 : ℝ), ∀ i, rr i q < rr i 0 + η :=
    eventually_all.mpr fun i => ((hc i) 0 ⟨le_rfl, zero_le_one⟩).eventually
      (gt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδq⟩ := hev
  -- a bound for the curves
  have hB : ∀ i, ∃ B, ∀ q ∈ Icc (0 : ℝ) 1, rr i q ≤ B := fun i => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc i)
    exact ⟨C, fun q hq => (le_abs_self _).trans (hC q hq)⟩
  choose B hBq using hB
  set Bm := ∑ i, |B i| + 1
  have hBm : ∀ i, B i + η ≤ Bm + η := fun i => by
    have : |B i| ≤ ∑ j, |B j| := Finset.single_le_sum (f := fun j => |B j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    simp only [Bm]; linarith [le_abs_self (B i)]
  have hBm0 : 0 < Bm + η := by
    have : 0 ≤ ∑ j, |B j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    simp only [Bm]; linarith
  refine ⟨2 * (Bm + η) / δ, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr fun i => hR i η hη] with Δ hΔ p hp
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hsell : ∀ i, p * sellQuantile (R Δ i) p ≤ rr i 0 + 2 * η := by
    intro i
    set q := sellQuantile (R Δ i) p
    have hq : q ∈ sellSet (R Δ i) p := sellQuantile_mem (hRc Δ i) (hR0 Δ i) p
    have hRq : R Δ i q < rr i q + η := by
      have := hΔ i q hq.1; rw [abs_lt] at this; linarith
    have hqB : p * q ≤ Bm + η := by linarith [hq.2, hBq i q hq.1, hBm i]
    have hqδ : q < δ := by
      rw [ge_iff_le, div_le_iff₀ hδ] at hp
      by_contra hge
      push Not at hge
      have : p * δ ≤ p * q := mul_le_mul_of_nonneg_left hge hp0.le
      nlinarith
    have hr0 : rr i q < rr i 0 + η := hδq (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1.1]; exact hqδ) hq.1 i
    linarith [hq.2]
  calc apCurve (R Δ) p ≤ ∑ i, p * sellQuantile (R Δ i) p :=
        apCurve_le_sum _ (hRc Δ) (hR0 Δ) hp0.le
    _ ≤ ∑ i, (rr i 0 + 2 * η) := Finset.sum_le_sum fun i _ => hsell i
    _ = ∑ i, rr i 0 + N * (2 * η) := by rw [Finset.sum_add_distrib]; simp
    _ < 1 := by
        have hN : (N : ℝ) * (2 * η) ≤ 2 * gap / 3 := by
          simp only [η]
          rw [show (N : ℝ) * (2 * (gap / (3 * (N + 1)))) = 2 * gap / 3 * (N / (N + 1)) by
            field_simp]
          have : (N : ℝ) / (N + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
        simp only [gap] at hN ⊢
        linarith

/-- **Small raises stay feasible.** If the instance earns at most `1` above price `1`, strictly
less than `1` at every price `≥ v₀`, and its endpoint revenues sum to less than `1`, then every
family of curves converging uniformly to it whose receipts stay at most `1` on `(1, v₀]` is
feasible for all small parameters. -/
private theorem eventually_raise_feasible (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0)
    (htail : ∑ i, rr i 0 < 1) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hstrict : ∀ p ≥ v₀, apCurve rr p < 1)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hR0 : ∀ Δ i, 0 ≤ R Δ i 0) (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1))
    (hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₀ → apCurve (R Δ) p ≤ 1) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → apCurve (R Δ) p ≤ 1 := by
  obtain ⟨M, hM0, hM⟩ := eventually_tail hc htail hR hR0 hRc
  -- the middle range `[v₀, M]`
  have hmid : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc v₀ M, apCurve (R Δ) p ≤ 1 := by
    by_contra hne
    rw [not_eventually] at hne
    obtain ⟨Δs, hΔs, hbad⟩ := exists_seq_forall_of_frequently hne
    have hbad' : ∀ n, ∃ p ∈ Icc v₀ M, 1 < apCurve (R (Δs n)) p := fun n => by
      have := hbad n
      push Not at this
      obtain ⟨p, hp, h⟩ := this
      exact ⟨p, hp, h⟩
    choose ps hps hps1 using hbad'
    obtain ⟨pstar, hpstar, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc v₀ M) hps
    rw [closure_Icc] at hpstar
    have hv : 0 < pstar := lt_of_lt_of_le hv₀ hpstar.1
    have hgap : 0 < 1 - apCurve rr pstar := by linarith [hstrict pstar hpstar.1]
    have hΔφ : Tendsto (Δs ∘ φ) atTop (𝓝[>] (0 : ℝ)) := hΔs.comp hφ.tendsto_atTop
    have hev := eventually_apCurve_lt (l := atTop) (R := fun n => R ((Δs ∘ φ) n))
      (P := ps ∘ φ) hc h0 (fun i ε hε => hΔφ.eventually (hR i ε hε)) (fun n i => hR0 _ i)
      (fun n i => hRc _ i) hv hlim hgap
    obtain ⟨n, hn⟩ := hev.exists
    have := hps1 (φ n)
    simp only [Function.comp] at hn
    linarith
  filter_upwards [hM, hmid, hloc] with Δ h1 h2 h3 p hp
  rcases le_or_gt p v₀ with hpv | hpv
  · exact h3 p hp hpv
  · rcases le_or_gt p M with hpM | hpM
    · exact h2 p ⟨hpv.le, hpM⟩
    · exact (h1 p hpM.le).le

end Raise

private lemma integral_eq_apCurve {N : ℕ} (rr : Fin N → ℝ → ℝ)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) = apCurve rr p := by
  rw [expectedAnonymousRevenue_eq]
  unfold apCurve
  congr 2
  exact Finset.prod_congr rfl fun i _ => valueLaw_real_Iio (hr i) (hc i) (h0 i) p

/-- **Receipt change when replacing one buyer's curve.** Let `rr : Fin N → ℝ → ℝ` and `f : ℝ →
ℝ` be concave and continuous on `[0, 1]` with nonnegative values at `0`. In the original
instance the buyers' values are independent with laws `valueLaw (rr i)`. In the replacement
instance they are again independent, with buyer `k` now having law `valueLaw f` and all other
laws unchanged. Replacing buyer `k`'s curve by `f` changes the expected anonymous-pricing
receipt at price `p` by `p * (∏ i ∈ univ.erase k, (1 - sellQuantile (rr i) p)) * (sellQuantile f
p - sellQuantile (rr k) p)`. -/
theorem integral_anonymousReceipt_update_sub {N : ℕ} (rr : Fin N → ℝ → ℝ)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (k : Fin N) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hfc : ContinuousOn f (Icc 0 1)) (hf0 : 0 ≤ f 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (Function.update rr k f i)) -
        ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) =
      p * (∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p)) *
        (sellQuantile f p - sellQuantile (rr k) p) := by
  have hu : ∀ i, ConcaveOn ℝ (Icc 0 1) (Function.update rr k f i) ∧
      ContinuousOn (Function.update rr k f i) (Icc 0 1) ∧ 0 ≤ Function.update rr k f i 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self]; exact ⟨hf, hfc, hf0⟩
    · simp only [Function.update_of_ne hik]; exact ⟨hr i, hc i, h0 i⟩
  rw [integral_eq_apCurve _ (fun i => (hu i).1) (fun i => (hu i).2.1) (fun i => (hu i).2.2),
    integral_eq_apCurve rr hr hc h0]
  unfold apCurve
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i => 1 - sellQuantile (rr i) p) (Finset.mem_univ k)]
  have : ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (Function.update rr k f i) p) =
      ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  ring

/-- **Upper semicontinuity of the expected receipt.** Let `rᵢ` and `Rₙᵢ` be continuous and concave
on `[0, 1]` with nonnegative values at `0`, `Rₙᵢ → rᵢ` uniformly on `[0, 1]` for each `i`, and
`Pₙ → p > 0`. For every `ε > 0`, eventually the expected receipt of `Pₙ` for independent buyers
with laws `valueLaw (Rₙᵢ)` is less than that of `p` with laws `valueLaw rᵢ`, plus `ε`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3 (Case I.1 raises one curve via a tangent line; this joint upper-semicontinuity bound for
arbitrary uniformly convergent curves and moving prices is derived here). -/
theorem eventually_integral_anonymousReceipt_lt_add {N : ℕ} {ι : Type*} {l : Filter ι}
    {R : ι → Fin N → ℝ → ℝ} {P : ι → ℝ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ Icc (0 : ℝ) 1, |R n i q - rr i q| < ε)
    (hRr : ∀ n i, ConcaveOn ℝ (Icc 0 1) (R n i)) (hR0 : ∀ n i, 0 ≤ R n i 0)
    (hRc : ∀ n i, ContinuousOn (R n i) (Icc 0 1)) {p : ℝ} (hp : 0 < p)
    (hP : Tendsto P l (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∫ v, anonymousReceipt (P n) v ∂Measure.pi (fun i => valueLaw (R n i)) <
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) + ε := by
  filter_upwards [eventually_apCurve_lt hc h0 hR hR0 hRc hp hP hε] with n hn
  rw [integral_eq_apCurve _ (hRr n) (hRc n) (hR0 n), integral_eq_apCurve _ hr hc h0]
  exact hn

/-- **High prices earn less than `1`.** Let `rᵢ` be continuous on `[0, 1]` with `∑ᵢ rᵢ(0) < 1`,
and let continuous concave curves `R_Δ i` with `R_Δ i 0 ≥ 0` converge to `rᵢ` uniformly on
`[0, 1]` along a filter. There is `M > 0` such that eventually every price `p ≥ M` has expected
receipt less than `1` for the laws `valueLaw (R_Δ i)`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3 and Lemma 10 (Lemma 10 gives the fixed-instance high-price limit `∑ᵢ rᵢ(0)`; this uniform
threshold `M` over a converging family is derived here). -/
theorem exists_eventually_integral_anonymousReceipt_lt_one {N : ℕ} {rr : Fin N → ℝ → ℝ}
    {R : ℝ → Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (htail : ∑ i, rr i 0 < 1) {l : Filter ℝ}
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in l, ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hRr : ∀ Δ i, ConcaveOn ℝ (Icc 0 1) (R Δ i)) (hR0 : ∀ Δ i, 0 ≤ R Δ i 0)
    (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1)) :
    ∃ M > 0, ∀ᶠ Δ in l, ∀ p ≥ M,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) < 1 := by
  obtain ⟨M, hM0, hM⟩ := eventually_tail hc htail hR hR0 hRc
  refine ⟨M, hM0, ?_⟩
  filter_upwards [hM] with Δ hΔ p hp
  rw [integral_eq_apCurve _ (hRr Δ) (hRc Δ) (hR0 Δ)]
  exact hΔ p hp

/-- **Small raises stay feasible.** Let `rᵢ` be continuous and concave on `[0, 1]` with
`rᵢ(0) ≥ 0` and `∑ᵢ rᵢ(0) < 1`, with expected receipt less than `1` at every price `p ≥ v₀ > 0`.
Let continuous concave curves `R_Δ i` with `R_Δ i 0 ≥ 0` converge to `rᵢ` uniformly as `Δ → 0⁺`,
with receipts at most `1` on `(1, v₀]` for small `Δ > 0`. Then for small `Δ > 0` every
finite price `p > 1` has expected receipt at most `1`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3 (Case I.1, footnote 19 asserts feasible positive raises for that construction; this
sufficient condition for arbitrary uniform perturbations at finite prices `p > 1` is derived
here and does not construct a maximal feasible raise). -/
theorem eventually_integral_anonymousReceipt_le_one {N : ℕ} {rr : Fin N → ℝ → ℝ}
    {R : ℝ → Fin N → ℝ → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0)
    (htail : ∑ i, rr i 0 < 1) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hstrict : ∀ p ≥ v₀, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hRr : ∀ Δ i, ConcaveOn ℝ (Icc 0 1) (R Δ i)) (hR0 : ∀ Δ i, 0 ≤ R Δ i 0)
    (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1))
    (hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₀ →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) ≤ 1) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) ≤ 1 := by
  have h := eventually_raise_feasible hc h0 htail hv₀
    (fun p hp => by rw [← integral_eq_apCurve _ hr hc h0]; exact hstrict p hp) hR hR0 hRc
    (by filter_upwards [hloc] with Δ hΔ p hp1 hpv
        rw [← integral_eq_apCurve _ (hRr Δ) (hRc Δ) (hR0 Δ)]; exact hΔ p hp1 hpv)
  filter_upwards [h] with Δ hΔ p hp
  rw [integral_eq_apCurve _ (hRr Δ) (hRc Δ) (hR0 Δ)]
  exact hΔ p hp

/-- Anonymous revenue is monotone in the curves. -/
private theorem apCurve_mono {N : ℕ} {rr ss : Fin N → ℝ → ℝ} (h0 : ∀ i, 0 ≤ rr i 0)
    (hle : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, rr i q ≤ ss i q) {p : ℝ} (hp : 0 ≤ p) :
    apCurve rr p ≤ apCurve ss p := by
  have hs0 : ∀ i, 0 ≤ ss i 0 := fun i => (h0 i).trans (hle i 0 ⟨le_rfl, zero_le_one⟩)
  have hle1 : ∀ i, sellQuantile (ss i) p ≤ 1 := fun i =>
    csSup_le ⟨0, zero_mem_sellSet (hs0 i) p⟩ fun q hq => hq.1.2
  have hmono : ∀ i, sellQuantile (rr i) p ≤ sellQuantile (ss i) p := fun i =>
    sellQuantile_mono (h0 i) (hle i) p
  unfold apCurve
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hp
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [hle1 i]) fun i _ => by linarith [hmono i]

/-- **Monotonicity of the expected receipt in the curves.** For curves `rᵢ ≤ sᵢ` on `[0, 1]`,
all continuous and concave there with `rᵢ(0) ≥ 0`, and a price `p ≥ 0`, the expected receipt of
`p` for the laws `valueLaw rᵢ` is at most that for the laws `valueLaw sᵢ`.

Source: motivated by Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3 (Case I.1(c) uses stochastic dominance for `OPT`; this weak comparison
showing anonymous posted-price receipts do not decrease at any price `p ≥ 0` is derived here). -/
theorem integral_anonymousReceipt_mono {N : ℕ} {rr ss : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (hs : ∀ i, ConcaveOn ℝ (Icc 0 1) (ss i))
    (hsc : ∀ i, ContinuousOn (ss i) (Icc 0 1))
    (hle : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, rr i q ≤ ss i q) {p : ℝ} (hp : 0 ≤ p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (ss i)) := by
  have hs0 : ∀ i, 0 ≤ ss i 0 := fun i => (h0 i).trans (hle i 0 ⟨le_rfl, zero_le_one⟩)
  rw [integral_eq_apCurve _ hr hc h0, integral_eq_apCurve _ hs hsc hs0]
  exact apCurve_mono h0 hle hp

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
