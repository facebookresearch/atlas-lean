/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Probability.SubmartingaleConvergence

/-!
# The Robbins–Siegmund theorem

Let `V n` and `c n` be nonnegative processes adapted to a filtration `ℱ`, with `V n` integrable,
and let `a n` and `b n` be real sequences with `∑ n, |a n|` and `∑ n, |b n|` finite. If
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + b n - c n` almost surely for every `n`, then almost surely
`V n` converges to a finite limit and `∑ n, c n` is finite. Such a process `V` is an almost
supermartingale: with `a = b = c = 0` it is a nonnegative supermartingale.

## Main results

* `MeasureTheory.ae_exists_tendsto_and_summable_of_condExp_le`: the theorem.

## Implementation notes

As `V n ≥ 0`, the hypothesis for `a` and `b` gives it for their positive parts, which are summable
because they are dominated by `|a n|` and `|b n|`; and `c n` is integrable, as
`0 ≤ c n ≤ (1 + a n) V n + b n`. So it suffices to treat nonnegative `a` and `b` and integrable
`c`. With `p n = ∏ k < n, (1 + a k)`, the process
`W n = V n / p n + ∑ k < n, (c k - b k) / p (k + 1)` is a supermartingale whose negative parts are
at most `∑ n, b n`, so it converges almost surely
(`MeasureTheory.Supermartingale.exists_ae_tendsto_of_negPart_bdd`). As `1 ≤ p n ≤ exp (∑ n, a n)`,
the nondecreasing partial sums of `c k / p (k + 1)` are bounded along such a path, hence `c` is
summable, and `V n / p n` and the nondecreasing `p n` converge, hence so does `V n`.

## References

* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in *Optimizing Methods in Statistics* (J. S. Rustagi, ed.), Academic Press,
  1971 (not read; unverified).
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

-- The theorem for nonnegative `a` and `b` and integrable `c`.
private theorem ae_exists_tendsto_and_summable_of_nonneg [IsProbabilityMeasure μ] {V c : ℕ → Ω → ℝ}
    {a b : ℕ → ℝ} (hV : StronglyAdapted ℱ V) (hc : StronglyAdapted ℱ c)
    (hVi : ∀ n, Integrable (V n) μ) (hci : ∀ n, Integrable (c n) μ)
    (hV0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω) (hc0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ c n ω) (ha0 : ∀ n, 0 ≤ a n)
    (hb0 : ∀ n, 0 ≤ b n) (ha : Summable a) (hb : Summable b)
    (h : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => (1 + a n) * V n ω + b n - c n ω) :
    ∀ᵐ ω ∂μ, (∃ L, Tendsto (fun n => V n ω) atTop (𝓝 L)) ∧ Summable fun n => c n ω := by
  -- The products `p n = ∏ k < n, (1 + a k)`.
  set p : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, (1 + a k) with hp
  have hp_succ : ∀ n, p (n + 1) = p n * (1 + a n) := fun n => Finset.prod_range_succ _ n
  have hp1 : ∀ n, 1 ≤ p n := by
    intro n
    induction n with
    | zero => simp [hp]
    | succ n ih =>
      rw [hp_succ]
      exact one_le_mul_of_one_le_of_one_le ih (by linarith [ha0 n])
  have hp0 : ∀ n, 0 < p n := fun n => lt_of_lt_of_le one_pos (hp1 n)
  have hpmono : Monotone p := monotone_nat_of_le_succ fun n => by
    rw [hp_succ]
    exact le_mul_of_one_le_right (hp0 n).le (by linarith [ha0 n])
  set E := Real.exp (∑' k, a k) with hE
  have hpE : ∀ n, p n ≤ E := by
    intro n
    calc p n ≤ ∏ k ∈ Finset.range n, Real.exp (a k) :=
          Finset.prod_le_prod₀ (fun k _ => by linarith [ha0 k])
            (fun k _ => by linarith [Real.add_one_le_exp (a k)])
      _ = Real.exp (∑ k ∈ Finset.range n, a k) := (Real.exp_sum _ _).symm
      _ ≤ E := Real.exp_le_exp.2 (ha.sum_le_tsum _ fun k _ => ha0 k)
  -- The rescaled process `W`, a supermartingale bounded below by `-∑ b`.
  set W : ℕ → Ω → ℝ := fun n ω =>
    V n ω / p n + ∑ k ∈ Finset.range n, (c k ω - b k) / p (k + 1) with hW
  have hcm : ∀ k n, k ≤ n → StronglyMeasurable[ℱ n] (fun ω => (c k ω - b k) / p (k + 1)) :=
    fun k n hkn => (((show StronglyMeasurable[ℱ n] (c k) from (hc k).mono (ℱ.mono hkn)).measurable
      |>.sub_const _).div_const _).stronglyMeasurable
  have hsum_sm : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω => ∑ k ∈ Finset.range n, (c k ω - b k) / p (k + 1)) := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun k hk => hcm k n (Finset.mem_range.1 hk).le
  have hsum_int : ∀ n, Integrable
      (fun ω => ∑ k ∈ Finset.range n, (c k ω - b k) / p (k + 1)) μ := fun n =>
    integrable_finsetSum _ fun k _ => ((hci k).sub (integrable_const _)).div_const _
  have hWsuper : Supermartingale W ℱ μ := by
    refine supermartingale_nat
      (fun n => (((show StronglyMeasurable[ℱ n] (V n) from hV n).measurable.div_const _
        ).stronglyMeasurable).add (hsum_sm n))
      (fun n => ((hVi n).div_const _).add (hsum_int n)) fun n => ?_
    set G : Ω → ℝ := fun ω => ∑ k ∈ Finset.range (n + 1), (c k ω - b k) / p (k + 1) with hG
    have hWn : W (n + 1) = (p (n + 1))⁻¹ • V (n + 1) + G := by
      funext ω
      simp only [hW, hG, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    have hGsm : StronglyMeasurable[ℱ n] G := Finset.stronglyMeasurable_fun_sum _ fun k hk =>
      hcm k n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have hce : μ[W (n + 1) | ℱ n] =ᵐ[μ] (p (n + 1))⁻¹ • μ[V (n + 1) | ℱ n] + G := by
      rw [hWn]
      refine (condExp_add ((hVi _).smul _) (hsum_int (n + 1)) _).trans ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le n) hGsm (hsum_int (n + 1))]
      filter_upwards [condExp_smul (μ := μ) (p (n + 1))⁻¹ (V (n + 1)) (ℱ n)] with ω hω
      simp only [Pi.add_apply, hω]
    filter_upwards [hce, h n] with ω h1 h2
    rw [h1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hG, hW, Finset.sum_range_succ]
    have hkey : (p (n + 1))⁻¹ * ((1 + a n) * V n ω + b n - c n ω) + (c n ω - b n) / p (n + 1) =
        V n ω / p n := by
      rw [hp_succ]
      have := hp0 n
      have : 0 < 1 + a n := by linarith [ha0 n]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hp0 (n + 1)).le)
    linarith
  -- Pathwise bounds.
  have hV0' : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ V n ω := ae_all_iff.2 hV0
  have hc0' : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ c n ω := ae_all_iff.2 hc0
  have hbk : ∀ k, b k / p (k + 1) ≤ b k := fun k => div_le_self (hb0 k) (hp1 _)
  have hbk0 : ∀ k, 0 ≤ b k / p (k + 1) := fun k => div_nonneg (hb0 k) (hp0 _).le
  have hbsum : Summable fun k => b k / p (k + 1) := hb.of_nonneg_of_le hbk0 hbk
  have hlow : ∀ᵐ ω ∂μ, ∀ n, -∑' k, b k ≤ W n ω := by
    filter_upwards [hV0', hc0'] with ω hVω hcω n
    have h1 : 0 ≤ V n ω / p n := div_nonneg (hVω n) (hp0 n).le
    have h2 : -∑ k ∈ Finset.range n, b k / p (k + 1) ≤
        ∑ k ∈ Finset.range n, (c k ω - b k) / p (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ => by
        rw [sub_div]
        linarith [div_nonneg (hcω k) (hp0 (k + 1)).le]
    have h3 := hbsum.sum_le_tsum (Finset.range n) fun k _ => hbk0 k
    have h4 := hbsum.tsum_le_tsum hbk hb
    simp only [hW]
    linarith
  have hbdd : ∀ n, ∫ ω, (W n ω)⁻ ∂μ ≤ ∑' k, b k := by
    intro n
    have hB : 0 ≤ ∑' k, b k := tsum_nonneg hb0
    calc ∫ ω, (W n ω)⁻ ∂μ ≤ ∫ _ω, ∑' k, b k ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => negPart_nonneg _)
            (integrable_const _) ?_
          filter_upwards [hlow] with ω hω
          exact sup_le (by linarith [hω n]) hB
      _ = ∑' k, b k := by simp
  obtain ⟨X, -, hX⟩ := hWsuper.exists_ae_tendsto_of_negPart_bdd hbdd
  -- Along a path where `W` converges.
  filter_upwards [hX, hV0', hc0'] with ω hWω hVω hcω
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, c k ω / p (k + 1) with hS
  have hWeq : ∀ n, W n ω = V n ω / p n + S n - ∑ k ∈ Finset.range n, b k / p (k + 1) := by
    intro n
    simp only [hW, hS, sub_div, Finset.sum_sub_distrib]
    ring
  obtain ⟨M, hM⟩ := hWω.bddAbove_range
  have hS_le : ∀ n, S n ≤ M + ∑' k, b k := by
    intro n
    have h1 : W n ω ≤ M := hM ⟨n, rfl⟩
    have h2 : 0 ≤ V n ω / p n := div_nonneg (hVω n) (hp0 n).le
    have h3 := hbsum.sum_le_tsum (Finset.range n) fun k _ => hbk0 k
    have h4 := hbsum.tsum_le_tsum hbk hb
    linarith [hWeq n]
  have hck0 : ∀ k, 0 ≤ c k ω / p (k + 1) := fun k => div_nonneg (hcω k) (hp0 _).le
  have hcsum' : Summable fun k => c k ω / p (k + 1) := summable_of_sum_range_le hck0 hS_le
  refine ⟨?_, ?_⟩
  · have hq : Tendsto (fun n => V n ω / p n) atTop
        (𝓝 (X ω - ∑' k, c k ω / p (k + 1) + ∑' k, b k / p (k + 1))) := by
      have := (hWω.sub hcsum'.hasSum.tendsto_sum_nat).add hbsum.hasSum.tendsto_sum_nat
      refine this.congr fun n => ?_
      simp only [hWeq n, hS]
      ring
    have hpconv := tendsto_atTop_ciSup hpmono ⟨E, by rintro _ ⟨n, rfl⟩; exact hpE n⟩
    refine ⟨_, (hpconv.mul hq).congr fun n => ?_⟩
    field_simp [(hp0 n).ne']
  · refine hcsum'.mul_left E |>.of_nonneg_of_le hcω fun k => ?_
    calc c k ω = p (k + 1) * (c k ω / p (k + 1)) := by field_simp [(hp0 (k + 1)).ne']
      _ ≤ E * (c k ω / p (k + 1)) := mul_le_mul_of_nonneg_right (hpE _) (hck0 k)

/-- **Robbins–Siegmund theorem.** Let $(\mathcal F_n)_{n \ge 0}$ be a filtration on a probability
space. Let $(V_n)$ and $(c_n)$ be real processes adapted to $(\mathcal F_n)$, with $V_n$ integrable
and $V_n \ge 0$ and $c_n \ge 0$ almost surely, and let $(a_n)$ and $(b_n)$ be real sequences with
$\sum_n |a_n| < \infty$ and $\sum_n |b_n| < \infty$. Suppose that for every $n$, almost surely,
$$\mathbb E[V_{n+1} \mid \mathcal F_n] \le (1 + a_n)\, V_n + b_n - c_n.$$
Then almost surely $V_n$ converges to a finite limit as $n \to \infty$ and $\sum_n c_n < \infty$.

Source: derived here. Background: H. Robbins and D. Siegmund, *A convergence theorem for non
negative almost supermartingales and some applications*, in *Optimizing Methods in Statistics*
(J. S. Rustagi, ed.), Academic Press, 1971 (not read; unverified). -/
theorem ae_exists_tendsto_and_summable_of_condExp_le [IsProbabilityMeasure μ] {V c : ℕ → Ω → ℝ}
    {a b : ℕ → ℝ} (hV : StronglyAdapted ℱ V) (hc : StronglyAdapted ℱ c)
    (hVi : ∀ n, Integrable (V n) μ) (hV0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω)
    (hc0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ c n ω) (ha : Summable a) (hb : Summable b)
    (h : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => (1 + a n) * V n ω + b n - c n ω) :
    ∀ᵐ ω ∂μ, (∃ L, Tendsto (fun n => V n ω) atTop (𝓝 L)) ∧ Summable fun n => c n ω := by
  -- `c n` is integrable: `0 ≤ c n ≤ (1 + a n) V n + b n` almost surely.
  have hci : ∀ n, Integrable (c n) μ := by
    intro n
    refine Integrable.mono' (((hVi n).const_mul (1 + a n)).add (integrable_const (b n)))
      ((hc n).mono (ℱ.le n)).aestronglyMeasurable ?_
    filter_upwards [h n, condExp_nonneg (m := ℱ n) (hV0 (n + 1)), hc0 n] with ω h1 h2 h3
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    have h2' : (0 : ℝ) ≤ μ[V (n + 1) | ℱ n] ω := h2
    simp only [Pi.add_apply]
    linarith
  -- The hypothesis holds for the positive parts of `a` and `b`.
  have hpos : ∀ x : ℕ → ℝ, Summable x → Summable fun n => max (x n) 0 := fun x hx =>
    hx.abs.of_nonneg_of_le (fun n => le_max_right _ _) fun n =>
      max_le (le_abs_self _) (abs_nonneg _)
  refine ae_exists_tendsto_and_summable_of_nonneg (a := fun n => max (a n) 0)
    (b := fun n => max (b n) 0) hV hc hVi hci hV0 hc0 (fun n => le_max_right _ _)
    (fun n => le_max_right _ _) (hpos a ha) (hpos b hb) fun n => ?_
  filter_upwards [h n, hV0 n] with ω h1 h2
  have : (1 + a n) * V n ω ≤ (1 + max (a n) 0) * V n ω :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left (a n) 0]) h2
  linarith [le_max_left (b n) 0]

end MeasureTheory
