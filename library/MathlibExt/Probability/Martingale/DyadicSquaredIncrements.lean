/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.DyadicQuadraticVariation
import MathlibExt.Probability.MartingaleOrthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moment of a sum of squared martingale increments -/

open MeasureTheory Filter Finset
open scoped ENNReal NNReal
open MathlibExt.Probability.Martingale

namespace WantedExt.Probability.DyadicSquaredIncrementsSecondMoment

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma sq_int {f : Ω → ℝ} (hf : MemLp f ∞ μ) : Integrable (fun w => f w ^ 2) μ := by
  simpa only [sq] using ((hf.fun_mul hf : MemLp _ ∞ μ).integrable (by simp))

-- Finite martingale-transform isometry, with no restriction on neighboring mesh widths.
private lemma sum_isometry {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ μ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (hX : ∀ j, MemLp (M (t j)) ∞ μ)
    (W : ℕ → Ω → ℝ) (hW : ∀ j, StronglyMeasurable[ℱ (t j)] (W j))
    (hWi : ∀ j, MemLp (W j) ∞ μ) (l : ℕ) :
    ∫ w, (∑ j ∈ range l, W j w * (M (t (j + 1)) w - M (t j) w)) ^ 2 ∂μ =
      ∑ j ∈ range l, ∫ w, (W j w * (M (t (j + 1)) w - M (t j) w)) ^ 2 ∂μ := by
  let d j := M (t (j + 1)) - M (t j)
  let Y j := W j * d j
  let S (k : ℕ) := ∑ j ∈ range k, Y j
  have di (j : ℕ) : MemLp (d j) ∞ μ := (hX _).sub (hX _)
  have yi (j : ℕ) : MemLp (Y j) ∞ μ := (hWi j).mul (di j)
  have si (k : ℕ) : MemLp (S k) ∞ μ := by
    have eq : S k = fun w => ∑ j ∈ range k, Y j w := by funext w; simp [S, Finset.sum_apply]
    rw [eq]
    exact memLp_finsetSum _ (fun j _ => yi j)
  have sm (k : ℕ) : StronglyMeasurable[ℱ (t k)] (S k) := by
    apply Finset.stronglyMeasurable_sum
    intro j hj
    have hjk := mem_range.mp hj
    exact ((hW j).mono (ℱ.mono (ht hjk.le))).mul
      (((hM.stronglyAdapted _).mono (ℱ.mono (ht hjk))).sub
        ((hM.stronglyAdapted _).mono (ℱ.mono (ht hjk.le))))
  let G : Filtration ℕ mΩ :=
    ⟨fun j => ℱ (t j), fun _ _ h => ℱ.mono (ht h), fun j => ℱ.le (t j)⟩
  have sampled : Martingale (M ∘ t) G μ :=
    ⟨fun j => hM.stronglyAdapted _, fun _ _ h => hM.condExp_ae_eq (ht h)⟩
  change (∫ w, (∑ j ∈ range l, Y j w) ^ 2 ∂μ) = ∑ j ∈ range l, ∫ w, Y j w ^ 2 ∂μ
  induction l with
  | zero => simp
  | succ k ih =>
    have cross := sampled.integral_sub_mul_eq_zero (Nat.le_succ k) ((sm k).mul (hW k))
      (sq_int ((si k).mul (hWi k))) (fun j => sq_int (hX j))
    have cx : ∫ w, S k w * Y k w ∂μ = 0 := by
      have eq (w : Ω) : S k w * Y k w = d k w * (S k w * W k w) := by
        change S k w * (W k w * d k w) = d k w * (S k w * W k w)
        ring
      simp_rw [eq]
      exact cross
    have ip : Integrable (fun w => S k w * Y k w) μ :=
      ((si k).fun_mul (yi k) : MemLp _ ∞ μ).integrable (by simp)
    have step (w : Ω) : (∑ j ∈ range (k + 1), Y j w) ^ 2 =
        (S k w ^ 2 + 2 * (S k w * Y k w)) + Y k w ^ 2 := by
      rw [sum_range_succ]
      simp only [S, Finset.sum_apply]
      ring
    simp_rw [step]
    have iadd : Integrable (fun w => S k w ^ 2 + 2 * (S k w * Y k w)) μ :=
      (sq_int (si k)).add (ip.const_mul 2)
    rw [integral_add iadd (sq_int (yi k)),
      integral_add (sq_int (si k)) (ip.const_mul 2), integral_const_mul, cx,
      mul_zero, add_zero, sum_range_succ]
    simpa only [S, Finset.sum_apply] using congrArg (· + ∫ w, Y k w ^ 2 ∂μ) ih

private lemma mesh_bound {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ μ)
    {K : ℝ} (hb : ∀ᵐ w ∂μ, ∀ s, |M s w| ≤ K) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (hz : ∀ᵐ w ∂μ, M (t 0) w = 0) (l : ℕ) :
    ∫ w, (∑ j ∈ range l, (M (t (j + 1)) w - M (t j) w) ^ 2) ^ 2 ∂μ ≤ 10 * K ^ 4 := by
  let X j := M (t j)
  let d j := X (j + 1) - X j
  let S (w : Ω) := ∑ j ∈ range l, X j w * d j w
  let Q (w : Ω) := ∑ j ∈ range l, d j w ^ 2
  have xi (j : ℕ) : MemLp (X j) ∞ μ := MemLp.of_bound (hM.integrable _).aestronglyMeasurable K
    (hb.mono fun w hw => hw (t j))
  have di (j : ℕ) : MemLp (d j) ∞ μ := (xi _).sub (xi _)
  have si : MemLp S ∞ μ := memLp_finsetSum _ (fun j _ => (xi j).fun_mul (di j))
  have qi : MemLp Q ∞ μ := memLp_finsetSum _ (fun j _ => by
    simpa only [sq] using ((di j).fun_mul (di j) : MemLp _ ∞ μ))
  have xb (j : ℕ) : ∀ᵐ w ∂μ, (X j w) ^ 2 ≤ K ^ 2 := hb.mono fun w hw =>
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hw (t j)) 2)
  have energy : (∑ j ∈ range l, ∫ w, d j w ^ 2 ∂μ) ≤ K ^ 2 := by
    have iso := sum_isometry hM t ht xi (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
      (fun _ => memLp_const 1) l
    simp only [one_mul] at iso
    change (∫ w, (∑ j ∈ range l, (X (j + 1) w - X j w)) ^ 2 ∂μ) = _ at iso
    have telescope (w : Ω) := sum_range_sub (fun j => X j w) l
    simp_rw [telescope] at iso
    change (∑ j ∈ range l, ∫ w, (X (j + 1) w - X j w) ^ 2 ∂μ) ≤ K ^ 2
    rw [← iso]
    calc
      _ = ∫ w, (X l w) ^ 2 ∂μ := integral_congr_ae (hz.mono fun w hw => by
        change (X l w - M (t 0) w) ^ 2 = _
        rw [hw, sub_zero])
      _ ≤ ∫ _, K ^ 2 ∂μ := integral_mono_ae (sq_int (xi l)) (integrable_const _) (xb l)
      _ = _ := by simp
  have trans : ∫ w, S w ^ 2 ∂μ ≤ K ^ 4 := by
    have iso := sum_isometry hM t ht xi X (fun j => hM.stronglyAdapted _) xi l
    calc
      _ = ∑ j ∈ range l, ∫ w, (X j w * d j w) ^ 2 ∂μ := iso
      _ ≤ ∑ j ∈ range l, K ^ 2 * ∫ w, d j w ^ 2 ∂μ := by
        apply sum_le_sum
        intro j _
        rw [← integral_const_mul]
        apply integral_mono_ae (sq_int ((xi j).fun_mul (di j))) ((sq_int (di j)).const_mul _)
        filter_upwards [xb j] with w hw
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = K ^ 2 * ∑ j ∈ range l, ∫ w, d j w ^ 2 ∂μ := (mul_sum ..).symm
      _ ≤ K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left energy (sq_nonneg K)
      _ = K ^ 4 := by ring
  have tel (w : Ω) : Q w + 2 * S w = X l w ^ 2 - X 0 w ^ 2 := by
    unfold Q S
    rw [mul_sum, ← sum_add_distrib, ← sum_range_sub (fun j => X j w ^ 2) l]
    apply sum_congr rfl
    intro j _
    simp only [d, Pi.sub_apply]
    ring
  have bd : ∀ᵐ w ∂μ, Q w ^ 2 ≤ 2 * K ^ 4 + 8 * S w ^ 2 := by
    filter_upwards [hz, xb l] with w hw hb'
    have eq := tel w
    change X 0 w = 0 at hw
    rw [hw, zero_pow (by decide), sub_zero] at eq
    rw [show Q w = X l w ^ 2 - 2 * S w by linarith]
    have h4 := pow_le_pow_left₀ (sq_nonneg _) hb' 2
    nlinarith only [h4, sq_nonneg (X l w ^ 2 + 2 * S w)]
  change ∫ w, Q w ^ 2 ∂μ ≤ _
  calc
    _ ≤ ∫ w, 2 * K ^ 4 + 8 * S w ^ 2 ∂μ :=
      integral_mono_ae (sq_int qi) ((integrable_const _).add ((sq_int si).const_mul 8)) bd
    _ = 2 * K ^ 4 + 8 * ∫ w, S w ^ 2 ∂μ := by
      rw [integral_add (integrable_const _) ((sq_int si).const_mul 8), integral_const_mul 8]
      simp
    _ ≤ _ := by linarith

/-- **Second-moment bound with constant `10` for dyadic squared increments.** Let `M` be a real
martingale for a filtration `ℱ`, with `M 0 = 0` almost surely and `|M t| ≤ K` for every `t ≥ 0`
outside a single null set. For `n : ℕ` and `T ≥ 0`, the dyadic quadratic sum `Q_T^n`
(`dyadicQuadVar M T n`) satisfies `E[(Q_T^n) ^ 2] ≤ 10 * K ^ 4`. No completeness or
right-continuity of `ℱ` and no continuity of the paths of `M` is assumed.

For the deterministic times clipped at `T`, summation by parts writes the squared-increment sum as
the terminal square minus twice a martingale transform, and orthogonality bounds the second moment
of that transform by `K ^ 4`.

Source: derived here. -/
public theorem Martingale.dyadicQuadVar_sq_integral_le
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ℝ≥0 → Ω → ℝ} (K : ℝ) (T : ℝ≥0) (n : ℕ)
    (hM : Martingale M ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hbound : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ K) :
    ∫ ω, (dyadicQuadVar M T n ω) ^ 2 ∂μ ≤ 10 * K ^ 4 := by
  -- The estimate is on a finite deterministic mesh; no stopping-time approximation is needed.
  let t (j : ℕ) := min T ((j : ℝ≥0) / 2 ^ n)
  have ht : Monotone t := fun _ _ h =>
    min_le_min_left _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
  have hz : ∀ᵐ w ∂μ, M (t 0) w = 0 := by simpa [t] using h0
  have h := mesh_bound hM hbound t ht hz ⌈(T : ℝ) * 2 ^ n⌉₊
  simpa only [dyadicQuadVar, t, Nat.cast_add, Nat.cast_one] using h

/-- **Uniform second-moment bound for dyadic squared increments.** Let `M` be a real martingale
with continuous paths for a filtration `ℱ` satisfying the usual conditions (completeness
`ℱ.IsComplete μ` and right-continuity `ℱ.IsRightContinuous`), with `M 0 = 0` almost surely
and `|M t| ≤ K` for every `t ≥ 0` outside a single null set, where `0 < K`. For `n : ℕ`
and `T ≥ 0`, the dyadic quadratic sum `Q_T^n` (`dyadicQuadVar M T n`) adds the squared
increments of `M` over the `⌈T * 2 ^ n⌉` mesh-`2 ^ -n` intervals meeting `[0, T]`, the last
one truncated at `T`; every further term vanishes. Then `E[(Q_T^n) ^ 2] ≤ 48 * K ^ 4` on the
probability space carrying `M`.

Source: Dexter Chua, *Part III — Stochastic Calculus and Applications*, §2.4, Quadratic
variation
(https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4),
proof of the bounded-martingale case, second-moment estimate, whose sum runs over the
untruncated grid up to `⌈2 ^ n * T⌉ * 2 ^ -n`. The source does not prove the bound for
the grid truncated at `T`. -/
public theorem Martingale.dyadic_squared_increments_second_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ℝ≥0 → Ω → ℝ} (K : ℝ) (T : ℝ≥0) (n : ℕ)
    (hM : Martingale M ℱ μ)
    (hcomplete : ℱ.IsComplete μ)
    (hright : ℱ.IsRightContinuous)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hK : 0 < K)
    (hbound : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ K) :
    ∫ ω, (dyadicQuadVar M T n ω) ^ 2 ∂μ ≤ 48 * K ^ 4 := by
  -- `hcomplete`, `hright` and `hcont` are kept from the wanted statement; the general
  -- theorem above does not need them.
  have _kept := And.intro hcomplete (And.intro hright hcont)
  exact (Martingale.dyadicQuadVar_sq_integral_le K T n hM h0 hbound).trans
    (by linarith [pow_nonneg hK.le 4])

end WantedExt.Probability.DyadicSquaredIncrementsSecondMoment
