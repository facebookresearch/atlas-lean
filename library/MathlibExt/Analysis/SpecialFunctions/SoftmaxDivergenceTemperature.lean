/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExpLimits
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.Calculus.LHopital

/-!
# The divergence between two softmaxes at high and low temperature

Two vectors of logits $z$ and $v$ on a finite set of answers, for instance those of a teacher and of
a student in distillation, are compared through the relative entropy
$D(T) = \sum_i p_T(i) \log (p_T(i) / q_T(i))$ of their softmaxes $p_T$ and $q_T$ at a common
temperature $T$, where $p_T(i) = e^{z_i / T} / \sum_j e^{z_j / T}$. What does the temperature
change?

* **High temperature.** As $T \to \infty$, $T^2 D(T)$ tends to half the variance of the differences
  $z_i - v_i$, all answers counted equally ($0$ when there is none), which is $0$ exactly when the
  logits differ by a constant. This concerns the divergence itself, not its gradient; so $T^2 D(T)$
  keeps a finite criterion at high temperature, which compares all the logits.
* **Low temperature.** If the first vector has a unique largest logit, at the answer $y_1$, then as
  $T \to 0^+$, $T D(T)$ tends to $\max_i v_i - v_{y_1}$, the gap between the largest logit of the
  second vector and its logit at $y_1$. The limit depends on the teacher only through its best
  answer, and is $0$ exactly when that answer is also a best answer of the student; a tie among the
  largest logits of the first vector is not treated.
* **Every temperature.** For $T \ne 0$, $D(T) \ge 0$, with equality exactly when the logits differ
  by a constant: the temperature changes the weight of the errors, not the exact solution.

The logits are fixed; nothing is said about training. For an empty answer set the divergence and
variance are zero and the constant-shift condition is vacuous. The proof below treats the nonempty
case.

## Main statements

* `tendsto_sq_mul_softmaxDivergence_atTop`: the high-temperature limit.
* `tendsto_mul_softmaxDivergence_nhdsGT_zero`: the low-temperature limit.
* `softmaxDivergence_eq_zero_iff`: at every nonzero temperature.

## Proof

With $s = 1/T$ and the log-sum-exp $L(x) = \log \sum_i e^{x_i}$,
$D(T) = \varphi(s) = L(s v) - L(s z) + s \sum_i p_T(i) (z_i - v_i)$.

* **High temperature.** By l'Hôpital's rule, $\varphi(s) / s^2$ has the limit of
  $\varphi'(s) / (2 s)$ as $s \to 0^+$. Here $\varphi'(s) = \psi(s) + s\, C(s)$, where
  $\psi(s) = \sum_i v_i (q_T(i) - p_T(i))$ vanishes at $s = 0$ and $C(s)$ is the covariance of $z$
  and $z - v$ under $p_T$; so the limit is $(\psi'(0) + C(0)) / 2$, and $\psi'(0) + C(0)$ is the
  variance of $z - v$ under the uniform law.
* **Low temperature.** For $T>0$, $T D(T) = T L(v / T) - T L(z / T) + \sum_i p_T(i) (z_i - v_i)$. As
  $T \to 0^+$, $T L(v / T)$ tends to $\max_i v_i$, $T L(z / T)$ to $z_{y_1}$, and $p_T$ concentrates
  on $y_1$.
* **Every temperature.** Gibbs' inequality gives $D(T) \ge 0$, with equality exactly when
  $p_T = q_T$, that is, when $z / T$ and $v / T$ differ by a constant.

## References

* G. Hinton, O. Vinyals and J. Dean, *Distilling the Knowledge in a Neural Network*, preprint,
  arXiv:1503.02531, 2015 (not read; unverified).
-/

@[expose] public section

open Finset Filter Topology MathlibExt.Probability.FiniteProbability

namespace Real

variable {ι : Type*} [Fintype ι]

/-- **The relative entropy of two softmaxes at a common temperature.** For a finite set $\iota$,
real logits $z$ and $v$ on $\iota$ and a real number $T$, $D(T) = \sum_i p_T(i)
\log(p_T(i)/q_T(i))$, where $p_T(i) = e^{z_i/T} / \sum_j e^{z_j/T}$ and $q_T(i) = e^{v_i/T} / \sum_j
e^{v_j/T}$; a quotient by $0$ is read as $0$, so that $D(0) = 0$, and $D(T) = 0$ when $\iota$ is
empty.

Source: The soft-target cross-entropy in G. Hinton, O. Vinyals and J. Dean, *Distilling the
Knowledge in a Neural Network*, preprint, arXiv:1503.02531, 2015 (not read; unverified), compares
teacher and student softmaxes at a common positive temperature. It equals this divergence plus the
entropy of the teacher's softmax. -/
noncomputable def softmaxDivergence (z v : ι → ℝ) (T : ℝ) : ℝ :=
  ∑ i, softmax (fun j ↦ z j / T) i *
    log (softmax (fun j ↦ z j / T) i / softmax (fun j ↦ v j / T) i)

/-! ### The divergence through log-sum-exp -/

-- The divergence as a function of the inverse temperature `s`.
private noncomputable def divAt (z v : ι → ℝ) (s : ℝ) : ℝ :=
  logSumExp (s • v) - logSumExp (s • z) + s * ((z - v) ⬝ᵥ softmax (s • z))

omit [Fintype ι] in
-- Dividing by `T` is scaling by `T⁻¹`.
private theorem div_eq_smul (z : ι → ℝ) (T : ℝ) : (fun j ↦ z j / T) = T⁻¹ • z := by
  funext j
  simp [div_eq_inv_mul]

-- The divergence at temperature `T` is the function of the inverse temperature at `T⁻¹`.
private theorem softmaxDivergence_eq_divAt [Nonempty ι] (z v : ι → ℝ) (T : ℝ) :
    softmaxDivergence z v T = divAt z v T⁻¹ := by
  rw [softmaxDivergence, div_eq_smul, div_eq_smul, divAt]
  have hterm : ∀ i, softmax (T⁻¹ • z) i * log (softmax (T⁻¹ • z) i / softmax (T⁻¹ • v) i) =
      softmax (T⁻¹ • z) i * (T⁻¹ * (z i - v i)) +
        softmax (T⁻¹ • z) i * (logSumExp (T⁻¹ • v) - logSumExp (T⁻¹ • z)) := by
    intro i
    rw [log_div (softmax_pos _ i).ne' (softmax_pos _ i).ne', log_softmax, log_softmax]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_softmax, one_mul]
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### At every temperature -/

-- The divergence is nonnegative and vanishes exactly when the logits differ by a constant.
private theorem divergence_zero [Nonempty ι] (z v : ι → ℝ) {T : ℝ} (hT : T ≠ 0) :
    0 ≤ softmaxDivergence z v T ∧ (softmaxDivergence z v T = 0 ↔ ∃ c, ∀ i, z i = v i + c) := by
  obtain ⟨h0, hiff⟩ := sum_mul_log_div_nonneg_eq_zero_iff (softmax (fun j ↦ z j / T))
    (softmax (fun j ↦ v j / T)) (fun i ↦ (softmax_pos _ i).le) (fun i ↦ (softmax_pos _ i).le)
    (fun i h ↦ absurd h (softmax_pos _ i).ne') (by rw [sum_softmax, sum_softmax])
  refine ⟨h0, ?_⟩
  change softmaxDivergence z v T = 0 ↔ _ at hiff
  rw [hiff]
  constructor
  · intro h
    refine ⟨T * (logSumExp (fun j ↦ z j / T) - logSumExp (fun j ↦ v j / T)), fun i ↦ ?_⟩
    have hl := congrArg log (h i)
    rw [log_softmax, log_softmax] at hl
    field_simp at hl
    linear_combination hl
  · rintro ⟨c, hc⟩ i
    have e : (fun j ↦ z j / T) = fun j ↦ v j / T + c / T := by
      funext j
      rw [hc j, add_div]
    rw [e, softmax_add_const]

/-! ### High temperature -/

-- The derivative of the log-sum-exp along the line `s ↦ s • v`.
private theorem hasDerivAt_logSumExp_smul [Nonempty ι] (v : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ logSumExp (t • v)) (v ⬝ᵥ softmax (s • v)) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v s := by
    simpa using (hasDerivAt_id s).smul_const v
  have h := (hasFDerivAt_logSumExp (s • v)).comp_hasDerivAt s hline
  rw [dotL_apply] at h
  exact h

-- The derivative of a softmax mean along the line `s ↦ s • z`.
private theorem hasDerivAt_dotProduct_softmax_smul [Nonempty ι] (r z : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ r ⬝ᵥ softmax (t • z))
      (z ⬝ᵥ fun i ↦ softmax (s • z) i * (r i - r ⬝ᵥ softmax (s • z))) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • z) z s := by
    simpa using (hasDerivAt_id s).smul_const z
  have h := (hasFDerivAt_dotProduct_softmax r (s • z)).comp_hasDerivAt s hline
  rw [dotL_apply] at h
  exact h

-- The coordinates of the softmax along a line are continuous.
private theorem continuous_softmax_smul [Nonempty ι] (z : ι → ℝ) (i : ι) :
    Continuous fun t : ℝ ↦ softmax (t • z) i :=
  continuous_iff_continuousAt.2 fun t ↦ by
    have h1 : ContinuousAt (fun w : ι → ℝ ↦ softmax w i) (t • z) :=
      (hasFDerivAt_softmax_apply (t • z) i).continuousAt
    have h2 : Continuous fun t : ℝ ↦ t • z := continuous_id.smul continuous_const
    exact ContinuousAt.comp (f := fun t : ℝ ↦ t • z) (g := fun w : ι → ℝ ↦ softmax w i) h1
      h2.continuousAt

-- The softmax of the zero vector is uniform.
private theorem softmax_zero_smul (z : ι → ℝ) (i : ι) :
    softmax ((0 : ℝ) • z) i = (Fintype.card ι : ℝ)⁻¹ := by
  simp [softmax, exp_zero, Finset.sum_const, Finset.card_univ]

-- The second-order coefficient: for weights `u` of sum `1` and `a = z - v`,
-- `-(a ⬝ w) + z ⬝ (u (a - a ⬝ u))` is the variance of `a` under `u`, with `w = u (v - v ⬝ u)`.
private theorem second_order_eq_variance {u : ι → ℝ} (hu : ∑ i, u i = 1) (z v : ι → ℝ) :
    -((z - v) ⬝ᵥ fun i ↦ u i * (v i - v ⬝ᵥ u)) +
        (z ⬝ᵥ fun i ↦ u i * ((z - v) i - (z - v) ⬝ᵥ u)) =
      variance u (fun i ↦ z i - v i) := by
  rw [variance_eq_sub hu]
  simp only [dotProduct, expectation, Pi.sub_apply]
  set mv := ∑ i, v i * u i
  set ma := ∑ i, (z i - v i) * u i
  set mz := ∑ i, z i * u i
  have hma : ma = mz - mv := by
    simp only [ma, mz, mv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : ∑ i, (z i - v i) * (u i * (v i - mv)) = ∑ i, (z i - v i) * u i * v i - ma * mv := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i, z i * (u i * (z i - v i - ma)) = ∑ i, z i * u i * (z i - v i) - mz * ma := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ i, u i * (z i - v i) = ma := Finset.sum_congr rfl fun i _ ↦ by ring
  have h4 : ∑ i, u i * (z i - v i) ^ 2 =
      ∑ i, z i * u i * (z i - v i) - ∑ i, (z i - v i) * u i * v i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3, h4, hma]
  ring

-- As `s → 0⁺`, the divergence at inverse temperature `s`, divided by `s²`, tends to half the
-- variance of `z - v` under the uniform law.
private theorem tendsto_divAt_div_sq [Nonempty ι] (z v : ι → ℝ) :
    Tendsto (fun s ↦ divAt z v s / s ^ 2) (𝓝[>] 0)
      (𝓝 (variance (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (fun i ↦ z i - v i) / 2)) := by
  set C : ℝ → ℝ := fun s ↦ z ⬝ᵥ fun i ↦
    softmax (s • z) i * ((z - v) i - (z - v) ⬝ᵥ softmax (s • z)) with hC
  set ψ : ℝ → ℝ := fun s ↦ v ⬝ᵥ softmax (s • v) - v ⬝ᵥ softmax (s • z) with hψ
  set φ' : ℝ → ℝ := fun s ↦ ψ s + s * C s with hφ'
  -- the derivative of the divergence
  have hderiv : ∀ s, HasDerivAt (divAt z v) (φ' s) s := by
    intro s
    have h := ((hasDerivAt_logSumExp_smul v s).sub (hasDerivAt_logSumExp_smul z s)).add
      ((hasDerivAt_id s).mul (hasDerivAt_dotProduct_softmax_smul (z - v) z s))
    convert h using 1
    · funext t
      simp [divAt]
    · simp only [hφ', hψ, hC, id, one_mul]
      rw [sub_dotProduct]
      ring
  have hu : ∀ i, softmax ((0 : ℝ) • z) i = (Fintype.card ι : ℝ)⁻¹ := softmax_zero_smul z
  have hu' : ∀ i, softmax ((0 : ℝ) • v) i = (Fintype.card ι : ℝ)⁻¹ := softmax_zero_smul v
  have hsum : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := sum_inv_card_eq_one
  -- the divergence vanishes at `0`
  have h0 : divAt z v 0 = 0 := by simp [divAt]
  have hφ0 : Tendsto (divAt z v) (𝓝[>] 0) (𝓝 0) := by
    have h := (hderiv 0).continuousAt.tendsto
    rw [h0] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  -- the slope of `ψ` at `0`
  have hψ0 : ψ 0 = 0 := by
    simp only [hψ]
    have e : softmax ((0 : ℝ) • v) = softmax ((0 : ℝ) • z) := funext fun i ↦ by rw [hu, hu']
    rw [e, sub_self]
  set w : ι → ℝ := fun i ↦ (Fintype.card ι : ℝ)⁻¹ * (v i - v ⬝ᵥ fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
  have hψd : HasDerivAt ψ (v ⬝ᵥ w - z ⬝ᵥ w) 0 := by
    have h := (hasDerivAt_dotProduct_softmax_smul v v 0).sub
      (hasDerivAt_dotProduct_softmax_smul v z 0)
    have e1 : softmax ((0 : ℝ) • v) = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := funext hu'
    have e2 : softmax ((0 : ℝ) • z) = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := funext hu
    rw [e1, e2] at h
    exact h
  have hslope := hψd.tendsto_slope_zero_right
  simp only [zero_add, hψ0, sub_zero, smul_eq_mul] at hslope
  -- the limit of `C`
  have hCcont : Continuous C := by
    simp only [hC, dotProduct]
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
    refine (continuous_softmax_smul z i).mul (continuous_const.sub ?_)
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_softmax_smul z j)
  have hC0 : Tendsto C (𝓝[>] 0) (𝓝 (C 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hCcont.tendsto 0)
  have hlim : Tendsto (fun s ↦ φ' s / (2 * s)) (𝓝[>] 0)
      (𝓝 ((v ⬝ᵥ w - z ⬝ᵥ w + C 0) / 2)) := by
    have h := (hslope.add hC0).div_const 2
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := ne_of_gt hs
    simp only [hφ']
    field_simp
  have hval : (v ⬝ᵥ w - z ⬝ᵥ w + C 0) / 2 =
      variance (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (fun i ↦ z i - v i) / 2 := by
    congr 1
    rw [← second_order_eq_variance hsum z v]
    have e2 : softmax ((0 : ℝ) • z) = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := funext hu
    simp only [hC, e2, w, sub_dotProduct]
    ring
  rw [hval] at hlim
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hderiv)
    (Eventually.of_forall fun s ↦ hasDerivAt_pow 2 s) ?_ hφ0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : (0 : ℝ) < s := hs
    positivity
  · have h := ((continuous_pow 2).tendsto (0 : ℝ))
    rw [zero_pow two_ne_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
    norm_num

/-! ### Low temperature -/

-- As `T → 0⁺`, `T` times the log-sum-exp of `v / T` tends to the largest entry of `v`.
private theorem tendsto_mul_logSumExp [Nonempty ι] (v : ι → ℝ) :
    Tendsto (fun T ↦ T * logSumExp (T⁻¹ • v)) (𝓝[>] 0) (𝓝 (univ.sup' univ_nonempty v)) := by
  have hmain := (tendsto_neg_one_div_mul_log_mean_exp v).2.2
  have hγ : Tendsto (fun T : ℝ ↦ -T⁻¹) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  have hcomp := hmain.comp hγ
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlim : Tendsto (fun T : ℝ ↦ (fun γ : ℝ ↦
      -(1 / γ) * log ((∑ i, exp (-γ * v i)) / (Fintype.card ι : ℝ))) (-T⁻¹) +
        T * log (Fintype.card ι : ℝ)) (𝓝[>] 0) (𝓝 (univ.sup' univ_nonempty v + 0 * log _)) :=
    hcomp.add ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul_const _)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun T ↦ ?_)
  simp only [logSumExp, Pi.smul_apply, smul_eq_mul, neg_neg, one_div, inv_neg, inv_inv]
  rw [log_div (sum_exp_pos _).ne' hK.ne']
  ring

open Classical in
-- As `T → 0⁺`, the softmax of `z / T` concentrates on the unique largest entry of `z`.
private theorem tendsto_softmax_unique (z : ι → ℝ) (y₁ : ι) (hz : ∀ y, y ≠ y₁ → z y < z y₁)
    (i : ι) :
    Tendsto (fun T : ℝ ↦ softmax (T⁻¹ • z) i) (𝓝[>] 0) (𝓝 (if i = y₁ then 1 else 0)) := by
  have h := tendsto_softmax_neg_div_nhdsGT_zero (fun j ↦ -z j) i
  have e : (fun σ : ℝ ↦ softmax (fun j ↦ -(-z j) / σ) i) = fun T ↦ softmax (T⁻¹ • z) i := by
    funext T
    rw [← div_eq_smul]
    simp only [neg_neg]
  rw [e] at h
  convert h using 2
  by_cases hi : i = y₁
  · subst hi
    have hfilter : (univ.filter fun j ↦ ∀ l, -z j ≤ -z l) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hj
        by_contra hne
        have := hj i
        have := hz j hne
        linarith
      · rintro rfl l
        by_cases hl : l = j
        · rw [hl]
        · linarith [hz l hl]
    have hall : ∀ l, -z i ≤ -z l := fun l ↦ by
      by_cases hl : l = i
      · rw [hl]
      · linarith [hz l hl]
    simp only [hfilter, card_singleton, Nat.cast_one, inv_one, hall, implies_true, ↓reduceIte]
  · have hnot : ¬ ∀ l, -z i ≤ -z l := fun h' ↦ by
      have := h' y₁
      have := hz i hi
      linarith
    simp only [hi, hnot, ↓reduceIte]

-- The variance of finitely many numbers vanishes exactly when they are all equal to one number.
private theorem sampleVar_eq_zero_iff_exists (a : ι → ℝ) :
    sampleVar a = 0 ↔ ∃ c, ∀ i, a i = c := by
  rw [sampleVar_eq_zero_iff]
  constructor
  · intro h
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i ↦ isEmptyElim i⟩
    · exact ⟨a i₀, fun i ↦ h i i₀⟩
  · rintro ⟨c, hc⟩ i j
    rw [hc i, hc j]

/-! ### The theorems -/

/-- **At high temperature, T² times the divergence tends to half the variance of the differences of
the logits, which is 0 exactly when the logits differ by a constant.** Let $\iota$ be a finite set
of answers, $z$ and $v$ two vectors of real logits on $\iota$ (for instance those of a teacher and
of a student), and for a temperature $T$ let $p_T$ and $q_T$ be the softmaxes of $z / T$ and
$v / T$, with $p_T(i) = e^{z_i / T} / \sum_j e^{z_j / T}$, and
$D(T) = \sum_i p_T(i) \log (p_T(i) / q_T(i))$ the relative entropy of $p_T$ with respect to $q_T$.
Let
$\mathrm{Var}(z - v) = \frac{1}{K} \sum_i \bigl(z_i - v_i - \frac{1}{K} \sum_j (z_j - v_j)\bigr)^2$
be the variance of the differences, all answers counted equally, where $K$ is the number of
answers; it is $0$ when there is none. Then:

1. $T^2 D(T)$ tends to $\mathrm{Var}(z - v) / 2$ as $T \to \infty$;
2. $\mathrm{Var}(z - v) = 0$ exactly when there is a constant $c$ with $z_i = v_i + c$ for every
   answer $i$.

This concerns the divergence itself, not its gradient.

Source: Derived here for the divergence itself. For a nonempty set of answers, G. Hinton, O. Vinyals
and J. Dean, *Distilling the Knowledge in a Neural Network*, preprint, arXiv:1503.02531, 2015 (not
read; unverified), give the high-temperature approximation to the student-logit gradient of the
soft-target cross-entropy: after multiplication by $T^2$ it approaches the gradient of half the mean
squared difference of the separately centred logits. -/
theorem tendsto_sq_mul_softmaxDivergence_atTop (z v : ι → ℝ) :
    Tendsto (fun T ↦ T ^ 2 * softmaxDivergence z v T) atTop
        (𝓝 (sampleVar (fun i ↦ z i - v i) / 2)) ∧
      (sampleVar (fun i ↦ z i - v i) = 0 ↔ ∃ c, ∀ i, z i = v i + c) := by
  refine ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty ι with hι | hι
    · simp [softmaxDivergence, sampleVar]
    rw [sampleVar_eq_variance]
    have h := (tendsto_divAt_div_sq z v).comp tendsto_inv_atTop_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [Function.comp_apply, softmaxDivergence_eq_divAt]
    field_simp
  · rw [sampleVar_eq_zero_iff_exists]
    exact exists_congr fun c ↦ forall_congr' fun i ↦ sub_eq_iff_eq_add'

/-- **At low temperature, T times the divergence tends to the gap between the largest logit of the
second vector and its logit at the unique best answer of the first.** Let $\iota$ be a finite set of
answers, $z$ and $v$ two vectors of real logits on $\iota$ (for instance those of a teacher and of a
student), and for a temperature $T$ let $p_T$ and $q_T$ be the softmaxes of $z / T$ and $v / T$,
with $p_T(i) = e^{z_i / T} / \sum_j e^{z_j / T}$, and $D(T) = \sum_i p_T(i) \log (p_T(i) / q_T(i))$
the relative entropy of $p_T$ with respect to $q_T$. Assume that the first vector has a unique
largest logit, at the answer $y_1$: $z_y < z_{y_1}$ for every $y \ne y_1$. Then:

1. $T D(T)$ tends to $\max_i v_i - v_{y_1}$ as $T \to 0^+$;
2. this limit is $0$ exactly when $v_y \le v_{y_1}$ for every answer $y$, that is, when the best
   answer of the teacher is a best answer of the student.

Source: derived here. -/
theorem tendsto_mul_softmaxDivergence_nhdsGT_zero (z v : ι → ℝ) (y₁ : ι)
    (hz : ∀ y, y ≠ y₁ → z y < z y₁) :
    Tendsto (fun T ↦ T * softmaxDivergence z v T) (𝓝[>] 0)
        (𝓝 (univ.sup' ⟨y₁, mem_univ y₁⟩ v - v y₁)) ∧
      (univ.sup' ⟨y₁, mem_univ y₁⟩ v - v y₁ = 0 ↔ ∀ y, v y ≤ v y₁) := by
  classical
  have : Nonempty ι := ⟨y₁⟩
  refine ⟨?_, ?_⟩
  · have hzmax : univ.sup' univ_nonempty z = z y₁ := by
      refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) (Finset.le_sup' z (mem_univ y₁))
      by_cases hy : y = y₁
      · rw [hy]
      · exact (hz y hy).le
    have hdot : Tendsto (fun T : ℝ ↦ (z - v) ⬝ᵥ softmax (T⁻¹ • z)) (𝓝[>] 0)
        (𝓝 ((z - v) ⬝ᵥ fun i ↦ if i = y₁ then 1 else 0)) := by
      simp only [dotProduct]
      exact tendsto_finsetSum _ fun i _ ↦ (tendsto_softmax_unique z y₁ hz i).const_mul _
    have hval : ((z - v) ⬝ᵥ fun i ↦ if i = y₁ then (1 : ℝ) else 0) = z y₁ - v y₁ := by
      simp [dotProduct]
    rw [hval] at hdot
    have h := ((tendsto_mul_logSumExp v).sub (tendsto_mul_logSumExp z)).add hdot
    rw [hzmax] at h
    have e : univ.sup' univ_nonempty v - z y₁ + (z y₁ - v y₁) =
        univ.sup' ⟨y₁, mem_univ y₁⟩ v - v y₁ := by ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hT' : T ≠ 0 := ne_of_gt hT
    rw [softmaxDivergence_eq_divAt, divAt]
    field_simp
  · rw [sub_eq_zero]
    constructor
    · intro h y
      rw [← h]
      exact Finset.le_sup' v (mem_univ y)
    · intro h
      exact le_antisymm (Finset.sup'_le _ _ fun y _ ↦ h y) (Finset.le_sup' v (mem_univ y₁))

/-- **At every temperature T ≠ 0 the divergence is nonnegative, and it is 0 exactly when the logits
differ by a constant.** Let $\iota$ be a finite set of answers, $z$ and $v$ two vectors of real
logits on $\iota$ (for instance those of a teacher and of a student), and for a temperature $T$ let
$p_T$ and $q_T$ be the softmaxes of $z / T$ and $v / T$, with
$p_T(i) = e^{z_i / T} / \sum_j e^{z_j / T}$, and $D(T) = \sum_i p_T(i) \log (p_T(i) / q_T(i))$ the
relative entropy of $p_T$ with respect to $q_T$. For every $T \ne 0$:

1. $D(T) \ge 0$;
2. $D(T) = 0$ exactly when there is a constant $c$ with $z_i = v_i + c$ for every answer $i$.

Source: derived here. -/
theorem softmaxDivergence_eq_zero_iff (z v : ι → ℝ) {T : ℝ} (hT : T ≠ 0) :
    0 ≤ softmaxDivergence z v T ∧ (softmaxDivergence z v T = 0 ↔ ∃ c, ∀ i, z i = v i + c) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [softmaxDivergence]
  exact divergence_zero z v hT

end Real
