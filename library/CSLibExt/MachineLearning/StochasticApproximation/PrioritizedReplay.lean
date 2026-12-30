/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import MathlibExt.Analysis.InnerProductSpace.PLaplacianMonotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prioritized replay without importance correction

Prioritized replay draws a stored target $y_i$ with probability proportional to a power $\alpha$ of
its distance $|y_i - Q|$ to the current estimate $Q$, and weights the draw by an importance weight
of exponent $\beta$; $\beta = 1$ corrects the draw fully, $\beta = 0$ not at all. On a fixed buffer
of targets, which value does the estimate move to when the correction is partial or absent?

* `replayProb`, `expectedReplayUpdate`: for a buffer of $N$ real targets $y_i$, a real estimate $Q$
  and real exponents $\alpha, \beta$, the sampling probabilities
  $p_i(Q) = |y_i - Q|^\alpha / \sum_j |y_j - Q|^\alpha$ and the expected update
  $D(Q) = \sum_i p_i(Q) (N p_i(Q))^{-\beta} (y_i - Q)$.
* `expectedReplayUpdate_eq`: for a buffer of real targets, real exponents $\alpha, \beta$ and an
  estimate $Q$ different from some target,
  $D(Q) = N^{-\beta} S(Q)^{\beta - 1} \sum_i |y_i - Q|^{\alpha (1 - \beta)} (y_i - Q)$ with
  $S(Q) = \sum_j |y_j - Q|^\alpha > 0$, and for every $r > 1$ the function
  $F_r(Q) = \sum_i |y_i - Q|^r$ has the derivative $-r \sum_i |y_i - Q|^{r - 2} (y_i - Q)$ at $Q$.
* `replay_fixed_point`: for a buffer of real targets, not all equal, $\alpha \ge 0$ and
  $\beta \le 1$, with $r = 2 + \alpha (1 - \beta)$: the expected update vanishes at exactly one
  estimate $Q_r$; it vanishes exactly at the minimizers of $F_r$, and $Q_r$ is the only one; $Q_r$
  lies strictly between the smallest and the largest target; and when $\alpha (1 - \beta) = 0$,
  $Q_r$ is the mean of the targets.
* `replay_two_values`: for a buffer of $N$ real targets with the two values $a < b$, $b$ taken $k$
  times with $0 < k < N$, $\alpha \ge 0$ and $\beta \le 1$:
  $Q_r = a + (b - a) / (1 + ((N - k)/k)^{1/(r - 1)})$ with $r = 2 + \alpha (1 - \beta)$; this
  expression of $r$ tends to $(a + b)/2$ as $r \to \infty$, and increases strictly with $r > 1$ when
  $2 k < N$.

**Reading.** For a buffer of real targets, not all equal, $\alpha \ge 0$ and $\beta \le 1$, the
expected update of prioritized replay is a positive multiple of $-F_r'/r$ with
$r = 2 + \alpha (1 - \beta)$, and it vanishes only at the minimizer of
$\sum_i |y_i - Q|^{2 + \alpha (1 - \beta)}$, which is the mean of the targets when $\alpha = 0$ or
$\beta = 1$. For a buffer of $100$ targets with one reward $1$ and $99$ rewards $0$, $\alpha = 1$
and $\beta = 0$, this minimizer is $1/(1 + \sqrt{99})$, about $0.09$, while the mean is $0.01$.

## References

* T. Schaul, J. Quan, I. Antonoglou and D. Silver, *Prioritized experience replay*, International
  Conference on Learning Representations (ICLR), 2016.
* S. Fujimoto, D. Meger and D. Precup, *An equivalence between loss functions and non-uniform
  sampling in experience replay*, Advances in Neural Information Processing Systems 33 (NeurIPS),
  2020.
-/

@[expose] public section

open Finset Filter Topology

namespace Cslib.MachineLearning.StochasticApproximation.PrioritizedReplay

variable {ι : Type*} [Fintype ι]

/-- **Sampling probabilities of prioritized replay.** Let a buffer hold finitely many real targets
$y_i$, let $Q$ be a real estimate and let $\alpha$ be a real exponent. Target $i$ is drawn with
probability $p_i(Q) = |y_i - Q|^\alpha / \sum_j |y_j - Q|^\alpha$, which is the probability
proportional to the priority $|y_i - Q|^\alpha$ when $\sum_j |y_j - Q|^\alpha > 0$. With Mathlib's
conventions $0^x = 0$ for $x \ne 0$, $0^0 = 1$ and $x/0 = 0$, a target equal to $Q$ has priority $0$
when $\alpha \ne 0$, also for $\alpha < 0$, where the priority $|y_i - Q|^\alpha$ would otherwise be
infinite, and priority $1$ when $\alpha = 0$; when every priority is $0$, every $p_i(Q)$ is $0$.

Source: the proportional prioritization of T. Schaul, J. Quan, I. Antonoglou and D. Silver,
*Prioritized experience replay*, International Conference on Learning Representations (ICLR), 2016,
with the priority $|y_i - Q|^\alpha$ of the error $y_i - Q$ and no added constant. -/
noncomputable def replayProb (α : ℝ) (y : ι → ℝ) (Q : ℝ) (t : ι) : ℝ :=
  |y t - Q| ^ α / ∑ u, |y u - Q| ^ α

/-- **Expected update of prioritized replay.** Let a buffer hold finitely many real targets $y_i$,
$N$ of them, let $Q$ be a real estimate and let $\alpha, \beta$ be real exponents. With the sampling
probabilities $p_i(Q) = |y_i - Q|^\alpha / \sum_j |y_j - Q|^\alpha$ and the importance weights
$(N p_i(Q))^{-\beta}$, the expected update of the estimate, for a step size $1$, is
$D(Q) = \sum_i p_i(Q) (N p_i(Q))^{-\beta} (y_i - Q)$. A term with $y_i = Q$ is $0$ whatever the
value of its weight $(N p_i(Q))^{-\beta}$, which is $0^{-\beta}$ when $p_i(Q) = 0$, since its factor
$y_i - Q$ is $0$.

Source: the importance weights of T. Schaul, J. Quan, I. Antonoglou and D. Silver, *Prioritized
experience replay*, International Conference on Learning Representations (ICLR), 2016, not divided
by their maximum. -/
noncomputable def expectedReplayUpdate (α β : ℝ) (y : ι → ℝ) (Q : ℝ) : ℝ :=
  ∑ t, replayProb α y Q t * ((Fintype.card ι : ℝ) * replayProb α y Q t) ^ (-β) * (y t - Q)

-- The signed power `|x| ^ s * x` is strictly increasing for `s ≥ 0`.
private lemma strictMono_signedPow {s : ℝ} (hs : 0 ≤ s) : StrictMono fun x : ℝ => |x| ^ s * x := by
  intro x z hxz
  have h := InnerProductSpace.inner_norm_rpow_smul_sub_ge (s + 2) (by linarith) z x
  rw [show s + 2 - 2 = s by ring] at h
  simp only [Real.norm_eq_abs, smul_eq_mul, RCLike.inner_apply, conj_trivial] at h
  have hpos : 0 < 1 / 2 ^ (s + 2 - 1) * |z - x| ^ (s + 2) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.2 (by linarith)) _)
  dsimp only
  nlinarith

-- The drift `∑ |y t - Q| ^ s * (y t - Q)`.
private noncomputable def drift (s : ℝ) (y : ι → ℝ) (Q : ℝ) : ℝ :=
  ∑ t, |y t - Q| ^ s * (y t - Q)

-- The drift is strictly decreasing.
private lemma drift_strictAnti [Nonempty ι] {s : ℝ} (hs : 0 ≤ s) (y : ι → ℝ) :
    StrictAnti (drift s y) := by
  intro Q Q' h
  exact Finset.sum_lt_sum_of_nonempty univ_nonempty fun t _ =>
    strictMono_signedPow hs (by linarith : y t - Q' < y t - Q)

-- The drift is continuous.
private lemma drift_continuous {s : ℝ} (hs : 0 ≤ s) (y : ι → ℝ) : Continuous (drift s y) := by
  unfold drift
  refine continuous_finsetSum _ fun t _ => ?_
  have hc : Continuous fun Q : ℝ => y t - Q := continuous_const.sub continuous_id
  exact (hc.abs.rpow_const fun _ => Or.inr hs).mul hc

-- At a zero of the drift some target lies below and some target above.
private lemma drift_eq_zero_bounds {s : ℝ} (hs : 0 ≤ s) {y : ι → ℝ} (hy : ∃ t u, y t ≠ y u)
    {Q : ℝ} (h : drift s y Q = 0) : (∃ t, y t < Q) ∧ ∃ u, Q < y u := by
  have hφ := strictMono_signedPow hs
  have h0 : |(0 : ℝ)| ^ s * 0 = 0 := by simp
  obtain ⟨i₀, j₀, hij⟩ := hy
  have hne : ∃ k, y k ≠ Q := by
    by_contra hc
    push Not at hc
    exact hij ((hc i₀).trans (hc j₀).symm)
  obtain ⟨k, hk⟩ := hne
  constructor
  · by_contra hc
    push Not at hc
    have hpos : 0 < drift s y Q := by
      refine Finset.sum_pos' (fun t _ => ?_) ⟨k, mem_univ _, ?_⟩
      · rw [← h0]; exact hφ.monotone (by linarith [hc t])
      · rw [← h0]; exact hφ (by have := hc k; have := hk; contrapose! this; linarith)
    linarith
  · by_contra hc
    push Not at hc
    have hneg : drift s y Q < 0 := by
      refine Finset.sum_neg' (fun t _ => ?_) ⟨k, mem_univ _, ?_⟩
      · rw [← h0]; exact hφ.monotone (by linarith [hc t])
      · rw [← h0]; exact hφ (by have := hc k; have := hk; contrapose! this; linarith)
    linarith

-- The drift has a zero.
private lemma exists_drift_eq_zero {s : ℝ} (hs : 0 ≤ s) {y : ι → ℝ} (hy : ∃ t u, y t ≠ y u) :
    ∃ Q, drift s y Q = 0 := by
  have hφ := strictMono_signedPow hs
  have h0 : |(0 : ℝ)| ^ s * 0 = 0 := by simp
  obtain ⟨i₀, j₀, hij⟩ := hy
  have hn : (univ : Finset ι).Nonempty := ⟨i₀, mem_univ _⟩
  set m := univ.inf' hn y
  set M := univ.sup' hn y
  have hm : ∀ t, m ≤ y t := fun t => inf'_le y (mem_univ t)
  have hM : ∀ t, y t ≤ M := fun t => le_sup' y (mem_univ t)
  have hmM : m < M := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hm i₀).trans_lt (h.trans_le (hM j₀))
    · exact (hm j₀).trans_lt (h.trans_le (hM i₀))
  obtain ⟨a, ha⟩ := exists_mem_eq_inf' hn y
  obtain ⟨b, hb⟩ := exists_mem_eq_sup' hn y
  have hpos : 0 < drift s y m := by
    refine Finset.sum_pos' (fun t _ => ?_) ⟨b, mem_univ _, ?_⟩
    · rw [← h0]; exact hφ.monotone (by linarith [hm t])
    · rw [← h0]; exact hφ (by rw [← hb.2]; linarith)
  have hneg : drift s y M < 0 := by
    refine Finset.sum_neg' (fun t _ => ?_) ⟨a, mem_univ _, ?_⟩
    · rw [← h0]; exact hφ.monotone (by linarith [hM t])
    · rw [← h0]; exact hφ (by rw [← ha.2]; linarith)
  obtain ⟨Q, -, hQ⟩ := intermediate_value_Icc' hmM.le (drift_continuous hs y).continuousOn
    ⟨hneg.le, hpos.le⟩
  exact ⟨Q, hQ⟩

-- One term of the expected update.
private lemma term_eq {α β N S x : ℝ} (hN : 0 < N) (hS : 0 < S) :
    |x| ^ α / S * (N * (|x| ^ α / S)) ^ (-β) * x =
      N ^ (-β) * S ^ (β - 1) * (|x| ^ (α * (1 - β)) * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have ha : 0 < |x| ^ α := Real.rpow_pos_of_pos (abs_pos.2 hx) α
  have hp : 0 < |x| ^ α / S := div_pos ha hS
  have hpow : |x| ^ α / S * (|x| ^ α / S) ^ (-β) = (|x| ^ α / S) ^ (1 - β) := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  calc |x| ^ α / S * (N * (|x| ^ α / S)) ^ (-β) * x
      = N ^ (-β) * (|x| ^ α / S * (|x| ^ α / S) ^ (-β)) * x := by
        rw [Real.mul_rpow hN.le hp.le]; ring
    _ = N ^ (-β) * S ^ (β - 1) * (|x| ^ (α * (1 - β)) * x) := by
        rw [hpow, Real.div_rpow ha.le hS.le, ← Real.rpow_mul (abs_nonneg x),
          show β - 1 = -(1 - β) by ring, Real.rpow_neg hS.le]
        ring

/-- **For a buffer of real targets and an estimate different from some target, the expected update
of prioritized replay with real exponents $\alpha, \beta$ is a positive multiple of
$\sum_i |y_i - Q|^{\alpha (1 - \beta)} (y_i - Q)$, and $\sum_i |y_i - Q|^r$ has the derivative
$-r \sum_i |y_i - Q|^{r - 2} (y_i - Q)$ for $r > 1$.** Let a buffer hold finitely many real targets
$y_i$, $N$ of them, let $Q$ be a real estimate and let $\alpha, \beta$ be real exponents. Let $Q$
differ from some target $y_k$, and write $S(Q) = \sum_j |y_j - Q|^\alpha$. Then:

1. $N^{-\beta} S(Q)^{\beta - 1} > 0$;
2. the expected update $D(Q) = \sum_i p_i(Q) (N p_i(Q))^{-\beta} (y_i - Q)$, with
   $p_i(Q) = |y_i - Q|^\alpha / S(Q)$, is
   $D(Q) = N^{-\beta} S(Q)^{\beta - 1} \sum_i |y_i - Q|^{\alpha (1 - \beta)} (y_i - Q)$;
3. for every $r > 1$, the function $Q' \mapsto \sum_i |y_i - Q'|^r$ has the derivative
   $-r \sum_i |y_i - Q|^{r - 2} (y_i - Q)$ at $Q$.

Source: in substance, items 2 and 3 for $r = 2 + \alpha (1 - \beta)$ are the equivalence of
S. Fujimoto, D. Meger and D. Precup, *An equivalence between loss functions and non-uniform sampling
in experience replay*, Advances in Neural Information Processing Systems 33 (NeurIPS), 2020, between
prioritized replay with a squared loss and uniform replay with the loss $|y_i - Q|^r / r$. Derived
here: this form, with its proof. -/
theorem expectedReplayUpdate_eq (α β : ℝ) (y : ι → ℝ) {Q : ℝ} (hQ : ∃ t, y t ≠ Q) :
    0 < (Fintype.card ι : ℝ) ^ (-β) * (∑ u, |y u - Q| ^ α) ^ (β - 1) ∧
    expectedReplayUpdate α β y Q = (Fintype.card ι : ℝ) ^ (-β) * (∑ u, |y u - Q| ^ α) ^ (β - 1) *
      ∑ t, |y t - Q| ^ (α * (1 - β)) * (y t - Q) ∧
    ∀ r, 1 < r → HasDerivAt (fun Q' => ∑ t, |y t - Q'| ^ r)
      (-(r * ∑ t, |y t - Q| ^ (r - 2) * (y t - Q))) Q := by
  obtain ⟨k, hk⟩ := hQ
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨k⟩
    exact_mod_cast Fintype.card_pos
  have hS : 0 < ∑ u, |y u - Q| ^ α :=
    Finset.sum_pos' (fun u _ => Real.rpow_nonneg (abs_nonneg _) _)
      ⟨k, mem_univ _, Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hk)) _⟩
  refine ⟨mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hS _), ?_, fun r hr => ?_⟩
  · unfold expectedReplayUpdate replayProb
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => term_eq hN hS
  · have h : ∀ t ∈ (univ : Finset ι), HasDerivAt (fun Q' => |y t - Q'| ^ r)
        (r * |y t - Q| ^ (r - 2) * (y t - Q) * (-1)) Q := fun t _ => by
      have h2 := (hasDerivAt_abs_rpow (y t - Q) hr).comp Q ((hasDerivAt_id Q).const_sub (y t))
      exact h2
    convert HasDerivAt.fun_sum h using 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring

-- The expected update vanishes exactly where the drift of exponent `α (1 - β)` vanishes.
private lemma expectedReplayUpdate_eq_zero_iff (α β : ℝ) {y : ι → ℝ} (hy : ∃ t u, y t ≠ y u)
    (Q : ℝ) : expectedReplayUpdate α β y Q = 0 ↔ drift (α * (1 - β)) y Q = 0 := by
  have hne : ∃ t, y t ≠ Q := by
    by_contra hc
    push Not at hc
    obtain ⟨t, u, hij⟩ := hy
    exact hij ((hc t).trans (hc u).symm)
  obtain ⟨hc, he, -⟩ := expectedReplayUpdate_eq α β y hne
  rw [he, mul_eq_zero, or_iff_right hc.ne']
  rfl

/-- **For a buffer of real targets, not all equal, $\alpha \ge 0$ and $\beta \le 1$, the expected
update of prioritized replay vanishes at exactly one estimate, the only minimizer of
$\sum_i |y_i - Q|^{2 + \alpha (1 - \beta)}$, which lies strictly between the smallest and the
largest target and is the mean when $\alpha (1 - \beta) = 0$.** Let a buffer hold finitely many real
targets $y_i$, $N$ of them, let $Q$ be a real estimate and let $\alpha, \beta$ be real exponents.
Let the targets be not all equal, $\alpha \ge 0$ and $\beta \le 1$, let $r = 2 + \alpha (1 - \beta)$
and $F_r(Q) = \sum_i |y_i - Q|^r$, and let $D(Q) = \sum_i p_i(Q) (N p_i(Q))^{-\beta} (y_i - Q)$ with
$p_i(Q) = |y_i - Q|^\alpha / \sum_j |y_j - Q|^\alpha$. Then:

1. $D(Q) = 0$ for exactly one estimate $Q$;
2. $D(Q) = 0$ if and only if $F_r(Q) \le F_r(Q')$ for every real $Q'$;
3. if $D(Q) = 0$, then $F_r(Q) < F_r(Q')$ for every $Q' \ne Q$;
4. if $D(Q) = 0$, then $y_i < Q < y_j$ for some targets $y_i$ and $y_j$;
5. if $\alpha (1 - \beta) = 0$, then $D(Q) = 0$ if and only if $Q = \frac1N \sum_i y_i$.

Source: derived here, with its proof, for the prioritized replay of T. Schaul, J. Quan,
I. Antonoglou and D. Silver, *Prioritized experience replay*, International Conference on Learning
Representations (ICLR), 2016. -/
theorem replay_fixed_point {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) {y : ι → ℝ}
    (hy : ∃ t u, y t ≠ y u) :
    (∃! Q, expectedReplayUpdate α β y Q = 0) ∧
    (∀ Q, expectedReplayUpdate α β y Q = 0 ↔
      ∀ Q', ∑ t, |y t - Q| ^ (2 + α * (1 - β)) ≤ ∑ t, |y t - Q'| ^ (2 + α * (1 - β))) ∧
    (∀ Q, expectedReplayUpdate α β y Q = 0 → ∀ Q', Q' ≠ Q →
      ∑ t, |y t - Q| ^ (2 + α * (1 - β)) < ∑ t, |y t - Q'| ^ (2 + α * (1 - β))) ∧
    (∀ Q, expectedReplayUpdate α β y Q = 0 → (∃ t, y t < Q) ∧ ∃ u, Q < y u) ∧
    (α * (1 - β) = 0 →
      ∀ Q, expectedReplayUpdate α β y Q = 0 ↔ Q = (∑ t, y t) / Fintype.card ι) := by
  set s := α * (1 - β) with hs_def
  have hs : 0 ≤ s := mul_nonneg hα (by linarith)
  obtain ⟨i₀, j₀, hij⟩ := hy
  have hy' : ∃ t u, y t ≠ y u := ⟨i₀, j₀, hij⟩
  have : Nonempty ι := ⟨i₀⟩
  have hD := expectedReplayUpdate_eq_zero_iff α β hy'
  have hanti := drift_strictAnti hs y
  obtain ⟨Q₀, hQ₀⟩ := exists_drift_eq_zero hs hy'
  set F : ℝ → ℝ := fun Q => ∑ t, |y t - Q| ^ (2 + s) with hF
  have hderiv : ∀ Q, HasDerivAt F (-((2 + s) * drift s y Q)) Q := fun Q => by
    have hQ : ∃ t, y t ≠ Q := by
      by_contra hc
      push Not at hc
      exact hij ((hc i₀).trans (hc j₀).symm)
    have h := (expectedReplayUpdate_eq α β y hQ).2.2 (2 + s) (by linarith)
    rw [show 2 + s - 2 = s by ring] at h
    exact h
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun Q => (hderiv Q).continuousAt
  -- the loss decreases up to the zero of the drift and increases after it
  have hleft : StrictAntiOn F (Set.Iic Q₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic Q₀) hcont.continuousOn fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hderiv x).deriv]
    have : 0 < drift s y x := hQ₀ ▸ hanti hx
    nlinarith
  have hright : StrictMonoOn F (Set.Ici Q₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici Q₀) hcont.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have : drift s y x < 0 := hQ₀ ▸ hanti hx
    nlinarith
  have hmin : ∀ Q', Q' ≠ Q₀ → F Q₀ < F Q' := fun Q' hQ' => by
    rcases lt_or_gt_of_ne hQ' with h | h
    · exact hleft (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 le_rfl) h
    · exact hright (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h
  have hzero : ∀ Q, expectedReplayUpdate α β y Q = 0 ↔ Q = Q₀ := fun Q => by
    rw [hD]
    exact ⟨fun h => hanti.injective (h.trans hQ₀.symm), fun h => h ▸ hQ₀⟩
  refine ⟨⟨Q₀, (hzero Q₀).2 rfl, fun Q hQ => (hzero Q).1 hQ⟩, fun Q => ?_, fun Q hQ Q' hQ' => ?_,
    fun Q hQ => drift_eq_zero_bounds hs hy' ((hD Q).1 hQ), fun h0 Q => ?_⟩
  · rw [hzero]
    refine ⟨fun h Q' => ?_, fun h => ?_⟩
    · rw [h]
      rcases eq_or_ne Q' Q₀ with rfl | hne
      · exact le_rfl
      · exact (hmin Q' hne).le
    · by_contra hne
      exact absurd (h Q₀) (not_le.2 (hmin Q hne))
  · rw [hzero] at hQ
    subst hQ
    exact hmin Q' hQ'
  · rw [hD]
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hdr : drift s y Q = ∑ t, y t - Fintype.card ι * Q := by
      simp only [drift, h0, Real.rpow_zero, one_mul, Finset.sum_sub_distrib, sum_const,
        card_univ, nsmul_eq_mul]
    rw [hdr, eq_div_iff hN]
    constructor <;> intro h <;> linarith

-- A sum over targets with two values.
private lemma sum_two_values {a b : ℝ} {y : ι → ℝ} (hy : ∀ t, y t = a ∨ y t = b) (f : ℝ → ℝ) :
    ∑ t, f (y t) = #{t | y t = b} * f b + (Fintype.card ι - #{t | y t = b} : ℕ) * f a := by
  have h : ∀ t, f (y t) = if y t = b then f b else f a := fun t => by
    split_ifs with hb
    · rw [hb]
    · rw [(hy t).resolve_right hb]
  simp only [h, Finset.sum_ite, sum_const, nsmul_eq_mul]
  rw [← Finset.card_univ (α := ι), ← card_filter_add_card_filter_not (s := univ) (fun t => y t = b)]
  simp

/-- **For a buffer of $N$ real targets with two values $a < b$, $b$ taken $k$ times with
$0 < k < N$, $\alpha \ge 0$ and $\beta \le 1$, the expected update of prioritized replay vanishes
exactly at $a + (b - a)/(1 + ((N - k)/k)^{1/(1 + \alpha (1 - \beta))})$, an expression of
$r = 2 + \alpha (1 - \beta)$ that tends to $(a + b)/2$ as $r \to \infty$ and increases strictly with
$r$ when $2 k < N$.** Let a buffer hold finitely many real targets $y_i$, $N$ of them, let $Q$ be a
real estimate and let $\alpha, \beta$ be real exponents. Let every target be $a$ or $b$, with
$a < b$, let exactly $k$ targets be $b$, with $0 < k < N$, let $\alpha \ge 0$ and $\beta \le 1$, and
let $D(Q) = \sum_i p_i(Q) (N p_i(Q))^{-\beta} (y_i - Q)$ with
$p_i(Q) = |y_i - Q|^\alpha / \sum_j |y_j - Q|^\alpha$. Write
$f(r) = a + (b - a)/(1 + ((N - k)/k)^{1/(r - 1)})$ for real $r$. Then:

1. $D(Q) = 0$ if and only if $Q = a + (b - a)/(1 + ((N - k)/k)^{1/(1 + \alpha (1 - \beta))})$, which
   is $f(2 + \alpha (1 - \beta))$;
2. $f(r) \to (a + b)/2$ as $r \to \infty$;
3. if $2 k < N$, then $f$ is strictly increasing on $r > 1$.

Source: derived here, with its proof, for the prioritized replay of T. Schaul, J. Quan,
I. Antonoglou and D. Silver, *Prioritized experience replay*, International Conference on Learning
Representations (ICLR), 2016. -/
theorem replay_two_values {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) {a b : ℝ} (hab : a < b)
    {y : ι → ℝ} (hy : ∀ t, y t = a ∨ y t = b) {k : ℕ} (hk : #{t | y t = b} = k) (hk0 : 0 < k)
    (hkn : k < Fintype.card ι) :
    (∀ Q, expectedReplayUpdate α β y Q = 0 ↔
      Q = a + (b - a) / (1 + (((Fintype.card ι : ℝ) - k) / k) ^ (1 / (1 + α * (1 - β))))) ∧
    Tendsto (fun r : ℝ => a + (b - a) / (1 + (((Fintype.card ι : ℝ) - k) / k) ^ (1 / (r - 1))))
      atTop (𝓝 ((a + b) / 2)) ∧
    (2 * k < Fintype.card ι → StrictMonoOn
      (fun r : ℝ => a + (b - a) / (1 + (((Fintype.card ι : ℝ) - k) / k) ^ (1 / (r - 1))))
      (Set.Ioi 1)) := by
  set n := Fintype.card ι with hn
  set s := α * (1 - β) with hs_def
  have hs : 0 ≤ s := mul_nonneg hα (by linarith)
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  set c : ℝ := ((n : ℝ) - k) / k with hc_def
  have hc : 0 < c := div_pos (by linarith) hk0'
  -- both values occur
  have hb : ∃ t, y t = b := by
    have : (univ.filter fun t => y t = b).Nonempty := by
      rw [← card_pos]; rw [hk]; exact hk0
    obtain ⟨t, hi⟩ := this
    exact ⟨t, (mem_filter.1 hi).2⟩
  have ha : ∃ u, y u ≠ b := by
    by_contra hcon
    push Not at hcon
    have : (univ.filter fun t => y t = b) = univ := Finset.filter_true_of_mem fun t _ => hcon t
    rw [this, card_univ] at hk
    omega
  obtain ⟨t, hi⟩ := hb
  obtain ⟨u, hj⟩ := ha
  have hy' : ∃ t u, y t ≠ y u := ⟨u, t, by rw [hi]; exact hj⟩
  refine ⟨fun Q => ?_, ?_, fun h2k => ?_⟩
  · set ρ := c ^ (1 / (1 + s)) with hρ
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hc _
    set d := (b - a) / (1 + ρ) with hd
    have hd0 : 0 < d := div_pos (by linarith) (by linarith)
    have hbQ : b - (a + d) = d * ρ := by
      rw [hd]; field_simp; ring
    have hρs : ρ ^ s * ρ = c := by
      rw [← Real.rpow_add_one hρ0.ne', hρ, ← Real.rpow_mul hc.le,
        show 1 / (1 + s) * (s + 1) = 1 by field_simp; ring, Real.rpow_one]
    have hzero : drift s y (a + d) = 0 := by
      have := sum_two_values hy (fun v => |v - (a + d)| ^ s * (v - (a + d)))
      simp only [drift, hk] at this ⊢
      rw [this, hbQ, show a - (a + d) = -d by ring, abs_neg, abs_of_pos hd0,
        abs_of_pos (mul_pos hd0 hρ0), Real.mul_rpow hd0.le hρ0.le]
      rw [Nat.cast_sub hkn.le]
      have e : (k : ℝ) * (d ^ s * ρ ^ s * (d * ρ)) = (n - k) * (d ^ s * d) := by
        have : (k : ℝ) * (d ^ s * ρ ^ s * (d * ρ)) = k * c * (d ^ s * d) := by
          rw [← hρs]; ring
        rw [this, hc_def]; field_simp
      linarith
    have : Nonempty ι := ⟨t⟩
    have hanti := drift_strictAnti hs y
    rw [expectedReplayUpdate_eq_zero_iff α β hy' Q]
    exact ⟨fun h => hanti.injective (h.trans hzero.symm), fun h => h ▸ hzero⟩
  · have h1 : Tendsto (fun r : ℝ => 1 / (r - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have h2 := ((Real.continuousAt_const_rpow hc.ne').tendsto).comp h1
    rw [Real.rpow_zero] at h2
    have h3 := tendsto_const_nhds (x := a).add
      ((tendsto_const_nhds (x := b - a)).div ((tendsto_const_nhds (x := (1 : ℝ))).add h2)
        (by norm_num))
    rw [show a + (b - a) / (1 + 1) = (a + b) / 2 by ring] at h3
    exact h3
  · have hc1 : 1 < c := by
      rw [hc_def, lt_div_iff₀ hk0']
      have : (2 * k : ℝ) < n := by exact_mod_cast h2k
      linarith
    intro r₁ hr₁ r₂ hr₂ h12
    simp only [Set.mem_Ioi] at hr₁ hr₂
    have he : 1 / (r₂ - 1) < 1 / (r₁ - 1) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hp : c ^ (1 / (r₂ - 1)) < c ^ (1 / (r₁ - 1)) := (Real.rpow_lt_rpow_left_iff hc1).2 he
    have hp0 : 0 < c ^ (1 / (r₂ - 1)) := Real.rpow_pos_of_pos hc _
    dsimp only
    have : (b - a) / (1 + c ^ (1 / (r₁ - 1))) < (b - a) / (1 + c ^ (1 / (r₂ - 1))) :=
      div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
    linarith

end Cslib.MachineLearning.StochasticApproximation.PrioritizedReplay
