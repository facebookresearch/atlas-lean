/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-!
# Bayesian persuasion with a binary state

A sender commits to a signaling policy for a state `ω ∈ {true, false}` with prior probability
`p` of `true`: when the state is `true` it announces `true` with probability `stayTrue`, and when
the state is `false` it announces `false` with probability `stayFalse` (`Policy`). A receiver who
hears the signal `s` updates the prior to the posterior `posterior p π s` by Bayes' rule, and the
sender's payoff is a function `O` of that posterior. The expected payoff of the policy is
`value p π O = ∑ₛ ℙ(s) O(posterior p π s)`.

The posteriors average to the prior (`sum_signalProb_mul_posterior`), so the curvature of `O`
decides the optimal policy: when `O` is concave, no disclosure is optimal
(`value_le_of_concaveOn`); when `O` is convex, full disclosure is optimal
(`value_le_of_convexOn`); when `O` is continuous on `[0, 1]`, convex and then concave, an
exaggerating policy (state `true` always announced) is optimal
(`exists_isExaggeration_forall_value_le`); when `O` is continuous on `[0, 1]`, concave and then
convex, a downplaying policy (state `false` always announced) is optimal
(`exists_isDownplay_forall_value_le`).

## References

* E. Kamenica and M. Gentzkow, "Bayesian persuasion", American Economic Review 101 (2011),
  2590–2615.
* S. Pathak and A. A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment
  on Heterogeneous Networks", arXiv:2207.11578 (2022), Section 2.2 and Appendix A.3.
-/

@[expose] public section

open Set

namespace MathlibExt.GameTheory.BinaryPersuasion

/-- **Signaling policy for a binary state.** A policy announces `true` with probability
`stayTrue` when the state is `true`, and announces `false` with probability `stayFalse` when the
state is `false`; the pair `(stayTrue, stayFalse) ∈ [0, 1]²` describes the policy completely.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011),
2590–2615; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (a binary policy
is a pair `p_a = π(s = A | r = A)`, `p_b = π(s = B | r = B)`). -/
structure Policy where
  /-- The probability of announcing `true` when the state is `true`. -/
  stayTrue : ℝ
  /-- The probability of announcing `false` when the state is `false`. -/
  stayFalse : ℝ
  stayTrue_mem : stayTrue ∈ Icc (0 : ℝ) 1
  stayFalse_mem : stayFalse ∈ Icc (0 : ℝ) 1

namespace Policy

/-- **Signal law of a policy.** `π.prob s ω` is the probability of the signal `s` when the state
is `ω`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (the conditional
distribution `π(s | r)` of the signalled state given the real state). -/
def prob (π : Policy) : Bool → Bool → ℝ
  | true, true => π.stayTrue
  | false, true => 1 - π.stayTrue
  | true, false => 1 - π.stayFalse
  | false, false => π.stayFalse

/-- **Relabelled policy.** The policy obtained by exchanging the names of the two states and of
the two signals.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), compare Proposition 1 (which
relabels only the signals of a two-state system). -/
def swap (π : Policy) : Policy :=
  ⟨π.stayFalse, π.stayTrue, π.stayFalse_mem, π.stayTrue_mem⟩

/-- **No disclosure.** A policy discloses nothing when it announces `true` with the same
probability in both states: `π(true | true) = π(true | false)`, that is,
`stayTrue + stayFalse = 1`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2, Eq. (4)
(`π(s = A | r = A) = π(s = A | r = B)`, the policies with `p_a + p_b = 1`). -/
def IsUninformative (π : Policy) : Prop :=
  π.stayTrue + π.stayFalse = 1

/-- **Full disclosure.** The policy that always announces the true state.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2, Eq. (3)
(`π(s = A | r = A) = 1`, `π(s = B | r = B) = 1`). -/
def fullDisclosure : Policy :=
  ⟨1, 1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩

/-- **Exaggeration.** A policy exaggerates the state `true` when it always announces `true` in the
state `true`; in the state `false` it may announce `true` with some nonnegative probability.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 4.2, Eq. (10) (the high
state is always signalled correctly, the low state is signalled as high "with some non-negative
probability"). -/
def IsExaggeration (π : Policy) : Prop :=
  π.stayTrue = 1

/-- **Downplay.** A policy downplays the state `true` when it always announces `false` in the
state `false`; in the state `true` it may announce `false` with some nonnegative probability.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 4.2, Eq. (11) (the low
state is always signalled correctly, the high state is signalled as low "with some non-negative
probability"). -/
def IsDownplay (π : Policy) : Prop :=
  π.stayFalse = 1

end Policy

/-- **Prior law of the state.** The state is `true` with probability `p` and `false` with
probability `1 - p`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (the prior `μ₀` with
`μ₀(l) = 1 - μ₀(h)`). -/
def stateProb (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

/-- **Signal probability.** The probability `ℙ(s) = ∑_ω ℙ(ω) π(s | ω)` of the signal `s`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (the denominator of
Bayes' rule). -/
def signalProb (p : ℝ) (π : Policy) (s : Bool) : ℝ :=
  ∑ ω, stateProb p ω * π.prob s ω

/-- **Posterior belief.** The probability `p π(s | true) / ℙ(s)` of the state `true` after the
signal `s`, by Bayes' rule; it is `0` for a signal of probability `0`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (the posterior
`μ_π(ι | ι_S)` by Bayes' rule). -/
noncomputable def posterior (p : ℝ) (π : Policy) (s : Bool) : ℝ :=
  p * π.prob s true / signalProb p π s

/-- **Value of a policy.** The expected payoff `∑ₛ ℙ(s) O(posterior p π s)` of a sender whose
payoff is the function `O` of the receiver's posterior belief.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011),
2590–2615; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (the sender's
utility as a function of the receiver's belief). -/
noncomputable def value (p : ℝ) (π : Policy) (O : ℝ → ℝ) : ℝ :=
  ∑ s, signalProb p π s * O (posterior p π s)

variable {p : ℝ} {π : Policy}

/-- **The signal law is a probability.** `0 ≤ π(s | ω) ≤ 1`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (`π(· | r)` is a
conditional distribution). -/
theorem Policy.prob_mem_Icc (π : Policy) (s ω : Bool) : π.prob s ω ∈ Icc (0 : ℝ) 1 := by
  have h1 := π.stayTrue_mem
  have h2 := π.stayFalse_mem
  cases s <;> cases ω <;> simp only [Policy.prob, mem_Icc] at h1 h2 ⊢ <;>
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Signal probability of `true`.** `ℙ(true) = p stayTrue + (1 - p) (1 - stayFalse)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3 (the denominators
of the posteriors). -/
theorem signalProb_true (p : ℝ) (π : Policy) :
    signalProb p π true = p * π.stayTrue + (1 - p) * (1 - π.stayFalse) := by
  simp only [signalProb, Fintype.sum_bool, stateProb, Policy.prob]

/-- **Signal probability of `false`.** `ℙ(false) = p (1 - stayTrue) + (1 - p) stayFalse`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3 (the denominators
of the posteriors). -/
theorem signalProb_false (p : ℝ) (π : Policy) :
    signalProb p π false = p * (1 - π.stayTrue) + (1 - p) * π.stayFalse := by
  simp only [signalProb, Fintype.sum_bool, stateProb, Policy.prob]

/-- **The signal probabilities sum to one.**

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2. -/
theorem sum_signalProb (p : ℝ) (π : Policy) : ∑ s, signalProb p π s = 1 := by
  rw [Fintype.sum_bool, signalProb_true, signalProb_false]
  ring

/-- **The joint weight of the state `true` is at most the signal probability.**
`p π(s | true) ≤ ℙ(s)` for `p ∈ [0, 1]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (Bayes' rule). -/
theorem mul_prob_le_signalProb (hp : p ∈ Icc (0 : ℝ) 1) (s : Bool) :
    p * π.prob s true ≤ signalProb p π s := by
  have h := π.prob_mem_Icc s false
  have : 0 ≤ (1 - p) * π.prob s false := mul_nonneg (by linarith [hp.2]) h.1
  simp only [signalProb, Fintype.sum_bool, stateProb]
  linarith

/-- **Signal probabilities are nonnegative.** `0 ≤ ℙ(s)` for a prior `p ∈ [0, 1]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2. -/
theorem signalProb_nonneg (hp : p ∈ Icc (0 : ℝ) 1) (s : Bool) : 0 ≤ signalProb p π s :=
  (mul_nonneg hp.1 (π.prob_mem_Icc s true).1).trans (mul_prob_le_signalProb hp s)

/-- **Posteriors are probabilities.** `0 ≤ posterior p π s ≤ 1` for `p ∈ [0, 1]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2. -/
theorem posterior_mem_Icc (hp : p ∈ Icc (0 : ℝ) 1) (s : Bool) :
    posterior p π s ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg hp.1 (π.prob_mem_Icc s true).1) (signalProb_nonneg hp s),
    div_le_one_of_le₀ (mul_prob_le_signalProb hp s) (signalProb_nonneg hp s)⟩

/-- **Bayes' rule.** `ℙ(s) · posterior p π s = p π(s | true)` for a prior `p ∈ [0, 1]`, also for a
signal of probability `0`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (Bayes' rule). -/
theorem signalProb_mul_posterior (hp : p ∈ Icc (0 : ℝ) 1) (s : Bool) :
    signalProb p π s * posterior p π s = p * π.prob s true := by
  rcases eq_or_ne (signalProb p π s) 0 with h0 | h0
  · have h1 := mul_prob_le_signalProb (π := π) hp s
    have h2 := mul_nonneg hp.1 (π.prob_mem_Icc s true).1
    rw [h0, zero_mul]
    linarith
  · exact mul_div_cancel₀ _ h0

/-- **Bayes' rule for the state `false`.** `ℙ(s) (1 - posterior p π s) = (1 - p) π(s | false)` for a
prior `p ∈ [0, 1]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (Bayes' rule). -/
theorem signalProb_mul_one_sub_posterior (hp : p ∈ Icc (0 : ℝ) 1) (s : Bool) :
    signalProb p π s * (1 - posterior p π s) = (1 - p) * π.prob s false := by
  rw [mul_one_sub, signalProb_mul_posterior hp]
  simp only [signalProb, Fintype.sum_bool, stateProb]
  ring

/-- **Bayes plausibility.** The posteriors average to the prior:
`∑ₛ ℙ(s) posterior p π s = p` for a prior `p ∈ [0, 1]`.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011),
2590–2615; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (the
concavification argument). -/
theorem sum_signalProb_mul_posterior (hp : p ∈ Icc (0 : ℝ) 1) :
    ∑ s, signalProb p π s * posterior p π s = p := by
  simp only [signalProb_mul_posterior hp, ← Finset.mul_sum]
  rw [Fintype.sum_bool]
  simp only [Policy.prob]
  ring

/-- **Joint expectations through posteriors.** For `p ∈ [0, 1]` and any `F`,
`∑_ω ℙ(ω) ∑ₛ π(s | ω) F s ω = ∑ₛ ℙ(s) (μₛ F s true + (1 - μₛ) F s false)`, where `μₛ` is the
posterior after `s`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1 (the identity
`𝔼_{ι, ι_S} b(𝓔_k(x); ι) = 𝔼_{ι, ι_S} b̃(𝓔_k(x); μ_π, ι_S)`). -/
theorem sum_stateProb_mul_sum (hp : p ∈ Icc (0 : ℝ) 1) (F : Bool → Bool → ℝ) :
    ∑ ω, stateProb p ω * ∑ s, π.prob s ω * F s ω =
      ∑ s, signalProb p π s * (posterior p π s * F s true + (1 - posterior p π s) * F s false) := by
  have h : ∀ s, signalProb p π s * (posterior p π s * F s true + (1 - posterior p π s) * F s false)
      = p * π.prob s true * F s true + (1 - p) * π.prob s false * F s false := by
    intro s
    rw [mul_add, ← mul_assoc, ← mul_assoc, signalProb_mul_posterior hp,
      signalProb_mul_one_sub_posterior hp]
  simp only [h, Fintype.sum_bool, stateProb]
  ring

/-- **Expectations of functions of the posterior.** For `p ∈ [0, 1]`,
`∑_ω ℙ(ω) ∑ₛ π(s | ω) f(μₛ) = value p π f`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 4.1, Theorem 1 (the
double expectation `𝔼_{ι, ι_S}[e*]`). -/
theorem sum_stateProb_mul_sum_eq_value (hp : p ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∑ ω, stateProb p ω * ∑ s, π.prob s ω * f (posterior p π s) = value p π f := by
  rw [sum_stateProb_mul_sum hp (fun s _ => f (posterior p π s)), value]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Value of an uninformative policy.** A policy that discloses nothing has value `O(p)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (under no disclosure
the posterior equals the prior). -/
theorem value_of_isUninformative (h : π.IsUninformative) (O : ℝ → ℝ) :
    value p π O = O p := by
  have hs : ∀ s, signalProb p π s * O (posterior p π s) = signalProb p π s * O p := by
    intro s
    rcases eq_or_ne (signalProb p π s) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · congr 2
      rw [posterior]
      have hsp : signalProb p π s = π.prob s true := by
        have hu : π.stayTrue + π.stayFalse = 1 := h
        have hf : π.prob s false = π.prob s true := by
          cases s <;> simp only [Policy.prob] <;> linarith
        simp only [signalProb, Fintype.sum_bool, stateProb, hf]
        ring
      rw [hsp] at h0 ⊢
      field_simp
  rw [value, Finset.sum_congr rfl fun s _ => hs s, ← Finset.sum_mul, sum_signalProb, one_mul]

/-- **Value of full disclosure.** Full disclosure has value `p O(1) + (1 - p) O(0)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (full disclosure
reveals the state). -/
theorem value_fullDisclosure (p : ℝ) (O : ℝ → ℝ) :
    value p Policy.fullDisclosure O = p * O 1 + (1 - p) * O 0 := by
  rw [value, Fintype.sum_bool, signalProb_true, signalProb_false]
  simp only [posterior, signalProb_true, signalProb_false, Policy.fullDisclosure, Policy.prob]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [show p * 1 + (1 - p) * (1 - 1) = p by ring, show p * (1 - 1) + (1 - p) * 1 = 1 - p by ring,
      show p * 1 / p = 1 from by field_simp, show p * (1 - 1) / (1 - p) = 0 by simp]

/-- **No disclosure is optimal for a concave objective.** If `O` is concave on `[0, 1]`, then for a
prior `p ∈ [0, 1]` every policy has value at most `O(p)`, the value of disclosing nothing.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011),
2590–2615; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (when the sender's
utility is concave in the receiver's belief, providing no information is optimal). -/
theorem value_le_of_concaveOn {O : ℝ → ℝ} (hO : ConcaveOn ℝ (Icc 0 1) O)
    (hp : p ∈ Icc (0 : ℝ) 1) (π : Policy) : value p π O ≤ O p := by
  have := hO.le_map_sum (t := Finset.univ) (w := signalProb p π) (p := posterior p π)
    (fun s _ => signalProb_nonneg hp s) (sum_signalProb p π) (fun s _ => posterior_mem_Icc hp s)
  have h2 : ∑ s, signalProb p π s * O (posterior p π s) ≤ O p := by
    simpa only [smul_eq_mul, sum_signalProb_mul_posterior hp] using this
  exact h2

/-- **Full disclosure is optimal for a convex objective.** If `O` is convex on `[0, 1]`, then for a
prior `p ∈ [0, 1]` every policy has value at most `p O(1) + (1 - p) O(0)`, the value of full
disclosure.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011),
2590–2615; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (when the sender's
utility is convex in the receiver's belief, giving full information is optimal). -/
theorem value_le_of_convexOn {O : ℝ → ℝ} (hO : ConvexOn ℝ (Icc 0 1) O)
    (hp : p ∈ Icc (0 : ℝ) 1) (π : Policy) :
    value p π O ≤ value p Policy.fullDisclosure O := by
  rw [value_fullDisclosure]
  have hpt : ∀ s, O (posterior p π s) ≤
      posterior p π s * O 1 + (1 - posterior p π s) * O 0 := by
    intro s
    have hm := posterior_mem_Icc (π := π) hp s
    have := hO.2 (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) hm.1
      (show (0 : ℝ) ≤ 1 - posterior p π s by linarith [hm.2]) (by ring)
    simpa only [smul_eq_mul, mul_one, mul_zero, add_zero] using this
  calc value p π O ≤ ∑ s, signalProb p π s *
        (posterior p π s * O 1 + (1 - posterior p π s) * O 0) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (signalProb_nonneg hp s)
    _ = (∑ s, signalProb p π s * posterior p π s) * O 1 +
        (∑ s, signalProb p π s * (1 - posterior p π s)) * O 0 := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = p * O 1 + (1 - p) * O 0 := by
        rw [sum_signalProb_mul_posterior hp]
        simp only [mul_one_sub, Finset.sum_sub_distrib, sum_signalProb,
          sum_signalProb_mul_posterior hp]

/-- A two-point split of the prior is dominated by a split with one posterior at `0`, for an
objective that is convex on `[0, m]` and concave on `[m, 1]`. -/
private lemma split_le_of_le {O : ℝ → ℝ} {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hcvx : ConvexOn ℝ (Icc 0 m) O) (hccv : ConcaveOn ℝ (Icc m 1) O) {a b w : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∃ t ∈ Icc (w * a + (1 - w) * b) 1, w * O a + (1 - w) * O b ≤
      (w * a + (1 - w) * b) / t * O t + (1 - (w * a + (1 - w) * b) / t) * O 0 := by
  set q := w * a + (1 - w) * b with hq
  have hqa : a ≤ q := by nlinarith [hw.1, hw.2]
  have hqb : q ≤ b := by nlinarith [hw.1, hw.2]
  rcases eq_or_lt_of_le (show 0 ≤ q by linarith [ha.1]) with hq0 | hqpos
  · -- `q = 0`: every posterior with positive weight is `0`.
    refine ⟨0, ⟨hq0.ge, zero_le_one⟩, ?_⟩
    rw [← hq0, div_zero, zero_mul, sub_zero, one_mul, zero_add]
    have ha0 : a = 0 := le_antisymm (hq0 ▸ hqa) ha.1
    subst ha0
    rcases eq_or_lt_of_le hw.2 with hw1 | hw1
    · subst hw1
      ring_nf
      exact le_rfl
    · have hb0 : b = 0 := by
        have : (1 - w) * b = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      subst hb0
      ring_nf
      exact le_rfl
  rcases le_or_gt b m with hbm | hmb
  · -- both posteriors in the convex region
    have hb0 : 0 < b := lt_of_lt_of_le hqpos hqb
    refine ⟨b, ⟨hqb, hb.2⟩, ?_⟩
    have hconv := hcvx.2 (left_mem_Icc.2 (hm.1)) (show b ∈ Icc 0 m from ⟨hb.1, hbm⟩)
      (show 0 ≤ 1 - a / b by rw [sub_nonneg]; exact div_le_one_of_le₀ hab hb.1)
      (div_nonneg ha.1 hb.1) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    rw [div_mul_cancel₀ a hb0.ne'] at hconv
    have hqb' : q / b = w * (a / b) + (1 - w) := by
      rw [hq]
      field_simp
    rw [hqb']
    nlinarith [mul_le_mul_of_nonneg_left hconv hw.1]
  rcases le_or_gt m a with hma | ham
  · -- both posteriors in the concave region
    refine ⟨q, ⟨le_rfl, hqb.trans hb.2⟩, ?_⟩
    have hccv' := hccv.2 (show a ∈ Icc m 1 from ⟨hma, ha.2⟩)
      (show b ∈ Icc m 1 from ⟨hma.trans hab, hb.2⟩) hw.1
      (show (0 : ℝ) ≤ 1 - w by linarith [hw.2]) (by ring)
    simp only [smul_eq_mul] at hccv'
    rw [div_self hqpos.ne', one_mul, sub_self, zero_mul, add_zero]
    exact hccv'
  · -- `a < m < b`
    have hm0 : 0 < m := lt_of_le_of_lt ha.1 ham
    set α := w * (a / m) with hα
    set β := 1 - w with hβ
    have hα0 : 0 ≤ α := mul_nonneg hw.1 (div_nonneg ha.1 hm0.le)
    have hβ0 : 0 ≤ β := by linarith [hw.2]
    have hs_eq : α * m + β * b = q := by
      have hwa : w * (a / m) * m = w * a := by field_simp
      rw [hq, hα, hwa]
    have hspos : 0 < α + β := by
      by_contra hcon
      push Not at hcon
      have hα' : α = 0 := by linarith
      have hβ' : β = 0 := by linarith
      have : q = 0 := by rw [← hs_eq, hα', hβ']; ring
      linarith
    set t := q / (α + β) with ht
    have htq : q / t = α + β := by
      rw [ht]
      field_simp
    have hconv := hcvx.2 (left_mem_Icc.2 hm.1) (right_mem_Icc.2 hm.1)
      (show 0 ≤ 1 - a / m by rw [sub_nonneg]; exact div_le_one_of_le₀ ham.le hm0.le)
      (div_nonneg ha.1 hm0.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    rw [div_mul_cancel₀ a hm0.ne'] at hconv
    have hccv' := hccv.2 (left_mem_Icc.2 hm.2) (show b ∈ Icc m 1 from ⟨hmb.le, hb.2⟩)
      (div_nonneg hα0 hspos.le) (div_nonneg hβ0 hspos.le) (by field_simp)
    simp only [smul_eq_mul] at hccv'
    have htdef : α / (α + β) * m + β / (α + β) * b = t := by
      rw [ht, ← hs_eq]
      field_simp
    rw [htdef] at hccv'
    have hs1 : α + β ≤ 1 := by
      have : a / m ≤ 1 := div_le_one_of_le₀ ham.le hm0.le
      nlinarith [hw.1]
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · rw [ht, le_div_iff₀ hspos]
      nlinarith
    · rw [ht, div_le_one hspos, ← hs_eq]
      nlinarith [hm.2, hb.2]
    · rw [htq]
      have key : α * O m + β * O b ≤ (α + β) * O t := by
        have := mul_le_mul_of_nonneg_left hccv' hspos.le
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hspos.ne',
          mul_div_cancel₀ _ hspos.ne'] at this
        exact this
      have hw' : w * O a ≤ (w - α) * O 0 + α * O m := by
        have := mul_le_mul_of_nonneg_left hconv hw.1
        rw [hα]
        nlinarith
      rw [hβ] at key
      nlinarith

/-- A two-point split of the prior, in either order. -/
private lemma split_le {O : ℝ → ℝ} {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hcvx : ConvexOn ℝ (Icc 0 m) O) (hccv : ConcaveOn ℝ (Icc m 1) O) {a b w : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (w * a + (1 - w) * b) 1, w * O a + (1 - w) * O b ≤
      (w * a + (1 - w) * b) / t * O t + (1 - (w * a + (1 - w) * b) / t) * O 0 := by
  rcases le_total a b with hab | hba
  · exact split_le_of_le hm hcvx hccv ha hb hw hab
  · obtain ⟨t, ht, hle⟩ := split_le_of_le hm hcvx hccv hb ha
      (show 1 - w ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hw.2], by linarith [hw.1]⟩) hba
    have hq : (1 - w) * b + (1 - (1 - w)) * a = w * a + (1 - w) * b := by ring
    rw [hq] at ht hle
    refine ⟨t, ht, ?_⟩
    linarith [hle]

/-- The exaggerating policy `(1, q)`, with `q` clamped to `[0, 1]`. -/
private noncomputable def exag (q : ℝ) : Policy :=
  ⟨1, max 0 (min q 1), ⟨zero_le_one, le_rfl⟩,
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩

private lemma value_exag {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (O : ℝ → ℝ) :
    value p (exag q) O = (p + (1 - p) * (1 - q)) * O (p / (p + (1 - p) * (1 - q))) +
      (1 - p) * q * O 0 := by
  have hc : max 0 (min q 1) = q := by rw [min_eq_left hq.2, max_eq_right hq.1]
  rw [value, Fintype.sum_bool, signalProb_true, signalProb_false]
  simp only [posterior, signalProb_true, signalProb_false, exag, Policy.prob, hc]
  ring_nf

/-- The exaggerating policy with posterior `t` after the signal `true` realizes the split of the
prior into `0` and `t`. -/
private lemma exists_value_exag (hp : p ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p) {t : ℝ}
    (ht : t ∈ Icc p 1) (O : ℝ → ℝ) :
    ∃ q ∈ Icc (0 : ℝ) 1, value p (exag q) O = p / t * O t + (1 - p / t) * O 0 := by
  have ht0 : 0 < t := lt_of_lt_of_le hp0 ht.1
  rcases eq_or_lt_of_le hp.2 with hp1 | hp1
  · subst hp1
    have ht1 : t = 1 := le_antisymm ht.2 ht.1
    subst ht1
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [value_exag ⟨le_rfl, zero_le_one⟩]
    norm_num
  · refine ⟨(t - p) / (t * (1 - p)), ⟨div_nonneg (by linarith [ht.1])
      (mul_nonneg ht0.le (by linarith)), ?_⟩, ?_⟩
    · rw [div_le_one (mul_pos ht0 (by linarith))]
      nlinarith [ht.2]
    · rw [value_exag ⟨div_nonneg (by linarith [ht.1]) (mul_nonneg ht0.le (by linarith)), by
        rw [div_le_one (mul_pos ht0 (by linarith))]; nlinarith [ht.2]⟩]
      have h1 : p + (1 - p) * (1 - (t - p) / (t * (1 - p))) = p / t := by
        field_simp
        ring
      rw [h1, div_div_cancel₀ hp0.ne']
      have h2 : (1 - p) * ((t - p) / (t * (1 - p))) = 1 - p / t := by
        field_simp
      rw [h2]

/-- **Exaggeration is optimal for a convex–concave objective.** If `O` is continuous on `[0, 1]`,
convex on `[0, m]` and concave on `[m, 1]`, then for a prior `p ∈ [0, 1]` some exaggerating policy
(state `true` always announced) has the largest value among all policies.

The proof shows that every policy is dominated by a split of the prior into the posteriors `0`
and some `t ≥ p`, which an exaggerating policy realizes, and maximizes over these.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011),
2590–2615 (concavification); S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 3 and
its proof in Appendix A.4 (when the objective is first strictly convex and then strictly concave in
the belief, the optimal policy generates the posterior `0`, so `π(ι_S = h | ι = h) = 1`). -/
theorem exists_isExaggeration_forall_value_le {O : ℝ → ℝ} (hO : ContinuousOn O (Icc 0 1))
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hcvx : ConvexOn ℝ (Icc 0 m) O)
    (hccv : ConcaveOn ℝ (Icc m 1) O) (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ π : Policy, π.IsExaggeration ∧ ∀ π' : Policy, value p π' O ≤ value p π O := by
  -- every policy is dominated by a split into `0` and some `t ∈ [p, 1]`
  have hdom : ∀ π' : Policy, ∃ t ∈ Icc p 1, value p π' O ≤ p / t * O t + (1 - p / t) * O 0 := by
    intro π'
    have hsplit := split_le hm hcvx hccv (posterior_mem_Icc (π := π') hp false)
      (posterior_mem_Icc (π := π') hp true)
      ⟨signalProb_nonneg hp false, by
        have := sum_signalProb p π'
        rw [Fintype.sum_bool] at this
        linarith [signalProb_nonneg (π := π') hp true]⟩
    have hsum : signalProb p π' true = 1 - signalProb p π' false := by
      have := sum_signalProb p π'
      rw [Fintype.sum_bool] at this
      linarith
    have hmean : signalProb p π' false * posterior p π' false +
        (1 - signalProb p π' false) * posterior p π' true = p := by
      have := sum_signalProb_mul_posterior (π := π') hp
      rw [Fintype.sum_bool, hsum] at this
      linarith
    rw [hmean] at hsplit
    obtain ⟨t, ht, hle⟩ := hsplit
    refine ⟨t, ht, ?_⟩
    rw [value, Fintype.sum_bool, hsum]
    linarith
  rcases eq_or_lt_of_le hp.1 with hp0 | hp0
  · -- `p = 0`: every policy has value `O 0`
    subst hp0
    refine ⟨exag 0, rfl, fun π' => ?_⟩
    obtain ⟨t, -, hle⟩ := hdom π'
    rw [value_exag ⟨le_rfl, zero_le_one⟩]
    simpa using hle
  · -- `p > 0`: maximize over the exaggerating policies
    have hcont : ContinuousOn (fun q => value p (exag q) O) (Icc 0 1) := by
      have heq : EqOn (fun q => value p (exag q) O) (fun q => (p + (1 - p) * (1 - q)) *
          O (p / (p + (1 - p) * (1 - q))) + (1 - p) * q * O 0) (Icc 0 1) :=
        fun q hq => value_exag hq O
      refine ContinuousOn.congr ?_ heq
      have hden : ∀ q ∈ Icc (0 : ℝ) 1, p ≤ p + (1 - p) * (1 - q) := fun q hq => by
        nlinarith [hq.2, hp.2]
      refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
      refine hO.comp (ContinuousOn.div continuousOn_const (by fun_prop)
        fun q hq => (lt_of_lt_of_le hp0 (hden q hq)).ne') fun q hq => ?_
      exact ⟨div_nonneg hp.1 (hp.1.trans (hden q hq)),
        div_le_one_of_le₀ (hden q hq) (hp.1.trans (hden q hq))⟩
    obtain ⟨q₀, hq₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
    refine ⟨exag q₀, rfl, fun π' => ?_⟩
    obtain ⟨t, ht, hle⟩ := hdom π'
    obtain ⟨q, hq, hval⟩ := exists_value_exag hp hp0 ht O
    have := hmax hq
    simp only [mem_ofPred_eq] at this
    linarith

/-- **Relabelling states and signals.** Exchanging the names of the states and of the signals,
with the prior `1 - p` and the objective `μ ↦ O (1 - μ)`, leaves the value unchanged:
`value (1 - p) π.swap (O ∘ (1 - ·)) = value p π O`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), compare Proposition 1 and its proof
in Appendix A.4, which relabel only the signals, taking the policy `(a, b)` to `(1 - a, 1 - b)`;
here the states are relabelled as well. -/
theorem value_swap (π : Policy) (O : ℝ → ℝ) :
    value (1 - p) π.swap (fun μ => O (1 - μ)) = value p π O := by
  have hs : ∀ s, signalProb (1 - p) π.swap s = signalProb p π (!s) := by
    intro s
    cases s <;> simp [signalProb_true, signalProb_false, Policy.swap] <;> ring
  have hpost : ∀ s, signalProb p π (!s) ≠ 0 →
      1 - posterior (1 - p) π.swap s = posterior p π (!s) := by
    intro s h
    have h' := h
    rw [← hs s] at h'
    rw [posterior, posterior, hs s]
    field_simp
    cases s <;> simp only [Bool.not_true, Bool.not_false, signalProb_true, signalProb_false,
      Policy.swap, Policy.prob] <;> ring
  rw [value, value, Fintype.sum_bool, Fintype.sum_bool]
  have hterm : ∀ s, signalProb (1 - p) π.swap s * O (1 - posterior (1 - p) π.swap s) =
      signalProb p π (!s) * O (posterior p π (!s)) := by
    intro s
    rw [hs s]
    rcases eq_or_ne (signalProb p π (!s)) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · rw [hpost s h0]
  rw [hterm true, hterm false]
  simp only [Bool.not_true, Bool.not_false]
  ring

private lemma convexOn_reflect {O : ℝ → ℝ} {a b : ℝ} (h : ConcaveOn ℝ (Icc a b) O) :
    ConvexOn ℝ (Icc (1 - b) (1 - a)) (fun μ => -O (1 - μ)) := by
  refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst => ?_⟩
  have hx' : 1 - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have key := h.2 hx' hy' hs ht hst
  simp only [smul_eq_mul] at key ⊢
  have e : 1 - (s * x + t * y) = s * (1 - x) + t * (1 - y) := by linear_combination -hst
  rw [e]
  linarith

/-- **Downplaying is optimal for a concave–convex objective.** If `O` is continuous on `[0, 1]`,
concave on `[0, m]` and convex on `[m, 1]`, then for a prior `p ∈ [0, 1]` some downplaying policy
(state `false` always announced) has the largest value among all policies.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011),
2590–2615 (concavification); S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 3 and
its proof in Appendix A.4 (when the objective is first strictly concave and then strictly convex in
the belief, the optimal policy generates the posterior `1`, so `π(ι_S = l | ι = l) = 1`). -/
theorem exists_isDownplay_forall_value_le {O : ℝ → ℝ} (hO : ContinuousOn O (Icc 0 1))
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hccv : ConcaveOn ℝ (Icc 0 m) O)
    (hcvx : ConvexOn ℝ (Icc m 1) O) (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ π : Policy, π.IsDownplay ∧ ∀ π' : Policy, value p π' O ≤ value p π O := by
  set O' : ℝ → ℝ := fun μ => O (1 - μ) with hO'
  have hp' : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hm' : 1 - m ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hcvx' : ConvexOn ℝ (Icc 0 (1 - m)) O' := by
    have := (convexOn_reflect hcvx.neg)
    simp only [sub_self, neg_neg, Pi.neg_apply] at this
    exact this
  have hccv' : ConcaveOn ℝ (Icc (1 - m) 1) O' := by
    have h3 := (convexOn_reflect hccv).neg
    have h4 : (-fun μ => -O (1 - μ)) = O' := by
      funext μ
      simp [hO']
    rw [sub_zero, h4] at h3
    exact h3
  have hO'c : ContinuousOn O' (Icc 0 1) := by
    refine hO.comp (by fun_prop) fun μ hμ => ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  obtain ⟨π, hπ, hmax⟩ := exists_isExaggeration_forall_value_le hO'c hm' hcvx' hccv' hp'
  refine ⟨π.swap, hπ, fun π' => ?_⟩
  have h1 := value_swap (p := p) π' O
  have h2 := value_swap (p := p) π.swap O
  have hss : π.swap.swap = π := rfl
  rw [hss] at h2
  rw [← h1, ← h2]
  exact hmax π'.swap

end MathlibExt.GameTheory.BinaryPersuasion
