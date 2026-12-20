/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNRegeneration
import MathlibExt.Probability.MarkovChain.DriftMaximumPrinciple

/-!
# Absorption of stochastic reaction networks: a Foster–Lyapunov criterion

A stochastic reaction network `M` (`StochasticCRNNonExplosion.StochasticCRN`) reaches a state
`o` almost surely from every initial state when there is a level `L : ℕ^S → ℕ` with finite
sublevel sets such that

* at every state other than `o`, some reaction of positive propensity lowers the level, and
* at every state of level at least `m`, the level does not grow in mean: `M.generator L ≤ 0`.

When `o` is absorbing, the path of the chain then almost surely reaches `o` at a finite time and
stays there.

## Main results

* `hitProb_eq_one_of_drift`: under these conditions, the jump chain reaches `o` with probability
  one from every initial state (`StochasticCRNRegeneration.hitProb`).
* `ae_exists_forall_path_eq`: if the jump chain started at `x₀` reaches an absorbing state with
  probability one, the path started at `x₀` is almost surely that state from some time on.

## Proof outline

The hitting probabilities `h` of `o` satisfy the first-step equations off `o`
(`StochasticCRNRegeneration.hitProb_eq`): with the weights `λ_r(x) / λ(x)` of the reactions `r`,
`g = 1 - h` is bounded above by `1`, vanishes at `o` and is harmonic off `o`, and the drift
condition says that the level does not grow in mean. The maximum principle
`ProbabilityTheory.le_zero_of_le_average_of_drift` then gives `g ≤ 0`, that is `h = 1`. For the
path: once the jump chain is at an absorbing state it stays there, since the jump kernel there is
the point mass and the steps follow its support (`JumpHold.ae_step_mem_support`); the holding
times there are the unit-rate clocks, whose sums tend to `∞`, so the jump times do too.

## References

* F. G. Foster, *On the stochastic matrices associated with certain queuing processes*, Ann.
  Math. Statist. 24 (1953), 355–360 (drift criteria).
* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.3 (hitting
  probabilities) and §2.6 (jump chain and holding times).
-/

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace Domains.Biology.Dynamics.StochasticCRNAbsorption

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration


variable {S ρ : Type*} [Finite S] [Fintype ρ]

omit [Finite S] in
open scoped Classical in
-- The `M.jumpPMF x`-average of `h` at a state with positive total propensity, as a finite sum
-- over the reactions.
private theorem tsum_jumpPMF_mul (M : StochasticCRN S ρ) {x : S → ℕ} (hx : M.totalRate x ≠ 0)
    (h : (S → ℕ) → ℝ≥0∞) :
    ∑' y, M.jumpPMF x y * h y =
      ∑ r, ENNReal.ofReal (M.propensity r x / M.totalRate x) * h (M.jump r x) := by
  rw [StochasticCRN.jumpPMF, dite_eq_right hx]
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tsum_eq_single (M.jump r x) fun y hy => by simp [hy]]
  simp [StochasticCRN.reactionPMF]

/-- **Foster–Lyapunov criterion for absorption in a stochastic reaction network.** Let `o` be a
state of a stochastic reaction network `M` with finitely many species and reactions, and let
`L : ℕ^S → ℕ` be a level with finite sublevel sets such that at every state `x ≠ o` some reaction
of positive propensity lowers `L`, and `M.generator L x ≤ 0` at every state `x` with `m ≤ L x`.
Then from every state `x` the jump chain of `M` reaches `o` with probability one:
`hitProb M.jumpPMF o x = 1`.

Source: derived here, from the maximum principle
`ProbabilityTheory.le_zero_of_le_average_of_drift` applied to one minus the hitting
probabilities, which solve the first-step equations (J. R. Norris, *Markov Chains*, 1997, §1.3); a
drift condition in the manner of F. G. Foster, Ann. Math. Statist. 24 (1953), 355–360. -/
theorem hitProb_eq_one_of_drift (M : StochasticCRN S ρ) {o : S → ℕ} (L : (S → ℕ) → ℕ)
    (hL : ∀ n, {x | L x ≤ n}.Finite)
    (hdown : ∀ x, x ≠ o → ∃ r, 0 < M.propensity r x ∧ L (M.jump r x) < L x) {m : ℕ}
    (hdrift : ∀ x, m ≤ L x → M.generator (fun y => (L y : ℝ)) x ≤ 0) (x : S → ℕ) :
    hitProb M.jumpPMF o x = 1 := by
  set h : (S → ℕ) → ℝ≥0∞ := fun y => hitProb M.jumpPMF o y with hhdef
  have hle : ∀ y, h y ≤ 1 := fun y => prob_le_one
  have hne : ∀ y, h y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (hle y)
  have ho : h o = 1 := by
    simp only [hhdef, hitProb]
    have : {ω : ℕ → ((S → ℕ) → S → ℕ) × ℝ | ∃ n, ctmcJumpChain o ω n = o} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ⟨0, rfl⟩
    rw [this, measure_univ]
  have hT : ∀ y, y ≠ o → 0 < M.totalRate y := fun y hy => by
    obtain ⟨r, hr, -⟩ := hdown y hy
    exact lt_of_lt_of_le hr (Finset.single_le_sum (f := fun r => M.propensity r y)
      (fun r _ => M.propensity_nonneg r y) (Finset.mem_univ r))
  set wt : (S → ℕ) → ρ → ℝ := fun y r => M.propensity r y / M.totalRate y with hwt
  have hw0 : ∀ y r, 0 ≤ wt y r := fun y r =>
    div_nonneg (M.propensity_nonneg r y) (M.totalRate_nonneg y)
  have hw1 : ∀ y, y ≠ o → ∑ r, wt y r = 1 := fun y hy => by
    simp only [hwt, ← Finset.sum_div]
    exact div_self (hT y hy).ne'
  -- the real hitting probabilities are harmonic off `o`
  have hharm : ∀ y, y ≠ o → (h y).toReal = ∑ r, wt y r * (h (M.jump r y)).toReal := fun y hy => by
    have h1 := hitProb_eq M.jumpPMF hy
    rw [tsum_jumpPMF_mul M (hT y hy).ne'] at h1
    change h y = _ at h1
    rw [h1, ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hne _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 y r)]
  set g : (S → ℕ) → ℝ := fun y => 1 - (h y).toReal with hgdef
  have hg := le_zero_of_le_average_of_drift (next := fun y r => M.jump r y) (w := wt) hw0 hw1 hL
    (fun y hy => by
      obtain ⟨r, hr, hLr⟩ := hdown y hy
      exact ⟨r, div_pos hr (hT y hy), hLr⟩)
    (m := m) (fun y hy hmy => by
      have hd := hdrift y hmy
      simp only [StochasticCRN.generator, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hd
      simp only [hwt, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [div_le_iff₀ (hT y hy)]
      unfold StochasticCRN.totalRate
      linarith)
    (g := g) (B := 1) (fun y => by simp only [hgdef]; linarith [ENNReal.toReal_nonneg (a := h y)])
    (by simp only [hgdef, ho, ENNReal.toReal_one, sub_self, le_refl])
    (fun y hy => by
      simp only [hgdef, hharm y hy, mul_sub, Finset.sum_sub_distrib, mul_one, hw1 y hy, le_refl])
    x
  have h1 : 1 ≤ (h x).toReal := by simp only [hgdef] at hg; linarith
  have h2 : (h x).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hle x)
    rwa [ENNReal.toReal_one] at this
  change h x = 1
  rw [← ENNReal.ofReal_toReal (hne x), le_antisymm h2 h1, ENNReal.ofReal_one]

/-- **An absorbing state reached almost surely traps the path.** If `o` is an absorbing state of
a stochastic reaction network `M` (total propensity `0`) and the jump chain started at `x₀`
reaches `o` with probability one, then almost surely the path of `M` started at `x₀` equals `o`
at every time from some finite time on.

Source: derived here, from the jump–hold construction of the chain (J. R. Norris, *Markov
Chains*, 1997, §2.6). -/
theorem ae_exists_forall_path_eq (M : StochasticCRN S ρ) {o x₀ : S → ℕ}
    (ho : M.totalRate o = 0) (h : hitProb M.jumpPMF o x₀ = 1) :
    ∀ᵐ ω ∂M.inputMeasure, ∃ t₀, ∀ t, t₀ ≤ t → M.path x₀ ω t = o := by
  have hhit : ∀ᵐ ω ∂M.inputMeasure, ∃ n, ctmcJumpChain x₀ ω n = o := by
    rw [ae_iff_measure_eq (measurableSet_hit o x₀).nullMeasurableSet, measure_univ]
    exact h
  have hjo : M.jumpPMF o = PMF.pure o := by simp [StochasticCRN.jumpPMF, ho]
  have habs : ∀ᵐ ω ∂M.inputMeasure, ∀ k, (ω k).1 o = o := by
    filter_upwards [JumpHold.ae_step_mem_support M.jumpPMF] with ω hω k
    simpa [hjo] using hω k o
  filter_upwards [hhit, habs, JumpHold.ae_clock_nonneg M.jumpPMF,
    JumpHold.ae_tendsto_sum_clock M.jumpPMF] with ω hn hω hE hsum
  obtain ⟨n, hn⟩ := hn
  have hstay : ∀ k, n ≤ k → ctmcJumpChain x₀ ω k = o := by
    intro k hk
    induction k with
    | zero => obtain rfl : n = 0 := by omega
              exact hn
    | succ k ih =>
      rcases Nat.lt_or_ge k n with hkn | hkn
      · obtain rfl : n = k + 1 := by omega
        exact hn
      · change (ω k).1 (ctmcJumpChain x₀ ω k) = o
        rw [ih hkn, hω k]
  have hq : ∀ y, 0 < M.holdRate y := M.holdRate_pos
  have hqo : M.holdRate o = 1 := by simp [StochasticCRN.holdRate, ho]
  have hTlow : ∀ k, ∑ j ∈ range k, (ω j).2 - ∑ j ∈ range n, (ω j).2 ≤
      JumpHold.jumpTime M.holdRate x₀ ω k := fun k => by
    have hle : ∑ j ∈ range k, (ω j).2 ≤
        ∑ j ∈ range k, (if j < n then (ω j).2 else 0) + JumpHold.jumpTime M.holdRate x₀ ω k := by
      rw [JumpHold.jumpTime, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [JumpHold.holdingTime]
      split_ifs with hj
      · have := div_nonneg (hE j) (hq (ctmcJumpChain x₀ ω j)).le
        linarith
      · rw [hstay j (by omega), hqo, div_one, zero_add]
    have hle2 : ∑ j ∈ range k, (if j < n then (ω j).2 else 0) ≤ ∑ j ∈ range n, (ω j).2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hE j
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact hj.2
    linarith
  have hT : Tendsto (JumpHold.jumpTime M.holdRate x₀ ω) atTop atTop :=
    tendsto_atTop_mono hTlow (by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-∑ j ∈ range n, (ω j).2) hsum)
  refine ⟨JumpHold.jumpTime M.holdRate x₀ ω n, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (JumpHold.jumpTime_nonneg hq hE x₀ n).trans ht
  obtain ⟨k, hk1, hk2⟩ := exists_jumpTime_le_lt hT ht0
  have hkn : n ≤ k := by
    by_contra hlt
    push Not at hlt
    have := jumpTime_mono (x := x₀) hq hE (Nat.succ_le_of_lt hlt)
    linarith
  rw [StochasticCRN.path, JumpHold.path_eq_ctmcJumpChain hq hE hk1 hk2, hstay k hkn]

end Domains.Biology.Dynamics.StochasticCRNAbsorption
