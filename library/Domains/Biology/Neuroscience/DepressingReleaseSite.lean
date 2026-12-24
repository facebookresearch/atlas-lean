/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.InformationTheory.FiniteStateChannel
public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.Probability.IIDRepeatProbability
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# One-step information at a synaptic release site

The state records the last releases, most recent first. The model allows arbitrary dependence
on that history, including constant release probabilities. We compute the mutual information
at a fixed state and the stationary probability of a release. The finite-block quantity is
defined separately from the mean of the one-step rates.

Model: ATLAS, *Information rate of a depressing synaptic release site*, Model and Corollary.
-/

namespace Domains.Biology.Neuroscience.DepressingReleaseSite

open InformationTheory ProbabilityTheory MeasureTheory Real

/-- A memory of $L+1$ binary outcomes, with the newest at index zero. In the integer state
number, position $i$ has weight $2^i$, so the newest outcome is the parity bit. -/
public abbrev State (L : ℕ) := Fin (L + 1) → Bool

/-- A release site with spike probability $α$ and history-dependent release probabilities
$p$ with a spike and $q$ without one. All three probabilities are strictly between zero and one.
The memory length is $L+1$. No monotonicity in the history is required. -/
public structure Site (L : ℕ) where
  /-- Probability of a spike on each independent input draw. -/
  α : ℝ
  /-- Synchronous release probability. -/
  p : State L → ℝ
  /-- Asynchronous release probability. -/
  q : State L → ℝ
  /-- Both input symbols occur. -/
  hα : α ∈ Set.Ioo (0 : ℝ) 1
  /-- Both outputs occur after a spike. -/
  hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1
  /-- Both outputs occur without a spike. -/
  hq : ∀ j, q j ∈ Set.Ioo (0 : ℝ) 1

namespace Site

variable {L : ℕ} (S : Site L)

private noncomputable def coin (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : PMF Bool :=
  (bernoulliMeasure true false ⟨r, hr.1.le, hr.2.le⟩).toPMF

private lemma coin_apply (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    (coin r hr b).toReal = if b then r else 1 - r := by
  cases b <;> simp [coin, Measure.toPMF_apply]

private noncomputable def response (j : State L) (x : Bool) : PMF Bool :=
  if x then coin (S.p j) (S.hp j) else coin (S.q j) (S.hq j)

/-- From initial history $s$, a spike selects the synchronous release law and silence the
asynchronous law at the current history. The output bit replaces the oldest bit, shifting the
other bits one place towards older positions. -/
public noncomputable def channel (s : State L) : FiniteStateChannel Bool Bool (State L) where
  initial := s
  step x j := (S.response j x).map fun y => (y, Fin.cons y (Fin.init j))

/-- The channel step at history $j$ puts the release bit at position zero of the new state
and drops the oldest outcome, regardless of the initial history $s$. -/
public theorem channel_step (s j : State L) (x : Bool) :
    (S.channel s).step x j =
      (bernoulliMeasure true false (if x then ⟨S.p j, (S.hp j).1.le, (S.hp j).2.le⟩
        else ⟨S.q j, (S.hq j).1.le, (S.hq j).2.le⟩)).toPMF.map
        fun y : Bool => (y, (Fin.cons y (Fin.init j) : State L)) := by
  cases x <;> rfl

/-- Mutual information in bits per time step for $n$ independent Bernoulli inputs of bias $α$
and the resulting release word, starting from history $s$. At $n=0$ the quotient is zero. -/
public noncomputable def blockRate (s : State L) (n : ℕ) : ℝ :=
  (S.channel s).blockMutualInformationFrom s ((coin S.α S.hα).iidTuple n) / n

/-- The block rate is the finite-state channel's block mutual information under the Bernoulli
product law divided by the block length, with value zero for the empty block. -/
public theorem blockRate_eq (s : State L) (n : ℕ) :
    S.blockRate s n = (S.channel s).blockMutualInformationFrom s
      ((bernoulliMeasure true false ⟨S.α, S.hα.1.le, S.hα.2.le⟩).toPMF.iidTuple n) / n := by
  simp only [blockRate, coin]

/-- Joint law of the spike and the release in one step from a fixed history $j$. -/
public noncomputable def joint (j : State L) : PMF (Bool × Bool) :=
  (coin S.α S.hα).bind fun x => ((S.channel j).step x j).map fun z => (x, z.1)

/-- At history $j$, the probability of a spike value $x$ and release value $y$ is the input
mass times the release or non-release probability in the row selected by $x$. -/
public theorem joint_apply (j : State L) (x y : Bool) :
    (S.joint j (x, y)).toReal = (if x then S.α else 1 - S.α) *
      (if y then (if x then S.p j else S.q j) else 1 - (if x then S.p j else S.q j)) := by
  cases x <;> cases y <;>
    simp [joint, channel, PMF.map_comp, Function.comp_def, response, coin_apply]

/-- The chance of a release at history $j$ under an independent spike of probability $α$ is
$(1-α)q(j)+αp(j)$. -/
public theorem release_probability (j : State L) :
    (((S.joint j).map Prod.snd) true).toReal = (1 - S.α) * S.q j + S.α * S.p j := by
  rw [PMF.toReal_map_snd_apply, Fintype.sum_bool, S.joint_apply, S.joint_apply]
  simp [add_comm]

/-- Mutual information in bits between one input and its release at a fixed history. -/
public noncomputable def stateRate (j : State L) : ℝ := finiteMutualInformation (S.joint j)

/-- The one-step rate at history $j$ is the entropy of the mixed release law minus the
input-weighted entropies of the two release laws. Binary entropy here uses natural logs;
division by $\log 2$ gives bits. -/
public theorem stateRate_eq (j : State L) :
    S.stateRate j = (binEntropy ((1 - S.α) * S.q j + S.α * S.p j) -
      (1 - S.α) * binEntropy (S.q j) - S.α * binEntropy (S.p j)) / log 2 := by
  have hx : (((S.joint j).map Prod.fst) true).toReal = S.α := by
    rw [PMF.toReal_map_fst_apply, Fintype.sum_bool, S.joint_apply, S.joint_apply]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [stateRate, finiteMutualInformation_eq, shannonEntropy_eq_binEntropy_div_log_two,
    shannonEntropy_eq_binEntropy_div_log_two, hx, S.release_probability]
  simp only [shannonEntropy, Fintype.sum_prod_type, Fintype.sum_bool, S.joint_apply,
    Bool.false_eq_true, ↓reduceIte, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- At block length one, the normalized block mutual information from $j$ agrees with the
one-step rate at $j$. -/
public theorem blockRate_one (j : State L) : S.blockRate j 1 = S.stateRate j := by
  let e := Equiv.funUnique (Fin 1) Bool
  let u := coin S.α S.hα
  let J := (S.channel j).jointFrom j (u.iidTuple 1)
  have hi : u.iidTuple 1 = u.map e.symm := by
    ext x
    rw [PMF.iidTuple_apply, Fin.prod_univ_one, PMF.map_apply]
    simp only [Equiv.eq_symm_apply, tsum_ite_eq']
    rfl
  have he : J.map (e.prodCongr e) = S.joint j := by
    dsimp only [J, FiniteStateChannel.jointFrom]
    rw [hi, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind u) (funext fun x => ?_)
    simp only [Function.comp_apply, FiniteStateChannel.outputFrom,
      FiniteStateChannel.blockFrom_succ, FiniteStateChannel.blockFrom_zero, PMF.pure_bind,
      PMF.map_comp]
    rfl
  change finiteMutualInformation J / (↑(1 : ℕ) : ℝ) = finiteMutualInformation (S.joint j)
  rw [Nat.cast_one, div_one, ← he, finiteMutualInformation_eq, finiteMutualInformation_eq,
    shannonEntropy_map_equiv, PMF.map_comp, PMF.map_comp]
  rw [show Prod.fst ∘ (e.prodCongr e) = e ∘ Prod.fst by rfl,
    show Prod.snd ∘ (e.prodCongr e) = e ∘ Prod.snd by rfl,
    shannonEntropy_map_equiv_comp, shannonEntropy_map_equiv_comp]

/-- The one-step rate is nonnegative at every history. -/
public theorem stateRate_nonneg (j : State L) : 0 ≤ S.stateRate j :=
  finiteMutualInformation_nonneg _

/-- The one-step rate vanishes exactly when a spike does not change the release probability
at the given history. -/
public theorem stateRate_eq_zero_iff (j : State L) : S.stateRate j = 0 ↔ S.p j = S.q j := by
  rw [S.stateRate_eq]
  constructor
  · intro h
    by_contra hne
    have hlt := strictConcave_binEntropy.2 (Set.Ioo_subset_Icc_self (S.hq j))
      (Set.Ioo_subset_Icc_self (S.hp j)) (Ne.symm hne) (sub_pos.mpr S.hα.2) S.hα.1
      (sub_add_cancel 1 S.α)
    simp only [smul_eq_mul] at hlt
    exact (div_pos (by linarith : 0 < binEntropy ((1 - S.α) * S.q j + S.α * S.p j) -
      (1 - S.α) * binEntropy (S.q j) - S.α * binEntropy (S.p j))
      (log_pos one_lt_two)).ne' h
  · intro heq
    rw [heq, show (1 - S.α) * S.q j + S.α * S.q j = S.q j by ring]
    ring

/-- A state law is stationary when drawing a fresh Bernoulli spike and taking one channel
step preserves that law after forgetting the output. -/
public def IsStationary (μ : PMF (State L)) : Prop :=
  (μ.bind fun j => (coin S.α S.hα).bind fun x => ((S.channel j).step x j).map Prod.snd) = μ

/-- Stationarity is equivalent to invariance under prepending the release bit from the
one-step joint law and discarding the oldest bit. -/
public theorem isStationary_iff (μ : PMF (State L)) :
    S.IsStationary μ ↔
      (μ.bind fun j => (S.joint j).map fun z => Fin.cons z.2 (Fin.init j)) = μ := by
  simp only [IsStationary, joint, channel, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- In stationarity the mass of histories whose newest bit is set equals the mean of the
conditional release probabilities. This is the mass of the odd integer states. -/
public theorem stationary_release (μ : PMF (State L)) (hμ : S.IsStationary μ) :
    ((μ.map fun j => j 0) true).toReal = μ.expect (fun j => (1 - S.α) * S.q j + S.α * S.p j) := by
  have h : (μ.map fun j => j 0) = μ.bind fun j => (S.joint j).map Prod.snd := by
    conv => lhs; rw [← (S.isStationary_iff μ).mp hμ]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [h, PMF.toReal_bind_apply_of_fintype, PMF.expect_eq_sum]
  simp only [S.release_probability]

/-- With one unit of energy per release, stationary mean energy use is strictly positive. -/
public theorem stationary_release_pos (μ : PMF (State L)) (hμ : S.IsStationary μ) :
    0 < ((μ.map fun j => j 0) true).toReal := by
  rw [S.stationary_release μ hμ, PMF.expect_eq_sum]
  have hpos (j : State L) : 0 < (1 - S.α) * S.q j + S.α * S.p j :=
    add_pos (mul_pos (sub_pos.mpr S.hα.2) (S.hq j).1) (mul_pos S.hα.1 (S.hp j).1)
  obtain ⟨j, hj⟩ := μ.support_nonempty
  exact Finset.sum_pos' (fun i _ => mul_nonneg ENNReal.toReal_nonneg (hpos i).le)
    ⟨j, Finset.mem_univ _, mul_pos (ENNReal.toReal_pos ((μ.mem_support_iff j).mp hj)
      (μ.apply_ne_top j)) (hpos j)⟩

/-- For constant release probabilities $p_0,q_0$, the mean one-step rate under any history
law is the binary asymmetric channel formula in bits. -/
public theorem meanRate_constant (μ : PMF (State L)) {p₀ q₀ : ℝ}
    (hp : ∀ j, S.p j = p₀) (hq : ∀ j, S.q j = q₀) :
    μ.expect S.stateRate = (binEntropy ((1 - S.α) * q₀ + S.α * p₀) -
      (1 - S.α) * binEntropy q₀ - S.α * binEntropy p₀) / log 2 := by
  conv => lhs; arg 2; ext j; rw [S.stateRate_eq, hp, hq]
  exact μ.expect_const _

/-- For a stationary law and constant synchronous and asynchronous release probabilities,
the mean one-step information divided by the mass of odd states equals the binary channel
information in bits divided by the unconditional probability of release. -/
public theorem meanRate_per_release_constant (μ : PMF (State L)) (hμ : S.IsStationary μ)
    {p₀ q₀ : ℝ} (hp : ∀ j, S.p j = p₀) (hq : ∀ j, S.q j = q₀) :
    μ.expect S.stateRate / ((μ.map fun j => j 0) true).toReal =
      ((binEntropy ((1 - S.α) * q₀ + S.α * p₀) - (1 - S.α) * binEntropy q₀ -
        S.α * binEntropy p₀) / log 2) / ((1 - S.α) * q₀ + S.α * p₀) := by
  rw [S.meanRate_constant μ hp hq, S.stationary_release μ hμ]
  simp only [hp, hq, PMF.expect_const]

end Site

end Domains.Biology.Neuroscience.DepressingReleaseSite
