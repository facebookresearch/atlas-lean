/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.GibbsSampling
public import CSLibExt.MachineLearning.Sampling.SimulatedAnnealing
public import MathlibExt.GameTheory.PotentialGame

/-!
# Logit dynamics of a potential game

Players `i : ι` choose strategies in a common finite nonempty set `S`, player `i` pays
`cost i x` at the strategy profile `x : ι → S`, and `β` is a real number. The logit revision of
player `i` (`logitRevision`) redraws the strategy of player `i` with probability proportional to
`exp (-β * cost i (update x i t))`, as the Gibbs law `gibbs` of `t ↦ cost i (update x i t)` at
temperature `β⁻¹`.

`logitRevision_eq_gibbsStep_and_isExactPotential` relates these revisions to the Gibbs law
`gibbs Φ β⁻¹` on profiles, whose probabilities are proportional to `exp (-β * Φ x)`:

1. if `Φ` is an exact potential (`IsExactPotential`), each logit revision is the Gibbs update
   `gibbsStep` of the corresponding coordinate for `gibbs Φ β⁻¹`, so it is reversible with
   respect to this law and leaves it invariant;
2. conversely, for `β ≠ 0`, if every logit revision is reversible with respect to one law `π`,
   then `π` has full support, `x ↦ -log π(x) / β` is an exact potential and `π` is its Gibbs law
   at temperature `β⁻¹`.

So for `β ≠ 0` the logit revisions have a common reversible law exactly when the game is an exact
potential game. For `β = 0` every logit revision redraws its coordinate uniformly, and the uniform
law is reversible for every game.

## Implementation notes

The conditional law of a coordinate under a Gibbs law is the Gibbs law of the energy restricted to
that coordinate, and an exact potential differs from a player's cost along that player's
deviations by a constant, which a Gibbs law ignores. For the converse, detailed balance and the
positive logit probabilities carry positivity of `π` along single-coordinate moves, so `π` has full
support. The normalizer of the logit revision of player `i` depends only on the other players'
strategies, so detailed balance between `x` and `update x i s` compares `π` with
`exp (-β * cost i ·)` at the two profiles.

## References

* L. E. Blume, *The statistical mechanics of strategic interaction*, Games and Economic Behavior
  5 (1993) (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.GameTheory.LogitDynamics

open MeasureTheory ProbabilityTheory Function Cslib.MachineLearning.Sampling
  Cslib.MachineLearning.Sampling.SimulatedAnnealing MathlibExt.GameTheory.PotentialGame
open scoped ENNReal

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S]

/-- **Logit revision.** Let finitely many players $i \in \iota$ choose strategies in a finite
nonempty set $S$, let player $i$ pay $c_i(x)$ at the strategy profile $x \in S^\iota$, and let
$\beta$ be a real number. The logit revision of player $i$ at the profile $x$ is the probability
distribution of $x[i \mapsto s]$, the profile $x$ with the strategy of player $i$ replaced by
$s$, where $s \in S$ is drawn with probability
$e^{-\beta c_i(x[i \mapsto s])} / \sum_{t \in S} e^{-\beta c_i(x[i \mapsto t])}$.

Source: introduced here. Background: L. E. Blume, *The statistical mechanics of strategic
interaction*, Games and Economic Behavior 5 (1993) (not read; unverified). -/
noncomputable def logitRevision (cost : ι → (ι → S) → ℝ) (β : ℝ) (i : ι) (x : ι → S) :
    PMF (ι → S) :=
  (gibbs (fun t => cost i (update x i t)) β⁻¹).map (update x i)

-- A Gibbs law does not change when a constant is added to the energy.
private theorem gibbs_add_const {α : Type*} [Fintype α] [Nonempty α] (V : α → ℝ) (c T : ℝ) :
    gibbs (fun a => V a + c) T = gibbs V T := by
  ext x
  simp only [gibbs, PMF.ofFintype_apply]
  have h : (fun y => -(V y + c) / T) = fun y => -V y / T + -c / T := by
    funext y
    ring
  rw [h, Real.softmax_add_const]

omit [Fintype ι] [Fintype S] [Nonempty S] in
-- The law of `update x i s` when `s` has law `p`, at the profile `update x i s`.
private theorem map_update_apply (p : PMF S) (x : ι → S) (i : ι) (s : S) :
    p.map (update x i) (update x i s) = p s := by
  rw [PMF.map_apply, tsum_eq_single s]
  · simp
  · intro t ht
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (update_injective x i h).symm ht

-- The conditional law of a coordinate under a Gibbs law is the Gibbs law of the energy
-- restricted to that coordinate.
private theorem condLaw_gibbs (V : (ι → S) → ℝ) (T : ℝ) (i : ι) (x : ι → S) :
    condLaw (gibbs V T) (gibbs_ne_zero V T) i x = gibbs (fun t => V (update x i t)) T := by
  ext s
  have hZ := Real.sum_exp_pos (fun z => -V z / T)
  have hW := Real.sum_exp_pos (fun t => -V (update x i t) / T)
  simp only [condLaw, condNorm, gibbs, PMF.ofFintype_apply, Real.softmax]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity),
    ← ENNReal.ofReal_div_of_pos (by rw [← Finset.sum_div]; positivity), ← Finset.sum_div]
  congr 1
  field_simp

-- Under detailed balance in the sense of kernels, the pointwise detailed balance equations hold.
private theorem detailedBalance_of_isReversible {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {π : PMF α} {P : α → PMF α}
    (h : (pmfKernel P).IsReversible π.toMeasure) (x y : α) :
    π x * P x y = π y * P y x := by
  classical
  have hxy := h (measurableSet_singleton x) (measurableSet_singleton y)
  rw [lintegral_pmfKernel, lintegral_pmfKernel] at hxy
  simpa [Set.indicator_apply, ite_mul, mul_ite] using hxy

/-- **For $\beta \ne 0$, logit dynamics is reversible exactly for potential games.** Let finitely
many players $i \in \iota$ choose strategies in a finite nonempty set $S$, let player $i$ pay
$c_i(x)$ at the strategy profile $x \in S^\iota$, and let $\beta$ be a real number. For a real
function $V$ on profiles, let $\pi^V_\beta$ be the probability distribution on profiles with
$\pi^V_\beta(x) = e^{-\beta V(x)} / \sum_y e^{-\beta V(y)}$. Let $P_i$ be the logit revision of
player $i$: from the profile $x$ it moves to $x[i \mapsto s]$ with probability
$e^{-\beta c_i(x[i \mapsto s])} / \sum_{t \in S} e^{-\beta c_i(x[i \mapsto t])}$. Call $P_i$
reversible with respect to a probability distribution $\pi$ on profiles if
$\sum_{x \in A} \pi(x) P_i(x, B) = \sum_{x \in B} \pi(x) P_i(x, A)$ for all sets $A$ and $B$ of
profiles. Then:

1. if $\Phi$ is an exact potential of the game, that is
   $c_i(x[i \mapsto s]) - c_i(x) = \Phi(x[i \mapsto s]) - \Phi(x)$ for all $x$, $i$ and $s$, then
   for every player $i$: $P_i$ is the Gibbs update of coordinate $i$ for $\pi^\Phi_\beta$, which
   redraws $x_i$ from its conditional law under $\pi^\Phi_\beta$ given the other coordinates;
   $P_i$ is reversible with respect to $\pi^\Phi_\beta$; and $\pi^\Phi_\beta$ is invariant for
   $P_i$;
2. if $\beta \ne 0$ and $\pi$ is a probability distribution on profiles such that every $P_i$
   is reversible with respect to $\pi$, then $\pi(x) > 0$ for every $x$,
   $\Phi(x) = -\log \pi(x) / \beta$ is an exact potential of the game and $\pi = \pi^\Phi_\beta$.

Source: derived here. Background: L. E. Blume, *The statistical mechanics of strategic
interaction*, Games and Economic Behavior 5 (1993) (not read; unverified). -/
theorem logitRevision_eq_gibbsStep_and_isExactPotential [MeasurableSpace S]
    [MeasurableSingletonClass S] (cost : ι → (ι → S) → ℝ) (β : ℝ) :
    (∀ Φ : (ι → S) → ℝ, IsExactPotential cost Φ → ∀ i,
      logitRevision cost β i = gibbsStep (gibbs Φ β⁻¹) (gibbs_ne_zero Φ β⁻¹) i ∧
        (pmfKernel (logitRevision cost β i)).IsReversible (gibbs Φ β⁻¹).toMeasure ∧
        (pmfKernel (logitRevision cost β i)).Invariant (gibbs Φ β⁻¹).toMeasure) ∧
    (β ≠ 0 → ∀ π : PMF (ι → S),
      (∀ i, (pmfKernel (logitRevision cost β i)).IsReversible π.toMeasure) →
      (∀ x, π x ≠ 0) ∧ IsExactPotential cost (fun x => -Real.log (π x).toReal / β) ∧
        π = gibbs (fun x => -Real.log (π x).toReal / β) β⁻¹) := by
  refine ⟨fun Φ hΦ i => ?_, fun hβ π hrev => ?_⟩
  · have heq : logitRevision cost β i = gibbsStep (gibbs Φ β⁻¹) (gibbs_ne_zero Φ β⁻¹) i := by
      funext x
      have hshift : (fun t => Φ (update x i t)) =
          fun t => cost i (update x i t) + (Φ x - cost i x) := by
        funext t
        have := hΦ x i t
        linarith
      rw [logitRevision, gibbsStep, condLaw_gibbs, hshift, gibbs_add_const]
    rw [heq]
    exact ⟨rfl, isReversible_gibbsKernel _ _ i, invariant_gibbsKernel _ _ i⟩
  -- full support: positivity spreads along single-coordinate moves
  have hπ : ∀ x, π x ≠ 0 := by
    classical
    obtain ⟨x₀, hx₀⟩ := π.support_nonempty
    rw [PMF.mem_support_iff] at hx₀
    have hstep : ∀ (z : ι → S) (a : ι) (s : S), π z ≠ 0 → π (update z a s) ≠ 0 := by
      intro z a s hz h0
      have hdb := detailedBalance_of_isReversible (hrev a) z (update z a s)
      have h1 : logitRevision cost β a z (update z a s) ≠ 0 := by
        rw [logitRevision, map_update_apply]
        exact gibbs_ne_zero _ _ _
      rw [h0, zero_mul] at hdb
      exact mul_ne_zero hz h1 hdb
    intro y
    have key : ∀ T : Finset ι, π (fun j => if j ∈ T then y j else x₀ j) ≠ 0 := by
      intro T
      refine Finset.induction_on T (by simpa using hx₀) ?_
      intro a T _ ih
      have hu : (fun j => if j ∈ insert a T then y j else x₀ j) =
          update (fun j => if j ∈ T then y j else x₀ j) a (y a) := by
        funext j
        by_cases hj : j = a
        · subst hj
          simp
        · simp [hj]
      rw [hu]
      exact hstep _ _ _ ih
    simpa using key Finset.univ
  have hpos : ∀ x, 0 < (π x).toReal := fun x => ENNReal.toReal_pos (hπ x) (PMF.apply_ne_top π x)
  refine ⟨hπ, fun x i s => ?_, ?_⟩
  · -- detailed balance between `x` and `update x i s`
    change cost i (update x i s) - cost i x =
      -Real.log (π (update x i s)).toReal / β - -Real.log (π x).toReal / β
    have hdb := detailedBalance_of_isReversible (hrev i) x (update x i s)
    have hyx : update (update x i s) i (x i) = x := by rw [update_idem, update_eq_self]
    have hL : (fun t => cost i (update (update x i s) i t)) = fun t => cost i (update x i t) := by
      funext t
      rw [update_idem]
    have h1 : logitRevision cost β i x (update x i s) =
        gibbs (fun t => cost i (update x i t)) β⁻¹ s := by
      rw [logitRevision, map_update_apply]
    have h2 : logitRevision cost β i (update x i s) x =
        gibbs (fun t => cost i (update x i t)) β⁻¹ (x i) := by
      have h := map_update_apply (gibbs (fun t => cost i (update (update x i s) i t)) β⁻¹)
        (update x i s) i (x i)
      rw [hyx] at h
      rw [logitRevision, h, hL]
    rw [h1, h2] at hdb
    have hZ := Real.sum_exp_pos (fun t => -cost i (update x i t) / β⁻¹)
    simp only [gibbs, PMF.ofFintype_apply, Real.softmax, update_eq_self] at hdb
    have hr := congrArg ENNReal.toReal hdb
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), mul_div_assoc', mul_div_assoc',
      div_left_inj₀ hZ.ne'] at hr
    have hlog := congrArg Real.log hr
    rw [Real.log_mul (hpos x).ne' (Real.exp_pos _).ne', Real.log_mul (hpos _).ne'
      (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
    simp only [div_inv_eq_mul] at hlog
    have key : Real.log (π x).toReal - Real.log (π (update x i s)).toReal =
        β * (cost i (update x i s) - cost i x) := by
      linear_combination hlog
    rw [show -Real.log (π (update x i s)).toReal / β - -Real.log (π x).toReal / β =
        (Real.log (π x).toReal - Real.log (π (update x i s)).toReal) / β by ring, key,
      mul_div_cancel_left₀ _ hβ]
  · -- `π` is the Gibbs law of `-log π / β` at temperature `β⁻¹`
    have h1 := π.tsum_coe
    rw [tsum_fintype] at h1
    have hsum : ∑ z, (π z).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top π z), h1, ENNReal.toReal_one]
    ext x
    have hexp : ∀ z, Real.exp (-(-Real.log (π z).toReal / β) / β⁻¹) = (π z).toReal := by
      intro z
      rw [div_inv_eq_mul, neg_div, neg_neg, div_mul_cancel₀ _ hβ, Real.exp_log (hpos z)]
    simp only [gibbs, PMF.ofFintype_apply, Real.softmax, hexp, hsum, div_one,
      ENNReal.ofReal_toReal (PMF.apply_ne_top π x)]

end Cslib.GameTheory.LogitDynamics
