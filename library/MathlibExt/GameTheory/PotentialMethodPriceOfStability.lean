/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.PriceOfAnarchy

@[expose] public section

/-! # The potential function method bounds the price of stability

In a finite cost game with nonempty strategy sets, social cost `C` and an exact potential
`Φ` with `C(t) / A ≤ Φ(t) ≤ B * C(t)` for every profile `t` (with `A, B > 0`), every
global minimizer of `Φ` is a pure Nash equilibrium whose social cost is at most `A * B`
times the social cost of every profile. If the optimal social cost is positive, the pure
Nash price of stability exists and is at most `A * B`.

## Main results

* `MathlibExt.GameTheory.PotentialGame.isPureNash_and_priceOfStability_le_of_potential_bounds`

## References

* Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method",
  in *Algorithmic Game Theory*, Cambridge University Press, 2007, Theorem 19.13 and its
  proof.
-/

namespace MathlibExt.GameTheory.PotentialGame

open MathlibExt.GameTheory.NoRegretDynamics (socialCost)
open MathlibExt.GameTheory.PriceOfAnarchy (optCost pureNashEquilibria IsPriceOfStability)

-- The pinned interface assumes `B > 0`, but the algebra below only needs `A > 0`.
set_option linter.unusedVariables false in
/-- **The potential function method bounds the price of stability.** In a finite cost game
with nonempty strategy sets, let `C = socialCost cost` and let `Φ` be an exact potential.
If `A, B > 0` and `C(t) / A ≤ Φ(t) ≤ B * C(t)` for every profile `t`, then every global
minimizer `s` of `Φ` is a pure Nash equilibrium and satisfies `C(s) ≤ (A * B) * C(t)` for
every profile `t`. If the optimal social cost is positive, the pure Nash price of stability
exists and is at most `A * B`. Nonempty strategy sets ensure a potential minimizer exists;
positive optimal cost is required by `IsPriceOfStability` only for the price refinement.

Source: Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function
Method", in *Algorithmic Game Theory*, Cambridge University Press, 2007, Theorem 19.13
and its proof. -/
public theorem isPureNash_and_priceOfStability_le_of_potential_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (cost : ι → (∀ i, S i) → ℝ) (Φ : (∀ i, S i) → ℝ) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hΦ : IsExactPotential cost Φ)
    (hlower : ∀ t, socialCost cost t / A ≤ Φ t)
    (hupper : ∀ t, Φ t ≤ B * socialCost cost t) :
    (∀ s, (∀ t, Φ s ≤ Φ t) →
      IsPureNash cost s ∧ ∀ t, socialCost cost s ≤ (A * B) * socialCost cost t) ∧
    (0 < optCost cost →
      ∃ ρ : ℝ, IsPriceOfStability cost (pureNashEquilibria cost) ρ ∧ ρ ≤ A * B) := by
  have hfirst : ∀ s, (∀ t, Φ s ≤ Φ t) →
      IsPureNash cost s ∧ ∀ t, socialCost cost s ≤ (A * B) * socialCost cost t := by
    intro s hs
    refine ⟨hΦ.isPureNash_of_forall_le hs, fun t => ?_⟩
    have h1 : socialCost cost s ≤ A * Φ s := by
      have h := (div_le_iff₀ hA).mp (hlower s)
      rwa [mul_comm] at h
    have h2 : A * Φ s ≤ A * Φ t := mul_le_mul_of_nonneg_left (hs t) hA.le
    have h3 : A * Φ t ≤ (A * B) * socialCost cost t := by
      have h := mul_le_mul_of_nonneg_left (hupper t) hA.le
      rwa [← mul_assoc] at h
    exact (h1.trans h2).trans h3
  refine ⟨hfirst, fun hopt => ?_⟩
  obtain ⟨smin, hsmin⟩ := Finite.exists_min Φ
  obtain ⟨hnash, hbound⟩ := hfirst smin hsmin
  have hne : (pureNashEquilibria cost).Nonempty :=
    (MathlibExt.GameTheory.PriceOfAnarchy.pureNashEquilibria_nonempty_iff cost).mpr
      ⟨smin, hnash⟩
  have hdist : ∀ μ ∈ pureNashEquilibria cost,
      MathlibExt.GameTheory.NoRegretDynamics.IsDistribution μ := by
    intro μ hμ
    exact MathlibExt.GameTheory.PriceOfAnarchy.isDistribution_of_mem_coarseCorrelatedEquilibria
      (MathlibExt.GameTheory.PriceOfAnarchy.correlatedEquilibria_subset_coarseCorrelatedEquilibria
        cost
        (MathlibExt.GameTheory.PriceOfAnarchy.mixedNashEquilibria_subset_correlatedEquilibria
          cost
          (MathlibExt.GameTheory.PriceOfAnarchy.pureNashEquilibria_subset_mixedNashEquilibria
            cost hμ)))
  obtain ⟨ρ, hρ⟩ :=
    MathlibExt.GameTheory.PriceOfAnarchy.exists_isPriceOfStability hopt hne hdist
  refine ⟨ρ, hρ, ?_⟩
  obtain ⟨-, -, hglb⟩ := hρ
  have hmem : (fun t => if t = smin then (1 : ℝ) else 0) ∈ pureNashEquilibria cost :=
    ⟨smin, hnash, rfl⟩
  have hlb : ρ * optCost cost ≤ socialCost cost smin := by
    have h := hglb.1 (Set.mem_image_of_mem
      (fun μ => ∑ s, μ s * socialCost cost s) hmem)
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using h
  obtain ⟨s0, hs0⟩ := (MathlibExt.GameTheory.PriceOfAnarchy.isLeast_optCost cost).1
  have hle : ρ * optCost cost ≤ (A * B) * optCost cost := by
    calc ρ * optCost cost ≤ socialCost cost smin := hlb
      _ ≤ (A * B) * socialCost cost s0 := hbound s0
      _ = (A * B) * optCost cost := by rw [hs0]
  exact le_of_mul_le_mul_right hle hopt

end MathlibExt.GameTheory.PotentialGame
