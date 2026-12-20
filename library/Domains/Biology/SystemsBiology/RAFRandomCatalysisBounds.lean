/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.RandomCycleBounds
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Diversity bounds for elementary random catalysis

In the Jain–Krishna model one reaction produces each nonfood molecule directly from food.
Food is not a catalyst. The Boolean entry at `(u, v)` says whether molecule `u` catalyzes
production of molecule `v`; the diagonal is not excluded.
-/

@[expose] public section

open MeasureTheory unitInterval Function
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace ElementaryCatalysis

/-- In an elementary network on molecule types `V`, `ω (u,v)` records catalysis of the
food-to-`v` reaction by `u`. With no food catalysts, a RAF exists exactly when some nonempty
set of molecule types contains a catalyst for the formation of each of its members.
For infinite `V`, this extends the cited finite model: the witnessing set may be infinite.
Sources: W. Hordijk, M. Steel and S. A. Kauffman, *Molecular Diversity Required for the
Formation of Autocatalytic Sets*, Life 9 (2019), §3.2, https://doi.org/10.3390/life9010023. -/
def HasRAF {V : Type*} (ω : V × V → Bool) : Prop :=
  ∃ s : Set V, s.Nonempty ∧ ∀ v ∈ s, ∃ u ∈ s, ω (u, v) = true

/-- For a finite elementary network with all reactants in the food set and no food catalysts,
a RAF exists if and only if the directed catalysis graph is not acyclic, counting loops.
Sources: W. Hordijk, M. Steel and S. A. Kauffman, Life 9 (2019), Theorem 1, proof,
https://doi.org/10.3390/life9010023. -/
theorem hasRAF_iff_not_isAcyclic {V : Type*} [Finite V] (ω : V × V → Bool) :
    HasRAF ω ↔ ¬ (Digraph.mk' (curry ω)).IsAcyclic := by
  classical
  rw [Digraph.isAcyclic_iff_wellFounded, WellFounded.wellFounded_iff_has_min]
  push Not
  rfl

/-- Probability that a RAF exists among `N` molecule types, each formed directly from food,
with no food catalysts. Each ordered pair, including each self-pair, is independently present
with the common catalysis probability `p ∈ [0,1]`.
Sources: W. Hordijk, M. Steel and S. A. Kauffman, Life 9 (2019), §3.2, Theorem 1,
https://doi.org/10.3390/life9010023. -/
noncomputable def rafProbability (N : ℕ) (p : I) : ℝ :=
  (randomSubsetLaw (fun _ : Fin N × Fin N => p)).real {ω | HasRAF ω}

private lemma probability_eq (N : ℕ) (p : I) : rafProbability N p =
    (randomSubsetLaw (fun _ : Fin N × Fin N => p)).real
      {ω | ¬ (Digraph.mk' (curry ω)).IsAcyclic} := by
  simp only [rafProbability, hasRAF_iff_not_isAcyclic]

private lemma lower_bound (N : ℕ) (p : I) :
    1 - Real.exp (-(N * (p : ℝ))) ≤ rafProbability N p := by
  rw [probability_eq]
  simpa using Digraph.one_sub_exp_le_probability_not_isAcyclic (Fin N) p

private lemma upper_bound (N : ℕ) (p : I) (h : N * (p : ℝ) < 1) :
    rafProbability N p ≤ -Real.log (1 - N * (p : ℝ)) := by
  rw [probability_eq]
  simpa using Digraph.probability_not_isAcyclic_le_neg_log (Fin N) p (by simpa using h)

/-- In the elementary model on `N` molecule types produced directly from food, with no food
catalysts and independent catalysis of every ordered pair with probability `p ∈ [0,1]`, let
`μ = N p`. If `0 < μ < 1`, the probability `P` of a nonempty RAF satisfies
`1 - exp(-μ) ≤ P ≤ -log(1 - μ)`.
Sources: W. Hordijk, M. Steel and S. A. Kauffman, Life 9 (2019), §3.2, Theorem 1,
https://doi.org/10.3390/life9010023. -/
theorem rafProbability_bounds (N : ℕ) (p : I) (hμ : (N * (p : ℝ)) ∈ Set.Ioo 0 1) :
    1 - Real.exp (-(N * (p : ℝ))) ≤ rafProbability N p ∧
      rafProbability N p ≤ -Real.log (1 - N * (p : ℝ)) :=
  ⟨lower_bound N p, upper_bound N p hμ.2⟩

/-- For independent ordered-pair catalysis with fixed probability `0 < p ≤ 1` in elementary
networks without food catalysts, a least natural diversity `N` giving RAF probability at least
`1/2` exists. It lies between `(1-exp(-1/2))/p` and the natural ceiling of `log(2)/p`.
Sources: W. Hordijk, M. Steel and S. A. Kauffman, Life 9 (2019), §3.2, equation (5),
https://doi.org/10.3390/life9010023. The integer ceiling is derived here. -/
theorem least_diversity_half_bounds (p : I) (hp : 0 < (p : ℝ)) :
    ∃ N : ℕ, IsLeast {n : ℕ | 1 / 2 ≤ rafProbability n p} N ∧
      (1 - Real.exp (-(1 / 2 : ℝ))) / (p : ℝ) ≤ N ∧ N ≤ ⌈Real.log 2 / (p : ℝ)⌉₊ := by
  classical
  let cap := ⌈Real.log 2 / (p : ℝ)⌉₊
  have hcap : Real.log 2 ≤ cap * (p : ℝ) :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have he : Real.exp (-(cap * (p : ℝ))) ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hcap)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hc : 1 / 2 ≤ rafProbability cap p := by linarith [lower_bound cap p]
  have hex : ∃ n : ℕ, 1 / 2 ≤ rafProbability n p := ⟨cap, hc⟩
  let N := Nat.find hex
  have hN : 1 / 2 ≤ rafProbability N p := Nat.find_spec hex
  refine ⟨N, ⟨hN, fun _ hn => Nat.find_min' hex hn⟩, (div_le_iff₀ hp).mpr ?_,
    Nat.find_min' hex hc⟩
  by_cases h : N * (p : ℝ) < 1
  · have hl := upper_bound N p h
    have hlog : Real.log (1 - N * (p : ℝ)) ≤ -(1 / 2 : ℝ) := by linarith
    have := (Real.log_le_iff_le_exp (by linarith : 0 < 1 - N * (p : ℝ))).mp hlog
    linarith
  · linarith [Real.exp_pos (-(1 / 2 : ℝ))]

end ElementaryCatalysis
