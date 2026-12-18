/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
public import Mathlib.LinearAlgebra.Matrix.Notation
import Domains.Biology.Dynamics.ReplicatorStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stable coexistence of cooperators and defectors in the snowdrift game

In the snowdrift game two players each cooperate (`C`) or defect (`D`). A cooperator pays a cost
`c` to produce a benefit `b` that both players receive, and two cooperators share the cost. With
`b > c > 0`, the payoffs to the row player are `b - c / 2` for `C` against `C`, `b - c` for `C`
against `D`, `b` for `D` against `C` and `0` for `D` against `D` (`payoffMatrix`). In a large
well-mixed population with cooperator frequency `x`, the state is `(x, 1 - x)`, the fitnesses are
`f_C(x) = x (b - c / 2) + (1 - x)(b - c)` and `f_D(x) = x b`, and the replicator equation
(`Replicator.IsSolution` for the fitness `y ↦ A y` of the payoff matrix `A`) reduces to

  `x' = x (1 - x) (f_C(x) - f_D(x)) = x (1 - x) ((b - c) - x (b - c / 2))`.

Its rest points are `0`, `1` and `x* = 2 (b - c) / (2 b - c) ∈ (0, 1)`. Every solution starting
in `(0, 1)` converges to `x*`, which is Lyapunov stable, and both pure states are unstable. If
the producer keeps none of the benefit, the game is a Prisoner's Dilemma
(`prisonersDilemmaMatrix`, payoffs `b - c`, `-c`, `b`, `0`): then `f_C - f_D = -c` and
cooperation dies out from every state where defectors are present.

## Main definitions

* `payoffMatrix b c`: the payoff matrix of the snowdrift game.
* `prisonersDilemmaMatrix b c`: the payoff matrix of the Prisoner's Dilemma with the same benefit
  and cost.

## Main results

* `stable_coexistence`: the whole analysis above, in one statement.

## Implementation notes

The proofs reuse the replicator-dynamics library. Rest points with both strategies present are
equalizers (`Replicator.isRestPoint_iff`); the simplex hyperplane and positive frequencies are
invariant (`IsSolution.sum_eq_one`, `IsSolution.pos_of_pos`); solutions exist from every state of
the simplex (`Replicator.exists_isSolution_mulVec`). The interior rest point is an evolutionarily
stable state of the snowdrift matrix game, so it is Lyapunov stable (`IsESS.lyapunovStable`) and
attracts every interior orbit (`BoundaryESSStabilityWanted.IsESS.tendsto_of_pos`). Neither pure
state is a Nash equilibrium, since the rare strategy earns more, so neither is Lyapunov stable
(`EvolutionaryFolkTheoremWanted.isNash_of_isLyapunovStable`). In the Prisoner's Dilemma the ratio
`x / (1 - x)` along a solution is `e^{-c t}` times its initial value.

## References

* B. Allen and M. A. Nowak, "Cooperation and the fate of microbial societies", PLoS Biology 11
  (2013), e1001549, https://doi.org/10.1371/journal.pbio.1001549 (coexistence in snowdrift
  games, extinction of cooperation in the Prisoner's Dilemma).
* F. Fu, M. A. Nowak and C. Hauert, "Invasion and expansion of cooperators in lattice
  populations: prisoner's dilemma vs. snowdrift games", J. Theor. Biol. 266 (2010), 358–366,
  https://doi.org/10.1016/j.jtbi.2010.06.042, Introduction: the payoff matrices (1) and (2), and
  under the replicator dynamics the extinction of cooperators in the Prisoner's Dilemma and their
  stable coexistence with defectors at the frequency `1 - c / (2 b - c)` in the snowdrift game.
-/

@[expose] public section

namespace Domains.Biology.Ecology.SnowdriftGame

open Matrix Filter Topology Set
open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.Replicator (IsSolution IsRestPoint meanFitness)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField
  replicatorField_apply isReplicatorSolution_iff_isSolution_mulVec)
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted (IsLyapunovStable
  isNash_of_isLyapunovStable isNash_iff_forall_pure_payoff_le)

/-- **Snowdrift game payoff matrix.** For a benefit `b` and a cost `c`, the payoff matrix of the
snowdrift game: its entry in row `i` and column `j` is the payoff to strategy `i` against strategy
`j`, where strategy `0` is cooperate and `1` is defect. A cooperator gets `b - c / 2` against a
cooperator and `b - c` against a defector; a defector gets `b` against a cooperator and `0`
against a defector. In the game, a cooperator pays the cost `c` of a benefit `b` that both players
receive, and two cooperators share the cost.

Source: F. Fu, M. A. Nowak and C. Hauert, J. Theor. Biol. 266 (2010), 358–366, Introduction,
payoff matrix (2). -/
noncomputable def payoffMatrix (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b - c / 2, b - c; b, 0]

/-- **Prisoner's Dilemma payoff matrix for a benefit and a cost.** For a benefit `b` and a cost
`c`, the payoff matrix of the Prisoner's Dilemma: its entry in row `i` and column `j` is the
payoff to strategy `i` against strategy `j`, where strategy `0` is cooperate and `1` is defect. A
cooperator gets `b - c` against a cooperator and `-c` against a defector; a defector gets `b`
against a cooperator and `0` against a defector. In the game, a cooperator pays the cost `c` of a
benefit `b` that only the other player receives.

Source: F. Fu, M. A. Nowak and C. Hauert, J. Theor. Biol. 266 (2010), 358–366, Introduction,
payoff matrix (1). -/
def prisonersDilemmaMatrix (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b - c, -c; b, 0]

-- The fitnesses `(A y)_C` and `(A y)_D` of the two payoff matrices at a state `y`.
@[simp] theorem payoffMatrix_mulVec_zero (b c : ℝ) (y : Fin 2 → ℝ) :
    (payoffMatrix b c *ᵥ y) 0 = (b - c / 2) * y 0 + (b - c) * y 1 := by
  simp [payoffMatrix, mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem payoffMatrix_mulVec_one (b c : ℝ) (y : Fin 2 → ℝ) :
    (payoffMatrix b c *ᵥ y) 1 = b * y 0 := by
  simp [payoffMatrix, mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem prisonersDilemmaMatrix_mulVec_zero (b c : ℝ) (y : Fin 2 → ℝ) :
    (prisonersDilemmaMatrix b c *ᵥ y) 0 = (b - c) * y 0 - c * y 1 := by
  simp [prisonersDilemmaMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  ring

@[simp] theorem prisonersDilemmaMatrix_mulVec_one (b c : ℝ) (y : Fin 2 → ℝ) :
    (prisonersDilemmaMatrix b c *ᵥ y) 1 = b * y 0 := by
  simp [prisonersDilemmaMatrix, mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Two strategies -/

private theorem meanFitness_two (A : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    meanFitness (fun z => A *ᵥ z) y = y 0 * (A *ᵥ y) 0 + y 1 * (A *ᵥ y) 1 := by
  simp [meanFitness, Fin.sum_univ_two]

private theorem excess_zero (A : Matrix (Fin 2) (Fin 2) ℝ) {y : Fin 2 → ℝ}
    (hy : y 1 = 1 - y 0) :
    (A *ᵥ y) 0 - meanFitness (fun z => A *ᵥ z) y = (1 - y 0) * ((A *ᵥ y) 0 - (A *ᵥ y) 1) := by
  rw [meanFitness_two, hy]
  ring

private theorem excess_one (A : Matrix (Fin 2) (Fin 2) ℝ) {y : Fin 2 → ℝ}
    (hy : y 1 = 1 - y 0) :
    (A *ᵥ y) 1 - meanFitness (fun z => A *ᵥ z) y = -(y 0 * ((A *ᵥ y) 0 - (A *ᵥ y) 1)) := by
  rw [meanFitness_two, hy]
  ring

/-- Along a solution on the simplex hyperplane, the first frequency `x = y₀` solves
`x' = x (1 - x) ((A y)₀ - (A y)₁)`. -/
private theorem reduce {A : Matrix (Fin 2) (Fin 2) ℝ} {y : ℝ → Fin 2 → ℝ}
    (hy : IsSolution (fun z => A *ᵥ z) y) (h0 : ∑ i, y 0 i = 1) {t : ℝ} (ht : 0 ≤ t) :
    y t 1 = 1 - y t 0 ∧
      HasDerivAt (fun s => y s 0) (y t 0 * (1 - y t 0) * ((A *ᵥ y t) 0 - (A *ᵥ y t) 1)) t := by
  have hsum := hy.sum_eq_one (Replicator.continuous_mulVec_fitness A) h0 ht
  rw [Fin.sum_univ_two] at hsum
  have h1 : y t 1 = 1 - y t 0 := by linarith
  refine ⟨h1, (hy.hasDerivAt 0 t ht).congr_deriv ?_⟩
  rw [excess_zero A h1]
  ring

/-- Conversely, a solution `u` of `u' = u (1 - u) ((A y)₀ - (A y)₁)` at `y = (u, 1 - u)` gives the
solution `t ↦ (u t, 1 - u t)` of the replicator equation. -/
private theorem isSolution_of_hasDerivAt {A : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u
      (u t * (1 - u t) * ((A *ᵥ ![u t, 1 - u t]) 0 - (A *ᵥ ![u t, 1 - u t]) 1)) t) :
    IsSolution (fun z => A *ᵥ z) fun t => ![u t, 1 - u t] := by
  refine ⟨Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · have h1 : (![u t, 1 - u t] : Fin 2 → ℝ) 1 = 1 - (![u t, 1 - u t] : Fin 2 → ℝ) 0 := by simp
    have key := excess_zero A h1
    simp only [Matrix.cons_val_zero] at key ⊢
    refine (hu t ht).congr_deriv ?_
    rw [key]
    ring
  · have h1 : (![u t, 1 - u t] : Fin 2 → ℝ) 1 = 1 - (![u t, 1 - u t] : Fin 2 → ℝ) 0 := by simp
    have key := excess_one A h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key ⊢
    refine ((hu t ht).const_sub 1).congr_deriv ?_
    rw [key]
    ring

/-! ### The snowdrift game -/

variable {b c : ℝ}

private theorem gap_eq (b c : ℝ) {y : Fin 2 → ℝ} (hy : y 1 = 1 - y 0) :
    (payoffMatrix b c *ᵥ y) 0 - (payoffMatrix b c *ᵥ y) 1 = (b - c) - y 0 * (b - c / 2) := by
  rw [payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one, hy]
  ring

private theorem xs_facts (hc : 0 < c) (hcb : c < b) :
    (2 * b - c) * (2 * (b - c) / (2 * b - c)) = 2 * (b - c) ∧
      0 < 2 * (b - c) / (2 * b - c) ∧ 2 * (b - c) / (2 * b - c) < 1 := by
  have h : 0 < 2 * b - c := by linarith
  refine ⟨mul_div_cancel₀ _ h.ne', div_pos (by linarith) h, ?_⟩
  rw [div_lt_one h]
  linarith

/-- For `0 < c < b`, the bracket `(b - c) - x (b - c / 2)` is `(b - c / 2) (x* - x)`. -/
private theorem bracket_eq (hc : 0 < c) (hcb : c < b) (x : ℝ) :
    (b - c) - x * (b - c / 2) = (b - c / 2) * (2 * (b - c) / (2 * b - c) - x) := by
  linear_combination (-1 / 2 : ℝ) * (xs_facts hc hcb).1

private theorem fitness_facts (b c x : ℝ) :
    (payoffMatrix b c *ᵥ ![x, 1 - x]) 0 = x * (b - c / 2) + (1 - x) * (b - c) ∧
      (payoffMatrix b c *ᵥ ![x, 1 - x]) 1 = x * b ∧
      meanFitness (fun z => payoffMatrix b c *ᵥ z) ![x, 1 - x] =
        x * (payoffMatrix b c *ᵥ ![x, 1 - x]) 0 + (1 - x) * (payoffMatrix b c *ᵥ ![x, 1 - x]) 1 ∧
      (payoffMatrix b c *ᵥ ![x, 1 - x]) 0 -
          meanFitness (fun z => payoffMatrix b c *ᵥ z) ![x, 1 - x] =
        (1 - x) * ((payoffMatrix b c *ᵥ ![x, 1 - x]) 0 - (payoffMatrix b c *ᵥ ![x, 1 - x]) 1) ∧
      (payoffMatrix b c *ᵥ ![x, 1 - x]) 0 - (payoffMatrix b c *ᵥ ![x, 1 - x]) 1 =
        (b - c) - x * (b - c / 2) := by
  have h1 : (![x, 1 - x] : Fin 2 → ℝ) 1 = 1 - (![x, 1 - x] : Fin 2 → ℝ) 0 := by simp
  refine ⟨by simp; ring, by simp; ring, by simp [meanFitness_two], ?_, ?_⟩
  · simpa using excess_zero (payoffMatrix b c) h1
  · simpa using gap_eq b c h1

private theorem reduction {y : ℝ → Fin 2 → ℝ} (hy : IsSolution (fun z => payoffMatrix b c *ᵥ z) y)
    (h0 : ∑ i, y 0 i = 1) {t : ℝ} (ht : 0 ≤ t) :
    y t 1 = 1 - y t 0 ∧
      HasDerivAt (fun s => y s 0) (y t 0 * (1 - y t 0) * ((b - c) - y t 0 * (b - c / 2))) t := by
  obtain ⟨h1, hd⟩ := reduce hy h0 ht
  exact ⟨h1, by rwa [gap_eq b c h1] at hd⟩

private theorem reduction_converse {u : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (u t * (1 - u t) * ((b - c) - u t * (b - c / 2))) t) :
    IsSolution (fun z => payoffMatrix b c *ᵥ z) fun t => ![u t, 1 - u t] :=
  isSolution_of_hasDerivAt fun t ht => by
    have h1 : (![u t, 1 - u t] : Fin 2 → ℝ) 1 = 1 - (![u t, 1 - u t] : Fin 2 → ℝ) 0 := by simp
    rw [gap_eq b c h1]
    simpa using hu t ht

/-- For `0 < c < b`, the zeros of the reduced right-hand side `x (1 - x) ((b - c) - x (b - c / 2))`
are `0`, `1` and `x*`. -/
private theorem reduced_eq_zero_iff (hc : 0 < c) (hcb : c < b) (x : ℝ) :
    x * (1 - x) * ((b - c) - x * (b - c / 2)) = 0 ↔
      x = 0 ∨ x = 1 ∨ x = 2 * (b - c) / (2 * b - c) := by
  have hb : b - c / 2 ≠ 0 := (show (0 : ℝ) < b - c / 2 by linarith).ne'
  rw [bracket_eq hc hcb]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hb
      · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h) <;> rw [h] <;> ring

/-- For `0 < c < b`, the rest points in the simplex are the two pure states and the interior
equalizer. -/
private theorem isRestPoint_iff_of_mem (hc : 0 < c) (hcb : c < b) {y : Fin 2 → ℝ}
    (hy : y ∈ simplex (Fin 2)) :
    IsRestPoint (fun z => payoffMatrix b c *ᵥ z) y ↔
      y 0 = 0 ∨ y 0 = 1 ∨ y 0 = 2 * (b - c) / (2 * b - c) := by
  obtain ⟨hnn, hs⟩ := hy
  rw [Fin.sum_univ_two] at hs
  have h1 : y 1 = 1 - y 0 := by linarith
  have hb : 0 < b - c / 2 := by linarith
  have hgap := gap_eq b c h1
  rw [bracket_eq hc hcb] at hgap
  -- A state with `y₀ (1 - y₀) = 0` is a rest point.
  have hbd : y 0 * (1 - y 0) = 0 → IsRestPoint (fun z => payoffMatrix b c *ᵥ z) y := by
    intro h i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [excess_zero _ h1]
      linear_combination ((payoffMatrix b c *ᵥ y) 0 - (payoffMatrix b c *ᵥ y) 1) * h
    · simp only [Fin.mk_one]
      rw [excess_one _ h1, h1]
      linear_combination (-((payoffMatrix b c *ᵥ y) 0 - (payoffMatrix b c *ᵥ y) 1)) * h
  constructor
  · intro hr
    rcases (hnn 0).eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    rcases (hnn 1).eq_or_lt with h1' | h1'
    · exact Or.inr (Or.inl (by linarith))
    -- Both strategies are present: the rest point is an equalizer.
    have heq := (Replicator.isRestPoint_iff (Fin.forall_fin_two.2 ⟨h0, h1'⟩)).1 hr
    have hzero : (b - c / 2) * (2 * (b - c) / (2 * b - c) - y 0) = 0 := by
      rw [← hgap, heq 0, heq 1, sub_self]
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h hb.ne'
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · exact hbd (by rw [h, zero_mul])
    · exact hbd (by rw [h, sub_self, mul_zero])
    · -- The interior equalizer: both strategies earn the mean fitness.
      obtain ⟨-, hx0, hx1⟩ := xs_facts hc hcb
      have hpos : ∀ i, 0 < y i := Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩
      refine (Replicator.isRestPoint_iff hpos).2 ?_
      have hf : (payoffMatrix b c *ᵥ y) 0 = (payoffMatrix b c *ᵥ y) 1 := by
        rw [← sub_eq_zero, hgap, h, sub_self, mul_zero]
      have hmean : meanFitness (fun z => payoffMatrix b c *ᵥ z) y = (payoffMatrix b c *ᵥ y) 1 := by
        rw [meanFitness_two, hf, h1]
        ring
      exact Fin.forall_fin_two.2 ⟨by rw [hmean, hf], hmean.symm⟩

private theorem sign_facts (hc : 0 < c) (hcb : c < b) (x : ℝ) :
    (x < 2 * (b - c) / (2 * b - c) →
        (payoffMatrix b c *ᵥ ![x, 1 - x]) 1 < (payoffMatrix b c *ᵥ ![x, 1 - x]) 0) ∧
      (2 * (b - c) / (2 * b - c) < x →
        (payoffMatrix b c *ᵥ ![x, 1 - x]) 0 < (payoffMatrix b c *ᵥ ![x, 1 - x]) 1) ∧
      ((payoffMatrix b c *ᵥ ![x, 1 - x]) 0 = (payoffMatrix b c *ᵥ ![x, 1 - x]) 1 ↔
        x = 2 * (b - c) / (2 * b - c)) := by
  have hb : 0 < b - c / 2 := by linarith
  have hgap := (fitness_facts b c x).2.2.2.2
  rw [bracket_eq hc hcb] at hgap
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := mul_pos hb (sub_pos.2 h)
    linarith
  · have := mul_neg_of_pos_of_neg hb (sub_neg.2 h)
    linarith
  · rw [← sub_eq_zero, hgap, mul_eq_zero, or_iff_right hb.ne', sub_eq_zero, eq_comm]

/-- For `0 < c < b`, the interior rest point `p = (x*, 1 - x*)` is an evolutionarily stable state
of the snowdrift game: every other mixed state `q` earns as much against `p` as `p` itself does,
and `p · A q - q · A q = (b - c / 2) (q₀ - x*)² > 0`. -/
private theorem isESS_coexistence (hc : 0 < c) (hcb : c < b) :
    Replicator.IsESS (payoffMatrix b c)
      ![2 * (b - c) / (2 * b - c), 1 - 2 * (b - c) / (2 * b - c)] := by
  obtain ⟨hk, hx0, hx1⟩ := xs_facts hc hcb
  set xs := 2 * (b - c) / (2 * b - c)
  have hb : 0 < b - c / 2 := by linarith
  refine ⟨⟨Fin.forall_fin_two.2 ⟨by simpa using hx0.le, by simpa using hx1.le⟩,
    by simp [Fin.sum_univ_two]⟩, fun q hq hne => Or.inr ⟨?_, ?_⟩⟩
  · obtain ⟨-, hqs⟩ := hq
    rw [Fin.sum_univ_two] at hqs
    simp only [dotProduct, Fin.sum_univ_two, payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-(q 0 - xs) / 2) * hk + (b * xs) * hqs
  · obtain ⟨-, hqs⟩ := hq
    rw [Fin.sum_univ_two] at hqs
    have hq1 : q 1 = 1 - q 0 := by linarith
    have hq0 : q 0 ≠ xs := fun h => hne (by
      ext i
      fin_cases i
      · simp [h]
      · simp [hq1, h])
    have hsq : 0 < (b - c / 2) * (q 0 - xs) ^ 2 :=
      mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.2 hq0))
    simp only [dotProduct, Fin.sum_univ_two, payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hq1]
    linear_combination hsq + ((xs - q 0) / 2) * hk

private theorem coexistence_pos (hc : 0 < c) (hcb : c < b) :
    ∀ i, 0 < (![2 * (b - c) / (2 * b - c), 1 - 2 * (b - c) / (2 * b - c)] : Fin 2 → ℝ) i := by
  obtain ⟨-, hx0, hx1⟩ := xs_facts hc hcb
  exact Fin.forall_fin_two.2 ⟨by simpa using hx0, by simpa using hx1⟩

private theorem isLyapunovStable_coexistence (hc : 0 < c) (hcb : c < b) :
    IsLyapunovStable (payoffMatrix b c)
      ![2 * (b - c) / (2 * b - c), 1 - 2 * (b - c) / (2 * b - c)] := by
  have hess := isESS_coexistence hc hcb
  refine ⟨hess.1, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hess.lyapunovStable (coexistence_pos hc hcb) ε hε
  exact ⟨δ, hδ, fun x hx hx0 hd t ht =>
    h x (isReplicatorSolution_iff_isSolution_mulVec.1 hx) hx0 hd t ht⟩

/-- For `0 < c < b`, every solution starting in the simplex with both strategies present
converges to the interior rest point. -/
private theorem tendsto_coexistence (hc : 0 < c) (hcb : c < b) {y : ℝ → Fin 2 → ℝ}
    (hy : IsSolution (fun z => payoffMatrix b c *ᵥ z) y) (hy0 : y 0 ∈ simplex (Fin 2))
    (hpos : 0 < y 0 0) (hlt : y 0 0 < 1) :
    Tendsto y atTop (𝓝 ![2 * (b - c) / (2 * b - c), 1 - 2 * (b - c) / (2 * b - c)]) := by
  have hess : WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.IsESS (payoffMatrix b c)
      ![2 * (b - c) / (2 * b - c), 1 - 2 * (b - c) / (2 * b - c)] := isESS_coexistence hc hcb
  have hs : y 0 0 + y 0 1 = 1 := by simpa [Fin.sum_univ_two] using hy0.2
  exact hess.tendsto_of_pos (coexistence_pos hc hcb)
    (isReplicatorSolution_iff_isSolution_mulVec.2 hy) hy0
    (Fin.forall_fin_two.2 ⟨hpos, by linarith⟩)

/-- For `0 < c < b`, a solution starting in `(0, 1)` stays there, moves towards `x*` and
converges to it. -/
private theorem interior_dynamics (hc : 0 < c) (hcb : c < b) {y : ℝ → Fin 2 → ℝ}
    (hy : IsSolution (fun z => payoffMatrix b c *ᵥ z) y) (hy0 : y 0 ∈ simplex (Fin 2))
    (hpos : 0 < y 0 0) (hlt : y 0 0 < 1) :
    (∀ t, 0 ≤ t → 0 < y t 0 ∧ y t 0 < 1 ∧
        (y t 0 < 2 * (b - c) / (2 * b - c) → 0 < deriv (fun s => y s 0) t) ∧
        (2 * (b - c) / (2 * b - c) < y t 0 → deriv (fun s => y s 0) t < 0)) ∧
      (y 0 0 ≤ 2 * (b - c) / (2 * b - c) → MonotoneOn (fun t => y t 0) (Ici 0) ∧
        ∀ t, 0 ≤ t → y t 0 ≤ 2 * (b - c) / (2 * b - c)) ∧
      (2 * (b - c) / (2 * b - c) ≤ y 0 0 → AntitoneOn (fun t => y t 0) (Ici 0) ∧
        ∀ t, 0 ≤ t → 2 * (b - c) / (2 * b - c) ≤ y t 0) ∧
      Tendsto y atTop (𝓝 ![2 * (b - c) / (2 * b - c), 1 - 2 * (b - c) / (2 * b - c)]) ∧
      Tendsto (fun t => y t 0) atTop (𝓝 (2 * (b - c) / (2 * b - c))) := by
  have hlim := tendsto_coexistence hc hcb hy hy0 hpos hlt
  set xs := 2 * (b - c) / (2 * b - c)
  have hb : 0 < b - c / 2 := by linarith
  have hf := Replicator.continuous_mulVec_fitness (payoffMatrix b c)
  have hs0 : y 0 0 + y 0 1 = 1 := by simpa [Fin.sum_univ_two] using hy0.2
  -- Present strategies stay present, so the cooperator frequency stays in `(0, 1)`.
  have hin : ∀ t, 0 ≤ t → 0 < y t 0 ∧ y t 0 < 1 := fun t ht => by
    have h0 := hy.pos_of_pos hf hpos ht
    have h1 := hy.pos_of_pos hf (show 0 < y 0 1 by linarith) ht
    have := (reduction hy hy0.2 ht).1
    exact ⟨h0, by linarith⟩
  have hd : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => y s 0) ((b - c / 2) * (y t 0 * (1 - y t 0)) * (xs - y t 0)) t :=
    fun t ht => (reduction hy hy0.2 ht).2.congr_deriv (by rw [bracket_eq hc hcb]; ring)
  have hcont : ∀ T, ContinuousOn (fun s => y s 0) (Icc 0 T) := fun T s hs =>
    (hd s hs.1).continuousAt.continuousWithinAt
  -- The squared distance to `x*` is nonincreasing.
  have hsq : AntitoneOn (fun s => (y s 0 - xs) ^ 2) (Ici 0) := by
    have hd2 : ∀ t, 0 ≤ t → HasDerivAt (fun s => (y s 0 - xs) ^ 2)
        (-(2 * ((b - c / 2) * (y t 0 * (1 - y t 0)) * (y t 0 - xs) ^ 2))) t := fun t ht =>
      (((hd t ht).sub_const xs).pow 2).congr_deriv (by push_cast; ring)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd2 t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    obtain ⟨h0, h1⟩ := hin t (interior_subset ht)
    have : 0 ≤ (b - c / 2) * (y t 0 * (1 - y t 0)) * (y t 0 - xs) ^ 2 :=
      mul_nonneg (mul_nonneg hb.le (mul_nonneg h0.le (sub_nonneg.2 h1.le))) (sq_nonneg _)
    linarith
  -- Hence a solution never crosses `x*`.
  have below : y 0 0 ≤ xs → ∀ t, 0 ≤ t → y t 0 ≤ xs := fun h0 t ht => by
    by_contra hgt
    have hgt := not_le.1 hgt
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht (hcont t) ⟨h0, hgt.le⟩
    have := hsq (mem_Ici.2 hs.1) (mem_Ici.2 ht) hs.2
    simp only [hseq, sub_self] at this
    nlinarith [pow_pos (sub_pos.2 hgt) 2]
  have above : xs ≤ y 0 0 → ∀ t, 0 ≤ t → xs ≤ y t 0 := fun h0 t ht => by
    by_contra hlt'
    have hlt' := not_le.1 hlt'
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' ht (hcont t) ⟨hlt'.le, h0⟩
    have := hsq (mem_Ici.2 hs.1) (mem_Ici.2 ht) hs.2
    simp only [hseq, sub_self] at this
    nlinarith [pow_pos (sub_pos.2 hlt') 2]
  refine ⟨fun t ht => ⟨(hin t ht).1, (hin t ht).2, fun h => ?_, fun h => ?_⟩, fun h0 => ⟨?_,
    below h0⟩, fun h0 => ⟨?_, above h0⟩, hlim, (by simpa using tendsto_pi_nhds.1 hlim 0)⟩
  · obtain ⟨h0, h1⟩ := hin t ht
    rw [(hd t ht).deriv]
    exact mul_pos (mul_pos hb (mul_pos h0 (sub_pos.2 h1))) (sub_pos.2 h)
  · obtain ⟨h0, h1⟩ := hin t ht
    rw [(hd t ht).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos hb (mul_pos h0 (sub_pos.2 h1))) (sub_neg.2 h)
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    obtain ⟨h0', h1'⟩ := hin t (interior_subset ht)
    exact mul_nonneg (mul_nonneg hb.le (mul_nonneg h0'.le (sub_nonneg.2 h1'.le)))
      (sub_nonneg.2 (below h0 t (interior_subset ht)))
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    obtain ⟨h0', h1'⟩ := hin t (interior_subset ht)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hb.le (mul_nonneg h0'.le (sub_nonneg.2 h1'.le)))
      (sub_nonpos.2 (above h0 t (interior_subset ht)))

/-- A pure state that the other strategy invades is not Lyapunov stable (folk theorem (d)). -/
private theorem not_isLyapunovStable {A : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ}
    (hp : p ∈ simplex (Fin 2)) (hrest : replicatorField A p = 0) (i : Fin 2)
    (hi : p ⬝ᵥ A *ᵥ p < (A *ᵥ p) i) : ¬ IsLyapunovStable A p := fun h =>
  ((isNash_iff_forall_pure_payoff_le.1 (isNash_of_isLyapunovStable hp hrest h)).2 i).not_gt hi

private theorem defect_unstable (hcb : c < b) :
    (payoffMatrix b c *ᵥ ![0, 1]) 1 < (payoffMatrix b c *ᵥ ![0, 1]) 0 ∧
      ¬ IsLyapunovStable (payoffMatrix b c) ![0, 1] := by
  have hlt : (payoffMatrix b c *ᵥ ![0, 1]) 1 < (payoffMatrix b c *ᵥ ![0, 1]) 0 := by
    simp
    linarith
  refine ⟨hlt, not_isLyapunovStable ⟨Fin.forall_fin_two.2 ⟨by simp, by simp⟩,
    by simp [Fin.sum_univ_two]⟩ ?_ 0 ?_⟩
  · funext i
    fin_cases i <;> simp [replicatorField_apply, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
    linarith

private theorem cooperate_unstable (hc : 0 < c) :
    (payoffMatrix b c *ᵥ ![1, 0]) 0 < (payoffMatrix b c *ᵥ ![1, 0]) 1 ∧
      ¬ IsLyapunovStable (payoffMatrix b c) ![1, 0] := by
  have hlt : (payoffMatrix b c *ᵥ ![1, 0]) 0 < (payoffMatrix b c *ᵥ ![1, 0]) 1 := by
    simp
    linarith
  refine ⟨hlt, not_isLyapunovStable ⟨Fin.forall_fin_two.2 ⟨by simp, by simp⟩,
    by simp [Fin.sum_univ_two]⟩ ?_ 1 ?_⟩
  · funext i
    fin_cases i <;> simp [replicatorField_apply, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
    linarith

/-! ### The Prisoner's Dilemma -/

private theorem pd_gap (b c x : ℝ) :
    (prisonersDilemmaMatrix b c *ᵥ ![x, 1 - x]) 0 -
      (prisonersDilemmaMatrix b c *ᵥ ![x, 1 - x]) 1 = -c := by
  simp
  ring

/-- For `0 < c`, in the Prisoner's Dilemma, cooperators die out from every state where defectors
are present: the ratio `y₀ / y₁` is `e^{-c t}` times its initial value. -/
private theorem pd_extinction (hc : 0 < c) {y : ℝ → Fin 2 → ℝ}
    (hy : IsSolution (fun z => prisonersDilemmaMatrix b c *ᵥ z) y) (hy0 : y 0 ∈ simplex (Fin 2))
    (hD : 0 < y 0 1) : Tendsto (fun t => y t 0) atTop (𝓝 0) := by
  have hf := Replicator.continuous_mulVec_fitness (prisonersDilemmaMatrix b c)
  have hmem : ∀ t, 0 ≤ t → (∀ i, 0 ≤ y t i) ∧ ∑ i, y t i = 1 :=
    fun t ht => hy.mem_simplex hf hy0.1 hy0.2 ht
  have hpos : ∀ t, 0 ≤ t → 0 < y t 1 := fun t ht => hy.pos_of_pos hf hD ht
  have hsum : ∀ t, 0 ≤ t → y t 1 = 1 - y t 0 := fun t ht => by
    have := (hmem t ht).2
    rw [Fin.sum_univ_two] at this
    linarith
  set g : ℝ → ℝ := fun t => y t 0 / y t 1 * Real.exp (c * t) with hg_def
  have hg : ∀ t, 0 ≤ t → HasDerivAt g 0 t := fun t ht => by
    have h1 := hsum t ht
    have hne : y t 1 ≠ 0 := (hpos t ht).ne'
    have hexp : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    refine (((hy.hasDerivAt 0 t ht).div (hy.hasDerivAt 1 t ht) hne).mul hexp).congr_deriv ?_
    simp only [Pi.div_apply]
    rw [excess_zero _ h1, excess_one _ h1, prisonersDilemmaMatrix_mulVec_zero,
      prisonersDilemmaMatrix_mulVec_one, h1]
    rw [h1] at hne
    field_simp
    ring
  have hconst : ∀ t, 0 ≤ t → g t = g 0 := fun t ht =>
    constant_of_has_deriv_right_zero (fun s hs => (hg s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hg s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hg0 : 0 ≤ g 0 := by
    simp only [hg_def]
    exact mul_nonneg (div_nonneg ((hmem 0 le_rfl).1 0) (hpos 0 le_rfl).le) (Real.exp_pos _).le
  have hbound : ∀ t, 0 ≤ t → y t 0 ≤ g 0 * Real.exp (-(c * t)) := fun t ht => by
    have hy1 : y t 1 ≤ 1 := by linarith [hsum t ht, (hmem t ht).1 0]
    have hne : y t 1 ≠ 0 := (hpos t ht).ne'
    have hrepr : y t 0 = g t * Real.exp (-(c * t)) * y t 1 := by
      simp only [hg_def]
      rw [mul_assoc (y t 0 / y t 1), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp
    rw [hrepr, hconst t ht]
    calc g 0 * Real.exp (-(c * t)) * y t 1 ≤ g 0 * Real.exp (-(c * t)) * 1 :=
          mul_le_mul_of_nonneg_left hy1 (mul_nonneg hg0 (Real.exp_pos _).le)
      _ = g 0 * Real.exp (-(c * t)) := mul_one _
  have hlim : Tendsto (fun t => g 0 * Real.exp (-(c * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul (g 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.2 ⟨0, fun t ht => (hmem t ht).1 0⟩) (eventually_atTop.2 ⟨0, hbound⟩)

/-! ### The statement of the page -/

/-- **Stable coexistence of cooperators and defectors in the snowdrift game.** Let `b > c > 0`, let
`A` be the snowdrift payoff matrix (`payoffMatrix b c`: payoffs `b - c / 2`, `b - c`, `b`, `0`,
strategy `0` cooperate and `1` defect) and let `x* = 2 (b - c) / (2 b - c)`. Consider the
replicator equation (`Replicator.IsSolution`, solutions for `t ≥ 0`) for the fitness `z ↦ A z` on
states `z = (z₀, z₁)`, where `z₀` is the cooperator frequency, with rest points
`Replicator.IsRestPoint`.

1. For every `x`, at the state `(x, 1 - x)` the fitnesses are
   `f_C(x) = x (b - c / 2) + (1 - x)(b - c)` and `f_D(x) = x b`, the mean fitness is
   `x f_C(x) + (1 - x) f_D(x)`, `f_C(x)` exceeds the mean fitness by
   `(1 - x)(f_C(x) - f_D(x))`, and `f_C(x) - f_D(x) = (b - c) - x (b - c / 2)`.
2. Every solution `y` with `y₀(0) + y₁(0) = 1` has, for every `t ≥ 0`, `y₁(t) = 1 - y₀(t)` and
   `y₀'(t) = y₀(t) (1 - y₀(t)) ((b - c) - y₀(t) (b - c / 2))`. Conversely, every `u` with
   `u'(t) = u(t) (1 - u(t)) ((b - c) - u(t) (b - c / 2))` for `t ≥ 0` gives the solution
   `t ↦ (u(t), 1 - u(t))`.
3. `x* = (b - c) / (b - c / 2)`, and `0 < x* < 1`.
4. A state `z` of the simplex is a rest point if and only if `z₀` is `0`, `1` or `x*`; and for
   every `x`, `x (1 - x) ((b - c) - x (b - c / 2)) = 0` if and only if `x` is `0`, `1` or `x*`.
5. For every `x`: `f_C(x) > f_D(x)` if `x < x*`, `f_C(x) < f_D(x)` if `x > x*`, and
   `f_C(x) = f_D(x)` if and only if `x = x*`.
6. From every state of the simplex starts a solution.
7. Every solution `y` starting in the simplex with `0 < y₀(0) < 1` has `0 < y₀(t) < 1` for all
   `t ≥ 0`, with `y₀'(t) > 0` when `y₀(t) < x*` and `y₀'(t) < 0` when `y₀(t) > x*`; if
   `y₀(0) ≤ x*`, then `y₀` is nondecreasing for `t ≥ 0` and stays at most `x*`; if
   `y₀(0) ≥ x*`, then `y₀` is nonincreasing for `t ≥ 0` and stays at least `x*`; and
   `y(t) → (x*, 1 - x*)`, so `y₀(t) → x*`, as `t → ∞`.
8. The interior rest point `(x*, 1 - x*)` is Lyapunov stable (`IsLyapunovStable`, distances in
   the sup norm). Neither pure state is: at the all-defector state `(0, 1)` a rare cooperator
   earns more than a defector (`f_C(0) = b - c > 0 = f_D(0)`), and at the all-cooperator state
   `(1, 0)` a rare defector earns more than a cooperator (`f_D(1) = b > b - c / 2 = f_C(1)`).
9. For the Prisoner's Dilemma matrix `P` (`prisonersDilemmaMatrix b c`: payoffs `b - c`, `-c`,
   `b`, `0`) and the fitness `z ↦ P z`: `f_C(x) - f_D(x) = -c` at every state `(x, 1 - x)`, from
   every state of the simplex starts a solution, and every solution starting in the simplex with
   defectors present (`y₁(0) > 0`) has `y₀(t) → 0` as `t → ∞`.

Source: B. Allen and M. A. Nowak, PLoS Biology 11 (2013), e1001549 (coexistence in snowdrift
games, extinction of cooperation in the Prisoner's Dilemma); F. Fu, M. A. Nowak and C. Hauert,
J. Theor. Biol. 266 (2010), 358–366, Introduction (the two payoff matrices, and under the
replicator dynamics the extinction of cooperation in the Prisoner's Dilemma and the stable
coexistence of cooperators and defectors at the cooperator frequency `1 - c / (2 b - c) = x*` in
the snowdrift game). The other clauses are direct computations, except the existence of
solutions and the instability of the pure states, which follow from
`Replicator.exists_isSolution_mulVec` and
`EvolutionaryFolkTheoremWanted.isNash_of_isLyapunovStable`. -/
theorem stable_coexistence (hc : 0 < c) (hcb : c < b) :
    let A := payoffMatrix b c
    let xs := 2 * (b - c) / (2 * b - c)
    (∀ x : ℝ, (A *ᵥ ![x, 1 - x]) 0 = x * (b - c / 2) + (1 - x) * (b - c) ∧
      (A *ᵥ ![x, 1 - x]) 1 = x * b ∧
      meanFitness (fun z => A *ᵥ z) ![x, 1 - x] =
        x * (A *ᵥ ![x, 1 - x]) 0 + (1 - x) * (A *ᵥ ![x, 1 - x]) 1 ∧
      (A *ᵥ ![x, 1 - x]) 0 - meanFitness (fun z => A *ᵥ z) ![x, 1 - x] =
        (1 - x) * ((A *ᵥ ![x, 1 - x]) 0 - (A *ᵥ ![x, 1 - x]) 1) ∧
      (A *ᵥ ![x, 1 - x]) 0 - (A *ᵥ ![x, 1 - x]) 1 = (b - c) - x * (b - c / 2)) ∧
    (∀ y : ℝ → Fin 2 → ℝ, IsSolution (fun z => A *ᵥ z) y → ∑ i, y 0 i = 1 → ∀ t, 0 ≤ t →
      y t 1 = 1 - y t 0 ∧
        HasDerivAt (fun s => y s 0) (y t 0 * (1 - y t 0) * ((b - c) - y t 0 * (b - c / 2))) t) ∧
    (∀ u : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt u (u t * (1 - u t) * ((b - c) - u t * (b - c / 2))) t) →
      IsSolution (fun z => A *ᵥ z) fun t => ![u t, 1 - u t]) ∧
    (b - c) / (b - c / 2) = xs ∧ 0 < xs ∧ xs < 1 ∧
    (∀ z ∈ simplex (Fin 2), IsRestPoint (fun z => A *ᵥ z) z ↔ z 0 = 0 ∨ z 0 = 1 ∨ z 0 = xs) ∧
    (∀ x : ℝ, x * (1 - x) * ((b - c) - x * (b - c / 2)) = 0 ↔ x = 0 ∨ x = 1 ∨ x = xs) ∧
    (∀ x : ℝ, (x < xs → (A *ᵥ ![x, 1 - x]) 1 < (A *ᵥ ![x, 1 - x]) 0) ∧
      (xs < x → (A *ᵥ ![x, 1 - x]) 0 < (A *ᵥ ![x, 1 - x]) 1) ∧
      ((A *ᵥ ![x, 1 - x]) 0 = (A *ᵥ ![x, 1 - x]) 1 ↔ x = xs)) ∧
    (∀ z ∈ simplex (Fin 2), ∃ y : ℝ → Fin 2 → ℝ, y 0 = z ∧ IsSolution (fun z => A *ᵥ z) y) ∧
    (∀ y : ℝ → Fin 2 → ℝ, IsSolution (fun z => A *ᵥ z) y → y 0 ∈ simplex (Fin 2) →
      0 < y 0 0 → y 0 0 < 1 →
      (∀ t, 0 ≤ t → 0 < y t 0 ∧ y t 0 < 1 ∧
        (y t 0 < xs → 0 < deriv (fun s => y s 0) t) ∧
        (xs < y t 0 → deriv (fun s => y s 0) t < 0)) ∧
      (y 0 0 ≤ xs → MonotoneOn (fun t => y t 0) (Ici 0) ∧ ∀ t, 0 ≤ t → y t 0 ≤ xs) ∧
      (xs ≤ y 0 0 → AntitoneOn (fun t => y t 0) (Ici 0) ∧ ∀ t, 0 ≤ t → xs ≤ y t 0) ∧
      Tendsto y atTop (𝓝 ![xs, 1 - xs]) ∧ Tendsto (fun t => y t 0) atTop (𝓝 xs)) ∧
    IsLyapunovStable A ![xs, 1 - xs] ∧
    (A *ᵥ ![0, 1]) 1 < (A *ᵥ ![0, 1]) 0 ∧ ¬ IsLyapunovStable A ![0, 1] ∧
    (A *ᵥ ![1, 0]) 0 < (A *ᵥ ![1, 0]) 1 ∧ ¬ IsLyapunovStable A ![1, 0] ∧
    (∀ x : ℝ, (prisonersDilemmaMatrix b c *ᵥ ![x, 1 - x]) 0 -
      (prisonersDilemmaMatrix b c *ᵥ ![x, 1 - x]) 1 = -c) ∧
    (∀ z ∈ simplex (Fin 2), ∃ y : ℝ → Fin 2 → ℝ, y 0 = z ∧
      IsSolution (fun z => prisonersDilemmaMatrix b c *ᵥ z) y) ∧
    ∀ y : ℝ → Fin 2 → ℝ, IsSolution (fun z => prisonersDilemmaMatrix b c *ᵥ z) y →
      y 0 ∈ simplex (Fin 2) → 0 < y 0 1 → Tendsto (fun t => y t 0) atTop (𝓝 0) := by
  intro A xs
  obtain ⟨-, hx0, hx1⟩ := xs_facts hc hcb
  have hxs : (b - c) / (b - c / 2) = 2 * (b - c) / (2 * b - c) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  exact ⟨fitness_facts b c, fun y hy h0 t ht => reduction hy h0 ht,
    fun u hu => reduction_converse hu, hxs, hx0, hx1,
    fun z hz => isRestPoint_iff_of_mem hc hcb hz, reduced_eq_zero_iff hc hcb, sign_facts hc hcb,
    fun z hz => Replicator.exists_isSolution_mulVec _ hz,
    fun y hy hy0 hpos hlt => interior_dynamics hc hcb hy hy0 hpos hlt,
    isLyapunovStable_coexistence hc hcb, (defect_unstable hcb).1, (defect_unstable hcb).2,
    (cooperate_unstable hc).1, (cooperate_unstable hc).2, pd_gap b c,
    fun z hz => Replicator.exists_isSolution_mulVec _ hz,
    fun y hy hy0 hD => pd_extinction hc hy hy0 hD⟩

end Domains.Biology.Ecology.SnowdriftGame
