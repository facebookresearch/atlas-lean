/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Affine maximizers and weighted Groves payments

An affine maximizer chooses a score-maximizing outcome in a fixed subrange. Its score is
weighted reported welfare plus an outcome-dependent offset. The definition permits some
zero weights, but at least one weight must be positive. The payment formula reduces to the
ordinary Groves payment at unit weights and zero offsets. At positive weights, multiplying
an agent's utility by its weight recovers the affine score minus the scaled pivot term.

## References

- N. Nisan, *Introduction to mechanism design (for computer scientists)*, Chapter 9 of
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.3, pp. 227–228,
  Definition 9.30 and Proposition 9.31.
- R. Lavi, *Computationally efficient approximation mechanisms*, Chapter 12 of
  *Algorithmic Game Theory*, 2007, Definition 12.23.
-/

namespace MathlibExt.GameTheory.MechanismDesign.AffineMaximizer

variable {ι A : Type*} {S : Set A}

/-- Multiply each agent's reported valuation by its weight. -/
def weightedProfile (w : ι → ℝ) (v : ι → A → ℝ) : ι → A → ℝ :=
  fun i a ↦ w i * v i a

/-- The affine score is the outcome offset plus the welfare of the weighted reports. -/
def affineScore [Fintype ι] (w : ι → ℝ) (c : S → ℝ) (v : ι → A → ℝ) (a : S) : ℝ :=
  c a + VCG.welfare (weightedProfile w v) (a : A)

/-- At every report profile, the chosen outcome has at least the score of every outcome
in the fixed subrange `S`. The choice rule's codomain ensures it stays in that subrange. -/
def MaximizesScore [Fintype ι] (f : (ι → A → ℝ) → S)
    (w : ι → ℝ) (c : S → ℝ) : Prop :=
  ∀ v a, affineScore w c v a ≤ affineScore w c v (f v)

/-- An affine maximizer maximizes an affine score in a fixed subrange, for some
nonnegative agent weights, at least one positive, and some outcome offsets. -/
def IsAffineMaximizer [Fintype ι] (f : (ι → A → ℝ) → S) : Prop :=
  ∃ (w : ι → ℝ) (c : S → ℝ), (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ MaximizesScore f w c

variable [Fintype ι] [DecidableEq ι]

/-- The weighted Groves formula subtracts the chosen outcome's offset and the other
agents' weighted welfare, divided by the paying agent's weight, from its pivot term.
Its intended use is with strictly positive weights, so the payment's denominator is nonzero. -/
noncomputable def weightedGrovesPayment (w : ι → ℝ) (c : S → ℝ)
    (h : ι → (ι → A → ℝ) → ℝ) (f : (ι → A → ℝ) → S) (v : ι → A → ℝ) (i : ι) : ℝ :=
  h i v - (c (f v) + VCG.othersWelfare (weightedProfile w v) i (f v : A)) / w i

/-- **Weighted Groves mechanism.** Finitely many agents report valuations $v_i : A → ℝ$.
Unlike a general affine maximizer, which allows nonnegative weights not all zero, a weighted
Groves mechanism requires strictly positive weights and at least one agent.

The choice rule $f$ and payments $p$ have this form on a fixed subrange $S ⊆ A$ if there
are such weights $w_i$, offsets $c : S → ℝ$ and real pivot terms $h_i$ independent of agent
$i$'s own report such that at every profile $v$, the rule chooses a maximizer of
$c(a) + \sum_j w_j v_j(a)$ over $a ∈ S$ and charges each agent $i$

$$p_i(v) = h_i(v_{-i}) - \frac{c(f(v)) + \sum_{j \ne i} w_j v_j(f(v))}{w_i}.$$

Source: [N. Nisan, *Introduction to Mechanism Design (for Computer Scientists)*
(§9.5.3, Definition 9.30 and Proposition 9.31)][nisan2007algorithmic] (not read; unverified);
[R. Lavi, *Computationally Efficient Approximation Mechanisms*
(Definition 12.23)][nisan2007algorithmic] (not read; unverified). -/
def IsWeightedGrovesMechanism (f : (ι → A → ℝ) → S) (p : (ι → A → ℝ) → ι → ℝ) : Prop :=
  ∃ (w : ι → ℝ) (c : S → ℝ) (h : ι → (ι → A → ℝ) → ℝ),
    (∀ i, 0 < w i) ∧ (∃ i, 0 < w i) ∧ MaximizesScore f w c ∧ VCG.IndependentOfOwn h ∧
    p = weightedGrovesPayment w c h f

/-- At unit weights and zero outcome offsets, the weighted formula is the existing Groves
payment for the same choice rule and pivot terms. -/
theorem weightedGrovesPayment_unit (h : ι → (ι → A → ℝ) → ℝ) (f : (ι → A → ℝ) → S)
    (v : ι → A → ℝ) (i : ι) :
    weightedGrovesPayment (fun _ ↦ 1) (fun _ ↦ 0) h f v i =
      VCG.grovesPayment (fun u ↦ (f u : A)) h v i := by
  have huv : weightedProfile (fun _ ↦ 1) v = v := by
    funext j a
    exact one_mul (v j a)
  simp [weightedGrovesPayment, VCG.grovesPayment, huv]

/-- At a positive weight, the agent's weighted utility at the reported profile is the
chosen outcome's affine score less the scaled pivot term. -/
theorem weight_mul_utility_eq_score_sub_pivot (w : ι → ℝ) (c : S → ℝ)
    (h : ι → (ι → A → ℝ) → ℝ) (f : (ι → A → ℝ) → S) (v : ι → A → ℝ)
    (i : ι) (hw : 0 < w i) :
    w i * (v i (f v : A) - weightedGrovesPayment w c h f v i) =
      affineScore w c v (f v) - w i * h i v := by
  rw [affineScore, VCG.welfare_eq (weightedProfile w v) i]
  unfold weightedGrovesPayment weightedProfile
  field_simp [hw.ne']
  ring

end MathlibExt.GameTheory.MechanismDesign.AffineMaximizer
