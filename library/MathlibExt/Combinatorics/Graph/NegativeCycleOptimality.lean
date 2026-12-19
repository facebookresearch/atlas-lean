/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.MinCostFlow
import Mathlib.Tactic.Linarith

/-!
# Negative-cycle optimality for minimum-cost flows

A residual walk defines a signed change of the original arc flows. For a closed walk this
change has zero balance, and a sufficiently small positive multiple respects the bounds.
-/

public section

namespace MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow

open Matrix

variable {V E : Type*} [DecidableEq E] {l u f : E → ℝ}

private noncomputable def step (a : ResidualArc l u f) : E → ℝ :=
  Sum.elim (fun i ↦ Pi.single i 1) (fun i ↦ -Pi.single i 1) a.val

private noncomputable abbrev direction (p : List (ResidualArc l u f)) := (p.map step).sum

private theorem cost_direction [Fintype E] (c : E → ℝ) (p : List (ResidualArc l u f)) :
    c ⬝ᵥ direction p = (p.map (ResidualArc.cost c)).sum := by
  induction p with
  | nil => simp [direction]
  | cons a p ih =>
    change c ⬝ᵥ (step a + direction p) = _
    rw [dotProduct_add, ih, List.map_cons, List.sum_cons]
    rcases a with ⟨i | i, hi⟩ <;> simp [step, ResidualArc.cost, dotProduct_single]

private theorem balance_direction [Fintype V] [DecidableEq V] [Fintype E]
    {tail head : E → V} {s t : V} {p : List (ResidualArc l u f)}
    (hw : IsArcWalk (ResidualArc.tail tail head) (ResidualArc.head tail head) s t p) (v : V) :
    ((incidenceMatrix tail head) *ᵥ direction p) v =
      (if t = v then 1 else 0) - (if s = v then 1 else 0) := by
  induction p generalizing s with
  | nil => simp [direction, hw.1 rfl]
  | cons a p ih =>
    obtain ⟨rfl, hwalk⟩ := walk_cons_pair hw
    change ((incidenceMatrix tail head) *ᵥ (step a + direction p)) v = _
    rw [mulVec_add, Pi.add_apply, ih hwalk]
    rcases a with ⟨e | e, he⟩ <;>
      by_cases ht : head e = v <;> by_cases hs : tail e = v <;> by_cases hv : t = v <;>
      simp [step, ResidualArc.head, ResidualArc.tail, mulVec_neg, Matrix.col, incidenceMatrix,
        ht, hs, hv]

-- Directions small enough to stay in the capacity box form a cone closed under addition.
private def FeasibleDirection (l u f z : E → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → ∀ e, l e ≤ f e + t * z e ∧ f e + t * z e ≤ u e

private theorem step_feasible (hlo : l ≤ f) (hhi : f ≤ u) (a : ResidualArc l u f) :
    FeasibleDirection l u f (step a) := by
  refine ⟨residualCapacity l u f a.val, a.property, ?_⟩
  rintro t ht ht' e
  rcases a with ⟨i | i, hi⟩
  · change t ≤ u i - f i at ht'
    by_cases h : e = i
    · subst e; simp only [step, Sum.elim_inl, Pi.single_eq_same, mul_one]
      constructor <;> linarith only [ht, ht', hlo i]
    · simpa [step, Pi.single_apply, h] using And.intro (hlo e) (hhi e)
  · change t ≤ f i - l i at ht'
    by_cases h : e = i
    · subst e; simp only [step, Sum.elim_inr, Pi.neg_apply, Pi.single_eq_same, mul_neg, mul_one]
      constructor <;> linarith only [ht, ht', hhi i]
    · simpa [step, Pi.single_apply, h] using And.intro (hlo e) (hhi e)

private theorem direction_feasible (hlo : l ≤ f) (hhi : f ≤ u) (p : List (ResidualArc l u f)) :
    FeasibleDirection l u f (direction p) := by
  induction p with
  | nil => exact ⟨1, one_pos, fun t _ _ e ↦ by simpa [direction] using And.intro (hlo e) (hhi e)⟩
  | cons a p ih =>
    obtain ⟨δ, hδ, hstep⟩ := step_feasible hlo hhi a
    obtain ⟨η, hη, hrest⟩ := ih
    refine ⟨min δ η / 2, half_pos (lt_min hδ hη), fun t ht h e ↦ ?_⟩
    have hδ' := min_le_left δ η
    have hη' := min_le_right δ η
    obtain ⟨lo₁, hi₁⟩ := hstep (2 * t) (by linarith) (by linarith) e
    obtain ⟨lo₂, hi₂⟩ := hrest (2 * t) (by linarith) (by linarith) e
    change l e ≤ f e + t * (step a e + direction p e) ∧ f e + t * (step a e + direction p e) ≤ u e
    constructor <;> linarith only [lo₁, lo₂, hi₁, hi₂]

/-- **Negative-cycle optimality for minimum-cost flow.** In a finite directed network with real
arc costs, lower and upper bounds, and prescribed vertex supplies, let $f$ be a feasible flow.
The following are equivalent: $f$ has minimum cost among feasible flows; every directed cycle
in the residual network has nonnegative cost; and some vertex potential $\pi$ makes the reduced
cost $c_f(x,y)+\pi(x)-\pi(y)$ nonnegative on every residual arc $x\to y$.

Source: MIT 6.854, *Min Cost Flow*,
[Deciding optimality](https://courses.csail.mit.edu/6.854/21/Notes/n10-mincostflow.html#deciding-optimality)
and [Prices and Reduced Costs](https://courses.csail.mit.edu/6.854/21/Notes/n10-mincostflow.html#prices-and-reduced-costs),
for circulations and flows of fixed value; the extension to prescribed supplies and real lower
and upper bounds is derived here. -/
theorem negative_cycle_optimality [Fintype V] [DecidableEq V] [Fintype E]
    (tail head : E → V) (b : V → ℝ) (c : E → ℝ)
    (hf : l ≤ f ∧ f ≤ u ∧ (incidenceMatrix tail head) *ᵥ f = -b) :
    let optimal := ∀ g, l ≤ g ∧ g ≤ u ∧ (incidenceMatrix tail head) *ᵥ g = -b → c ⬝ᵥ f ≤ c ⬝ᵥ g
    let noNeg := ∀ v (p : List (ResidualArc l u f)),
      IsElementaryCycle (ResidualArc.tail tail head) (ResidualArc.head tail head) v p →
        0 ≤ (p.map (ResidualArc.cost c)).sum
    let prices := ∃ π, IsResidualPotential tail head l u f c π
    (optimal ↔ noNeg) ∧ (noNeg ↔ prices) := by
  dsimp only
  have opt_cycle (ho : ∀ g, l ≤ g ∧ g ≤ u ∧ (incidenceMatrix tail head) *ᵥ g = -b →
      c ⬝ᵥ f ≤ c ⬝ᵥ g) (v) (p : List (ResidualArc l u f))
      (hp : IsElementaryCycle (ResidualArc.tail tail head) (ResidualArc.head tail head) v p) :
      0 ≤ (p.map (ResidualArc.cost c)).sum := by
    obtain ⟨δ, hδ, hbounds⟩ := direction_feasible hf.1 hf.2.1 p
    have hz : (incidenceMatrix tail head) *ᵥ direction p = 0 := by
      ext w; simpa using balance_direction hp.2.1 w
    have h := ho (f + δ • direction p) ⟨fun e ↦ (hbounds δ hδ.le le_rfl e).1,
      fun e ↦ (hbounds δ hδ.le le_rfl e).2, by rw [mulVec_add, mulVec_smul, hz, smul_zero,
        add_zero, hf.2.2]⟩
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, cost_direction] at h
    exact nonneg_of_mul_nonneg_right (by linarith only [h] : 0 ≤ δ * _) hδ
  exact ⟨⟨opt_cycle, fun h ↦ (exists_residualPotential_of_no_negative_cycle h).elim
    fun _ hπ ↦ minimumCost_of_residualPotential hf hπ⟩,
    ⟨exists_residualPotential_of_no_negative_cycle, fun ⟨_, hπ⟩ ↦
      opt_cycle (minimumCost_of_residualPotential hf hπ)⟩⟩

end MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow
