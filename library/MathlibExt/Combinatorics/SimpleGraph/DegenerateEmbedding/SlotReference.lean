/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.ReservoirMoment
public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.MultipartiteSeed
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.HomDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reference moments for fixed parent positions

When the seed has all cross edges and the parent images see the child's seed row,
the entire row lies in the supply. Resampling this row pays for the inverse density
factor in the reservoir estimate. A parent position cannot hold a good value since
the graph has no loops. Hence the swaps used in that estimate preserve all parents.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

open Equiv

variable {V I X : Type*} {s : ℕ} [Fintype X] [DecidableEq X]

open Classical in
/-- Good host values for row `a`: common neighbours of the images `x` of the parents
in `P` and of every seed entry outside row `a`. -/
def supply (G : SimpleGraph X) (z : I → Fin s → X) (a : I) (P : Finset V)
    (x : V → X) : Finset X :=
  univ.filter fun y => (∀ i, a ≠ i → ∀ b, G.Adj y (z i b)) ∧ ∀ u ∈ P, G.Adj y (x u)

omit [DecidableEq X] in
/-- By `Finset.mem_filter`, a value belongs to the supply exactly when it satisfies
both the other-row and parent adjacency requirements. -/
lemma mem_supply {G : SimpleGraph X} {z : I → Fin s → X} {a : I} {P : Finset V}
    {x : V → X} {y : X} :
    y ∈ supply G z a P x ↔ (∀ i, a ≠ i → ∀ b, G.Adj y (z i b)) ∧
      ∀ u ∈ P, G.Adj y (x u) := by simp [supply]

open Classical in
/-- The deficit of the good positions in `B`, charged only if each parent image
is adjacent to every seed in row `a`. Positions `f` are mapped to values by `σ`. -/
def cost (G : SimpleGraph X) (z : I → Fin s → X) (a : I) (P : Finset V) (B : Finset X)
    (σ : Perm X) (f : V → X) : ℝ :=
  if ∀ u ∈ P, ∀ b, G.Adj (z a b) (σ (f u)) then
    deficit B (available B σ (supply G z a P (σ ∘ f))) else 0

variable {G : SimpleGraph X} {z : I → Fin s → X} {a : I} {P : Finset V} {B : Finset X}
  {σ : Perm X} {f g : V → X}

/-- The cost is nonnegative for every assignment, including incompatible ones. -/
lemma cost_nonneg (G : SimpleGraph X) (z : I → Fin s → X) (a : I) (P : Finset V)
    (B : Finset X) (σ : Perm X) (f : V → X) : 0 ≤ cost G z a P B σ f := by
  unfold cost
  split
  · exact deficit_nonneg _ _
  · exact le_rfl

omit [DecidableEq X] in
private lemma supply_congr (h : ∀ u ∈ P, f u = g u) :
    supply G z a P f = supply G z a P g := by
  ext x
  simp only [mem_supply]
  exact and_congr_right fun _ => forall_congr' fun u =>
    forall_congr' fun hu => by rw [h u hu]

/-- The cost depends only on the assigned parent positions. -/
lemma cost_congr (h : ∀ u ∈ P, f u = g u) :
    cost G z a P B σ f = cost G z a P B σ g := by
  have he : ∀ u ∈ P, (σ ∘ f) u = (σ ∘ g) u := fun u hu => congrArg σ (h u hu)
  have hi : (∀ u ∈ P, ∀ b, G.Adj (z a b) (σ (f u))) ↔
      ∀ u ∈ P, ∀ b, G.Adj (z a b) (σ (g u)) :=
    forall_congr' fun u => forall_congr' fun hu => by rw [h u hu]
  simp only [cost, supply_congr (G := G) (z := z) (a := a) he]
  split_ifs <;> first | rfl | tauto

private lemma stable_supply (disj : ∀ u ∈ P, f u ∉ B) (σ : Perm X) (i : X) (hi : i ∈ B)
    (j : X) (hj : σ j ∈ supply G z a P (σ ∘ f)) :
    supply G z a P ((σ * swap i j) ∘ f) = supply G z a P (σ ∘ f) := by
  apply supply_congr
  intro u hu
  have h₁ : f u ≠ i := fun e => disj u hu (e.symm ▸ hi)
  have h₂ : f u ≠ j := fun e => ((mem_supply.mp hj).2 u hu).ne (congrArg σ e.symm)
  simp [swap_apply_of_ne_of_ne h₁ h₂]

variable [DecidableEq I]

omit [DecidableEq X] in
private lemma other_rows (y : Fin s → X) :
    supply G (update z a y) a P f = supply G z a P f := by
  ext x
  simp only [mem_supply]
  exact and_congr_left_iff.mpr fun _ => forall_congr' fun i =>
    forall_congr' fun h => by rw [update_of_ne (Ne.symm h)]

omit [DecidableEq X] in
/-- Resample a row by the full-product identity `GraphLimits.sum_sum_update`. -/
private lemma row_average [Fintype I] [Nonempty X] (a : I) (F : (I → Fin s → X) → ℝ) :
    (𝔼 z, 𝔼 y, F (update z a y)) = 𝔼 z, F z := by
  simp_rw [expect_eq_sum_div_card, div_eq_mul_inv, ← sum_mul, card_univ]
  rw [GraphLimits.sum_sum_update]
  have h : (Fintype.card (Fin s → X) : ℝ) ≠ 0 := by positivity
  field_simp

omit [Fintype X] in
private lemma deficit_one (hb : B.Nonempty) (Y : Finset X) :
    1 ≤ deficit B (available B σ Y) := by
  unfold deficit
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast max_le (card_pos.mpr hb) (card_filter_le _ _)

private lemma row_bound (hb : B.Nonempty) {q : ℕ} (hq : 0 < q) (hqs : q ≤ s)
    (G : SimpleGraph X) (z : I → Fin s → X) (a : I) (P : Finset V)
    (σ : Perm X) (f : V → X) :
    (𝔼 y : Fin s → X, seedWeight G (update z a y) *
      cost G (update z a y) a P B σ f ^ q) ≤
      (((supply G z a P (σ ∘ f)).card / (Fintype.card X : ℝ)) *
        deficit B (available B σ (supply G z a P (σ ∘ f)))) ^ s := by
  classical
  let Y := supply G z a P (σ ∘ f)
  let d := deficit B (available B σ Y)
  let U := Fintype.piFinset fun _ : Fin s => Y
  calc
    _ ≤ 𝔼 y : Fin s → X, if y ∈ U then d ^ s else 0 := by
      refine expect_le_expect fun y _ => ?_
      have hd : 1 ≤ d := deficit_one hb _
      have hd' := pow_nonneg (zero_le_one.trans hd) s
      unfold cost seedWeight
      split_ifs with hx h hy
      all_goals try solve | simp [zero_pow hq.ne', hd']
      · rw [other_rows, one_mul]
        exact pow_le_pow_right₀ hd hqs
      · exfalso
        apply hy
        refine Fintype.mem_piFinset.mpr fun b => mem_supply.mpr ⟨?_, ?_⟩
        · intro i hi c
          simpa [update_of_ne hi.symm] using hx a i hi b c
        · intro u hu
          simpa using h u hu b
    _ = _ := by
      rw [expect_eq_sum_div_card, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        card_univ, Fintype.card_pi_const, Fintype.card_piFinset_const]
      push_cast
      change (Y.card : ℝ) ^ s * d ^ s / (Fintype.card X : ℝ) ^ s =
        ((Y.card / (Fintype.card X : ℝ)) * d) ^ s
      rw [mul_pow, div_pow, div_mul_eq_mul_div]

/-- Fix any nonempty reservoir and any assignment of parent positions outside it.
For a seed with row length `s` and any `0 < q ≤ s`, the mean `q`-th cost moment
weighted by the cross-edge indicator, averaged over both the uniform seed and a
uniform permutation of the finite nonempty host, is at most `(2 ^ s) ^ s`.
Parent positions need not be distinct. -/
theorem reference_bound [Fintype I] [Nonempty X] (hb : B.Nonempty)
    (disj : ∀ u ∈ P, f u ∉ B) {q : ℕ} (hq : 0 < q) (hqs : q ≤ s)
    (G : SimpleGraph X) (a : I) :
    (𝔼 z : I → Fin s → X, 𝔼 σ : Perm X, seedWeight G z * cost G z a P B σ f ^ q) ≤
      ((2 : ℝ) ^ s) ^ s := by
  rw [← row_average a]
  refine expect_le univ_nonempty fun z _ => ?_
  rw [expect_comm]
  exact (expect_le_expect fun σ _ => row_bound hb hq hqs G z a P σ f).trans
    (reservoir_moment (G := fun σ => supply G z a P (σ ∘ f)) (stable_supply disj) s)

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
