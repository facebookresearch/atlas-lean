/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Resolution modularity of a weighted graph partition

A labeling determines the partition into its nonempty fibers. We sum over ordered pairs:
a diagonal entry occurs once in its vertex's degree, and a symmetric off-diagonal entry
occurs twice in the total mass. The resolution multiplies the degree-product null term,
not the observed weight. Neither an optimizer nor a preferred partition scale is assumed.

Source form: with adjacency `A`, degrees `k` and `2m = ∑ᵢⱼ Aᵢⱼ` (here `M`), the resolution
modularity of Reichardt and Bornholdt is `Q = (1/2m) ∑ᵢⱼ (Aᵢⱼ − γ kᵢ kⱼ / 2m) δ(cᵢ, cⱼ)`, and
`γ = 1` gives the modularity of Newman and Girvan (J. Reichardt and S. Bornholdt, Phys. Rev. E 74
(2006) 016110; M. E. J. Newman and M. Girvan, Phys. Rev. E 69 (2004) 026113). Luecken and Theis
(Mol. Syst. Biol. 15 (2019) e8746, Clustering) apply it to single-cell neighbourhood graphs.
The weighted block-sum and merge identities here are consequences proved in this module.
-/

@[expose] public section

namespace ResolutionModularity

open Finset

/-- A finite undirected network: nonnegative rational weights `w i j = w j i ≥ 0`, diagonal
weights allowed, with positive total mass `∑ᵢ ∑ⱼ w i j > 0` over all ordered pairs. Individual
vertices can still have degree zero. -/
structure Network (V : Type*) [Fintype V] where
  weight : V → V → ℚ
  symmetric : ∀ i j, weight i j = weight j i
  nonneg : ∀ i j, 0 ≤ weight i j
  positive : 0 < ∑ i, ∑ j, weight i j

variable {V L : Type*} [Fintype V]

/-- The block with label `a`, empty when the label is unused. -/
def fiber [DecidableEq L] (c : V → L) (a : L) : Finset V :=
  univ.filter fun i => c i = a

namespace Network

/-- Row sum of weights, including the diagonal. -/
def degree (G : Network V) (i : V) : ℚ := ∑ j, G.weight i j

/-- Total ordered weight, the sum of all vertex degrees. -/
def mass (G : Network V) : ℚ := ∑ i, G.degree i

/-- Sum of the degrees in a set of vertices. -/
def volume (G : Network V) (s : Finset V) : ℚ := ∑ i ∈ s, G.degree i

/-- Ordered weight from `s` to `t`. For disjoint sets this counts just one direction. -/
def between (G : Network V) (s t : Finset V) : ℚ := ∑ i ∈ s, ∑ j ∈ t, G.weight i j

/-- The excess weight of an ordered pair at resolution `γ > 0`: `eᵢⱼ = wᵢⱼ − γ dᵢ dⱼ / M`, where
`dᵢ` is the row sum of `i` and `M = ∑ᵢ dᵢ`. -/
def excess (G : Network V) (γ : {q : ℚ // 0 < q}) (i j : V) : ℚ :=
  G.weight i j - γ.val / G.mass * G.degree i * G.degree j

/-- **Resolution modularity.** For a labeling `c`, `Q = (∑ eᵢⱼ) / M`, the sum over the ordered
pairs `(i, j)` with `cᵢ = cⱼ` of the excess weights `eᵢⱼ = wᵢⱼ − γ dᵢ dⱼ / M`, where `dᵢ` is the
row sum of `i` and `M = ∑ᵢ dᵢ > 0`.

Source form: with adjacency `A`, degrees `k` and `2m = ∑ᵢⱼ Aᵢⱼ` (here `M`), the resolution
modularity of Reichardt and Bornholdt is `Q = (1/2m) ∑ᵢⱼ (Aᵢⱼ − γ kᵢ kⱼ / 2m) δ(cᵢ, cⱼ)`, and
`γ = 1` gives the modularity of Newman and Girvan (J. Reichardt and S. Bornholdt, Phys. Rev. E 74
(2006) 016110; M. E. J. Newman and M. Girvan, Phys. Rev. E 69 (2004) 026113). Luecken and Theis
(Mol. Syst. Biol. 15 (2019) e8746, Clustering) apply it to single-cell neighbourhood graphs. -/
def score [DecidableEq L] (G : Network V) (γ : {q : ℚ // 0 < q}) (c : V → L) : ℚ :=
  (∑ i, ∑ j, if c i = c j then G.excess γ i j else 0) / G.mass

private theorem rectangle_excess (G : Network V) (γ : {q : ℚ // 0 < q}) (s t : Finset V) :
    (∑ i ∈ s, ∑ j ∈ t, G.excess γ i j) =
      G.between s t - γ.val / G.mass * G.volume s * G.volume t := by
  simp only [excess, between, volume, sum_sub_distrib, ← mul_sum, ← sum_mul]

private theorem rectangle_fiber [DecidableEq L] (c : V → L) (a b : L) (f : V → V → ℚ) :
    (∑ i ∈ fiber c a, ∑ j ∈ fiber c b, f i j) =
      ∑ i, ∑ j, if c i = a ∧ c j = b then f i j else 0 := by
  simp only [fiber, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c i = a <;> simp [h]

private theorem sum_common_label [Fintype L] [DecidableEq L] (x y : L) (z : ℚ) :
    (∑ a : L, if x = a ∧ y = a then z else 0) = if x = y then z else 0 := by
  by_cases h : x = y
  · subst y
    simp
  · have h' (a : L) : ¬ (x = a ∧ y = a) := fun p => h (p.1.trans p.2.symm)
    simp [h, h']

private theorem sum_fibers [Fintype L] [DecidableEq L] (c : V → L) (f : V → V → ℚ) :
    (∑ a : L, ∑ i ∈ fiber c a, ∑ j ∈ fiber c a, f i j) =
      ∑ i, ∑ j, if c i = c j then f i j else 0 := by
  simp_rw [rectangle_fiber]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_common_label (c i) (c j) (f i j)

/-- **Block expression for resolution modularity.** Summed over all labels `a` of a finite
label type, `Q = ∑ₐ (W(Aₐ, Aₐ) / M − γ (vol(Aₐ) / M)²)`, where `Aₐ` is the fiber of `a`, `W` is
the ordered weight between two vertex sets and `vol` is the sum of degrees. This identity is a
consequence proved here, not a statement of the cited sources. -/
theorem score_eq_sum_blocks [Fintype L] [DecidableEq L] (G : Network V)
    (γ : {q : ℚ // 0 < q}) (c : V → L) :
    G.score γ c = ∑ a : L, (G.between (fiber c a) (fiber c a) / G.mass -
      γ.val * (G.volume (fiber c a) / G.mass) ^ 2) := by
  unfold score
  rw [← sum_fibers c (G.excess γ), div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [rectangle_excess]
  simp only [div_eq_mul_inv]
  ring

/-- The all-in-one partition has score `1 - γ`, including in the presence of loops. -/
theorem score_const [DecidableEq L] (G : Network V) (γ : {q : ℚ // 0 < q}) (a : L) :
    G.score γ (fun _ => a) = 1 - γ.val := by
  have hD : G.mass ≠ 0 := ne_of_gt G.positive
  calc
    G.score γ (fun _ => a) = (∑ i : V, ∑ j : V, G.excess γ i j) / G.mass := by
      simp [score]
    _ = (G.mass - γ.val / G.mass * G.mass * G.mass) / G.mass :=
      congrArg (fun z : ℚ => z / G.mass) (rectangle_excess G γ univ univ)
    _ = 1 - γ.val := by field_simp [hD]

/-- The singleton partition has score `Q = (∑ᵢ (wᵢᵢ − γ dᵢ² / M)) / M`. -/
theorem score_singletons [DecidableEq V] (G : Network V) (γ : {q : ℚ // 0 < q}) :
    G.score γ id = (∑ i, (G.weight i i - γ.val / G.mass * G.degree i * G.degree i)) /
      G.mass := by
  simp [score, excess]

/-- At a fixed partition, increasing resolution cannot increase modularity. Only the
within-block null term varies; neither the weights nor the degrees change. -/
theorem score_antitone [DecidableEq L] (G : Network V) (c : V → L) :
    Antitone (fun γ : {q : ℚ // 0 < q} => G.score γ c) := by
  intro γ δ h
  have hD : 0 ≤ G.mass := le_of_lt G.positive
  have hd (i : V) : 0 ≤ G.degree i := sum_nonneg fun j _ => G.nonneg i j
  have hcoef : γ.val / G.mass ≤ δ.val / G.mass :=
    div_le_div_of_nonneg_right (show γ.val ≤ δ.val from h) hD
  change G.score δ c ≤ G.score γ c
  unfold score
  refine div_le_div_of_nonneg_right ?_ hD
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hpair : G.excess δ i j ≤ G.excess γ i j := sub_le_sub_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (hd i)) (hd j)) _
  by_cases hij : c i = c j
  · simpa [hij] using hpair
  · simp [hij]

private theorem between_comm (G : Network V) (s t : Finset V) : G.between s t = G.between t s := by
  unfold between
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => G.symmetric i j

private theorem merge_mask [DecidableEq L] {a b : L} (hab : a ≠ b) (x y : L) (z : ℚ) :
    (if (if x = b then a else x) = (if y = b then a else y) then z else 0) =
      (if x = y then z else 0) + (if x = a ∧ y = b then z else 0) +
        (if x = b ∧ y = a then z else 0) := by
  by_cases hx : x = b <;> by_cases hy : y = b <;> simp_all [eq_comm]

/-- **Merge gain.** For distinct labels `a` and `b`, with fibers `A` and `B` and total ordered
weight `M`, relabeling `b` as `a` changes the score by `2/M · (W(A, B) − γ vol(A) vol(B) / M)`.
This identity is a consequence proved here, not a statement of the cited sources. -/
theorem score_merge_sub [DecidableEq L] (G : Network V) (γ : {q : ℚ // 0 < q})
    (c : V → L) (a b : L) (hab : a ≠ b) :
    G.score γ (fun i => if c i = b then a else c i) - G.score γ c =
      2 / G.mass * (G.between (fiber c a) (fiber c b) -
        γ.val / G.mass * G.volume (fiber c a) * G.volume (fiber c b)) := by
  simp only [score, merge_mask hab, sum_add_distrib]
  rw [← rectangle_fiber c a b (G.excess γ), ← rectangle_fiber c b a (G.excess γ),
    rectangle_excess, rectangle_excess, G.between_comm (fiber c b) (fiber c a)]
  simp only [div_eq_mul_inv]
  ring

/-- A block of volume zero sends no weight anywhere, even if it contains vertices. -/
theorem between_eq_zero_of_volume_eq_zero (G : Network V) (s t : Finset V)
    (hs : G.volume s = 0) : G.between s t = 0 := by
  classical
  refine le_antisymm ?_ (sum_nonneg fun i _ => sum_nonneg fun j _ => G.nonneg i j)
  rw [← hs]
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ t)
    (fun j _ _ => G.nonneg i j)

/-- For distinct labels `a` and `b`, moving `b` to `a` preserves the score if the `a`-fiber has
volume zero. -/
theorem score_merge_zero_volume [DecidableEq L] (G : Network V) (γ : {q : ℚ // 0 < q})
    (c : V → L) (a b : L) (hab : a ≠ b) (ha : G.volume (fiber c a) = 0) :
    G.score γ (fun i => if c i = b then a else c i) = G.score γ c := by
  apply sub_eq_zero.mp
  rw [G.score_merge_sub γ c a b hab, G.between_eq_zero_of_volume_eq_zero _ _ ha, ha]
  ring

end Network
end ResolutionModularity
