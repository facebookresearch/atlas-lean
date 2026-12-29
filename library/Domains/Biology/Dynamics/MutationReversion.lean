/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Card
public import MathlibExt.Probability.BranchingProcess.Binary
import MathlibExt.Combinatorics.Enumerative.CatalanParity
import Mathlib.Tactic.Ring

/-!
# Binary Galton–Watson trees with mutation and reversion

In discrete time `BinaryTree.nil` represents a terminal individual and each internal node a
split. Left children have type zero; right children have their parent's type plus one.
`numNodes` counts the nonzero-type individuals other than the root. We keep the masses of
finite trees without renormalizing: the missing mass belongs to infinite trees.

In continuous time the observation horizon, not a Bernoulli trial, stops each branch. We count
splits using the lifetimes along binary addresses, without assuming uniformity of shapes.

## References

* [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
  (author manuscript dated 31 December 2025,
  §§2.1–2.2 and 3.1)][huangPrivault2026binary] (not read; unverified)
-/

public section

namespace Domains.Biology.Dynamics.MutationReversion

open BinaryTree MathlibExt.Probability.GaltonWatson

/-- Mass of a finite ordered shape: the product of the masses of zero offspring at leaves and
of two at splits under `binaryOffspring p`. For `0 ≤ p ≤ 1` this is the probability of exactly
this shape. Outside `[0,1]` the factors are the nonnegative parts of `1-p` and `p`, not
probabilities.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§2.1, p. 4, independent offspring)][huangPrivault2026binary] (not read; unverified) -/
noncomputable def shapeWeight (p : ℝ) : BinaryTree Unit → ℝ
  | .nil => (binaryOffspring p).real {0}
  | .node _ l r => (binaryOffspring p).real {2} * shapeWeight p l * shapeWeight p r

/-- Total mass of shapes with `m` splits. For `0 ≤ p ≤ 1` this is the probability of `S = m`,
where `S` counts positive-type individuals other than the root. The total progeny on this
event is `1 + 2m`. This sum does not condition on finiteness.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§2.1, pp. 4–5, (2.2))][huangPrivault2026binary] (not read; unverified) -/
noncomputable def splitMass (p : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ treesOfNumNodesEq m, shapeWeight p t

/-- Number of type-`k` individuals other than the root in a finite shape started at type `j`.
At a split count the two children (types `0` and `j+1`), then their descendants. For `k ≥ 1`
this counts mutants of that type; `k = 0` counts their zero-type twins across all splits.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§2.1, marking rules i–ii, and §2.2, pp. 4–5)][huangPrivault2026binary] (not read; unverified) -/
def typeCount (k : ℕ) : ℕ → BinaryTree Unit → ℕ
  | _, .nil => 0
  | j, .node _ l r =>
      (if k = 0 then 1 else 0) + (if k = j + 1 then 1 else 0) +
        typeCount k 0 l + typeCount k (j + 1) r

variable {p : ℝ}

/-- For `0 ≤ p ≤ 1` and `q = 1-p`, a finite ordered shape with `m` internal nodes has mass
`q (pq)^m`.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§2.1, pp. 4–5, offspring model)][huangPrivault2026binary] (not read; unverified) -/
theorem shapeWeight_eq (hp : p ∈ Set.Icc 0 1) (t : BinaryTree Unit) :
    shapeWeight p t = (1 - p) * (p * (1 - p)) ^ t.numNodes := by
  induction t with
  | nil =>
    simp [shapeWeight, MeasureTheory.measureReal_def, binaryOffspring_apply_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  | node _ l r hl hr =>
    rw [shapeWeight, MeasureTheory.measureReal_def, binaryOffspring_apply_two,
      ENNReal.toReal_ofReal hp.1, hl, hr, numNodes, pow_succ, pow_add]
    ring

/-- For `0 ≤ p ≤ 1`, the probability of exactly `m` splits is `q (pq)^m Cₘ`, with `q = 1-p`
and `Cₘ` the `m`th Catalan number. At `p = 0` all mass is at `m = 0`; at `p = 1` each
finite count has mass zero. The convention is `0^0 = 1`.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(Proposition 2.1, (2.2))][huangPrivault2026binary] (not read; unverified) -/
theorem splitMass_eq (hp : p ∈ Set.Icc 0 1) (m : ℕ) :
    splitMass p m = (1 - p) * (p * (1 - p)) ^ m * catalan m := by
  calc
    _ = ∑ _t ∈ treesOfNumNodesEq m, (1 - p) * (p * (1 - p)) ^ m := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [shapeWeight_eq hp, mem_treesOfNumNodesEq.mp ht]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, treesOfNumNodesEq_card_eq_catalan, mul_comm]

/-- For `0 < p < 1` every finite split count has positive probability.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(Proposition 2.1, (2.2))][huangPrivault2026binary] (not read; unverified) -/
theorem splitMass_pos (hp : p ∈ Set.Ioo 0 1) (m : ℕ) : 0 < splitMass p m := by
  rw [splitMass_eq (Set.Ioo_subset_Icc_self hp)]
  have hq := sub_pos.mpr hp.2
  exact mul_pos (mul_pos hq (pow_pos (mul_pos hp.1 hq) _))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (MetaMathlibExt.catalan_ne_zero m)))

/-- In discrete time, for `0 < p < 1`, conditional on `m` splits each ordered shape with that
many splits has probability `1/Cₘ`.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§2.1, offspring model and (2.2))][huangPrivault2026binary] (not read; unverified) -/
theorem conditional_shapeWeight (hp : p ∈ Set.Ioo 0 1) {m : ℕ} {t : BinaryTree Unit}
    (ht : t ∈ treesOfNumNodesEq m) :
    shapeWeight p t / splitMass p m = 1 / (catalan m : ℝ) := by
  have hc : (catalan m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (MetaMathlibExt.catalan_ne_zero m)
  have hp' := Set.Ioo_subset_Icc_self hp
  rw [div_eq_div_iff (splitMass_pos hp m).ne' hc, shapeWeight_eq hp',
    mem_treesOfNumNodesEq.mp ht, splitMass_eq hp', one_mul]

/-- With `0 < p < 1`, root type `j` and `m` splits, the conditional probability of prescribed
counts `x` of types `1,…,n+1` is the number of matching shapes divided by `Cₘ`, independent of
`p`. Counts of types above `n+1` are unrestricted.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§§2.1–2.2, model and Theorem 2.2)][huangPrivault2026binary] (not read; unverified) -/
theorem conditional_typeCounts (hp : p ∈ Set.Ioo 0 1) (j m : ℕ) {n : ℕ} (x : Fin (n + 1) → ℕ) :
    let matching := (treesOfNumNodesEq m).filter fun t =>
      ∀ i : Fin (n + 1), typeCount (i.val + 1) j t = x i
    (∑ t ∈ matching, shapeWeight p t / splitMass p m) = (matching.card : ℝ) / catalan m := by
  intro matching
  calc
    _ = ∑ _t ∈ matching, 1 / (catalan m : ℝ) :=
      Finset.sum_congr rfl fun _ ht => conditional_shapeWeight hp (Finset.mem_filter.mp ht).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- Number of splits strictly before `t` for lifetimes `τ` indexed by binary paths, with `[]`
the root. Each prefix, including the path itself, must have finished before `t`; its finish
time is the sum of the lifetimes on its own prefixes. The count can be infinite. It counts
positive-type children and excludes the initial individual of any type.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§3.1, pp. 12–13, lifetime and marking rules)][huangPrivault2026binary] (not read; unverified) -/
noncomputable def yuleCount (t : ℝ) (τ : List Bool → ℝ) : ℕ∞ :=
  {w : List Bool | ∀ v ∈ w.inits, (v.inits.map τ).sum < t}.encard

end Domains.Biology.Dynamics.MutationReversion
