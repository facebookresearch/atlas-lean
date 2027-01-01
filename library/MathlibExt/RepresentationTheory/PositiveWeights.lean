/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.WeightStrings

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Root order on integral weights

The order depends on a choice of positive roots. `PositiveWeights.rules` constructs it
locally and restricts it to the dominant weights for the same choice.
-/

@[expose] public section

namespace PositiveWeights

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The type of all integral weights of a real root pairing, the elements of
`WeightStrings.lattice P`. -/
def weights := ↥(WeightStrings.lattice P)

/-- The integral weights of a real root pairing `P` that pair nonnegatively with every
coroot indexed by `pos`. These are the dominant weights when `pos` indexes the positive roots. -/
def dominant (pos : Finset ι) := {x : weights P // ∀ i ∈ pos, 0 ≤ P.coroot' i x.val}

/-- For integral weights $x,y$ of a real root pairing `P`, `below P pos x y` means that
$y-x$ is a sum of the roots indexed by `pos` with nonnegative integer coefficients. -/
def below (pos : Finset ι) (x y : weights P) : Prop :=
  ∃ c : ι → ℕ, y.val - x.val = ∑ i ∈ pos, c i • P.root i

/-- **Root order on weights.** Let `P` be a finite reduced crystallographic root system over
the reals. Let `sep` be a linear functional nonzero on every root, with `pos` indexing exactly
the roots on which it is positive. There is a partial order on the weight lattice in which
$x \le y$ precisely when $y-x$ is a nonnegative integral combination of the positive roots.
Strict comparison means this condition holds and $x \ne y$. The dominant weights carry the
restriction of this strict order.

The assumptions `_finite`, `_system`, `_reduced` and `_cryst` retain the root system setting.
Regularity `_reg` excludes roots on the separating hyperplane. The order proof uses only
strict positivity on the selected roots, not these additional hypotheses.

Source: J. R. Stembridge,
[The partial order of dominant weights](https://websites.umich.edu/~jrs/papers/dominant.pdf),
Adv. Math. 136 (1998), 340–364: §0 (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (Finset.exists_ne_zero_of_sum_ne_zero,
Finset.sum_pos', PartialOrder.lift and lt_iff_le_and_ne)][mathlib-v4-36-0]. -/
theorem rules [_finite : Finite ι] [_system : P.IsRootSystem] [_reduced : P.IsReduced]
    [_cryst : P.IsCrystallographic] (pos : Finset ι) (sep : M →ₗ[ℝ] ℝ)
    (hpos : ∀ i, i ∈ pos ↔ 0 < sep (P.root i)) (_reg : ∀ i, sep (P.root i) ≠ 0) :
    ∃ _ord : PartialOrder (weights P),
      (∀ x y : weights P, x ≤ y ↔ ∃ c : ι → ℕ, y.val - x.val = ∑ i ∈ pos, c i • P.root i) ∧
      (∀ x y : weights P, x < y ↔ below P pos x y ∧ x ≠ y) ∧
      ∃ _d : PartialOrder (dominant P pos),
        ∀ x y : dominant P pos, x < y ↔ below P pos x.val y.val ∧ x.val ≠ y.val := by
  have strict {x y : weights P} (h : below P pos x y) (hne : x ≠ y) : sep x.val < sep y.val := by
    obtain ⟨c, hc⟩ := h
    have hsum : ∑ i ∈ pos, c i • P.root i ≠ 0 := by
      rw [← hc]
      exact sub_ne_zero.mpr fun e => hne (Subtype.ext e.symm)
    obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hci : c i ≠ 0 := fun e => hterm (by rw [e, zero_smul])
    rw [← sub_pos, ← map_sub, hc, map_sum]
    simp only [map_nsmul]
    exact Finset.sum_pos' (fun j hj => nsmul_nonneg ((hpos j).mp hj).le _)
      ⟨i, hi, nsmul_pos ((hpos i).mp hi) hci⟩
  let ord : PartialOrder (weights P) := {
    le := below P pos
    le_refl := fun x => ⟨fun _ => 0, by simp⟩
    le_trans := by
      rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨fun i => b i + a i, ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, ← hb, ← ha, sub_add_sub_cancel]
    le_antisymm := by
      intro x y hxy hyx
      by_contra hne
      exact (strict hxy hne).asymm (strict hyx (Ne.symm hne)) }
  let d : PartialOrder (dominant P pos) := PartialOrder.lift Subtype.val Subtype.val_injective
  refine ⟨ord, fun _ _ => Iff.rfl, fun _ _ => lt_iff_le_and_ne, d, ?_⟩
  intro x y
  exact (show x.val < y.val ↔ _ from lt_iff_le_and_ne)

end PositiveWeights
