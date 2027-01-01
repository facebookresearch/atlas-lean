/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.WeightedSplitRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anchored quartet distances and the coalescent logarithm

The two-anchor matrix, its sums and its normalized maximum are defined on weighted split
trees. The logarithm identities concern the matching and discordant quartet probability
formulas, not their derivation from a gene-tree law.

Source: E. Sayyari and S. Mirarab, Definitions 1–2, Equations (1)–(7) and Lemma 1
(not read; unverified).
-/

public section

namespace Domains.Biology.Phylogenetics.AnchoredQuartet

open Finset Phylogenetics.Supertree

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Internal path length on a four-leaf set `Q`. In the restricted tree each internal edge
has two sides of size two. An unresolved quartet has length zero. For arbitrary `Q` this
returns half the sum of the restricted lengths on its two-element sides. -/
def quartetSpan (T : SplitTree X) (Q : Finset X) : ℝ :=
  (∑ B ∈ (univ : Finset Q).powersetCard 2, (T.restrict Q).val B) / 2

/-- With distinct anchors `u,v` and distinct remaining leaves `a,b`, the two-anchor distance
is `β - f τ` when the restricted tree has a positive split `ab|uv`, and `β + α τ` otherwise,
where `τ` is the quartet's internal length. Diagonal entries are zero.

Source: Sayyari and Mirarab, Definitions 1–2 (not read; unverified). -/
def anchorEntry (T : SplitTree X) (α β : ℝ) (f : ℝ → ℝ) (u v a b : X) : ℝ :=
  let Q : Finset X := {a, b, u, v}
  if a = b then 0
  else if 0 < (T.restrict Q).val (SplitTree.traceSide Q {a, b}) then β - f (quartetSpan T Q)
  else β + α * quartetSpan T Q

/-- With `v` fixed, sum the entries `D u v a b` over all other anchors outside `{a,b,v}`.

Source: Sayyari and Mirarab, Equations (1)–(7) (not read; unverified). -/
def anchorSum (D : X → X → X → X → ℝ) (v a b : X) : ℝ :=
  ∑ u ∈ univ \ {a, b, v}, D u v a b

/-- Sum over ordered pairs of distinct anchors outside `{a,b}`. Empty sums are zero.

Source: Sayyari and Mirarab, Equations (1)–(7) (not read; unverified). -/
def allAnchorSum (D : X → X → X → X → ℝ) (a b : X) : ℝ :=
  ∑ v ∈ univ \ {a, b}, anchorSum D v a b

/-- Maximum of zero and all normalized entries `(D u v a b - β) / α` for distinct anchors
outside `{a,b}`. In particular the maximum is zero if no such pair exists. The intended
scale `α` is positive; division by zero in the total formula gives zero.

Source: Sayyari and Mirarab, Theorem 2 (not read; unverified). -/
def anchorMax (α β : ℝ) (D : X → X → X → X → ℝ) (a b : X) : ℝ :=
  let L := univ \ ({a, b} : Finset X)
  let values := L.offDiag.image fun p => (D p.1 p.2 a b - β) / α
  (insert 0 values).max' ⟨0, mem_insert_self _ _⟩

/-- The matching-quartet discount `log (3 - 2 exp (-τ))` at coalescent length `τ`.

Source: Sayyari and Mirarab, Lemma 1 (not read; unverified). -/
def mscTransform (τ : ℝ) : ℝ := Real.log (3 - 2 * Real.exp (-τ))

/-- The coalescent discount is strictly increasing on positive lengths and takes values
strictly between zero and `log 3` there. -/
theorem mscTransform_spec : StrictMonoOn mscTransform (Set.Ioi 0) ∧
    ∀ τ : ℝ, 0 < τ → 0 < mscTransform τ ∧ mscTransform τ < Real.log 3 := by
  have bound (τ : ℝ) (h : 0 < τ) : 1 < 3 - 2 * Real.exp (-τ) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos h)]
  constructor
  · intro x hx y _ hxy
    apply Real.log_lt_log (lt_trans zero_lt_one (bound x hx))
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
  · intro τ hτ
    exact ⟨Real.log_pos (bound τ hτ), Real.log_lt_log (lt_trans zero_lt_one (bound τ hτ))
      (sub_lt_self _ (mul_pos (by norm_num) (Real.exp_pos _)))⟩

/-- At nonnegative quartet length `τ`, the negative log of the matching probability
`1 - (2/3) exp (-τ)` is `log 3 - log (3 - 2 exp (-τ))`; for either discordant probability
`(1/3) exp (-τ)` it is `log 3 + τ`.

Source: Sayyari and Mirarab, Lemma 1 (not read; unverified). -/
theorem neg_log_quartet (τ : ℝ) (hτ : 0 ≤ τ) :
    -Real.log (1 - 2 / 3 * Real.exp (-τ)) = Real.log 3 - mscTransform τ ∧
    -Real.log (1 / 3 * Real.exp (-τ)) = Real.log 3 + τ := by
  have h : 0 < 3 - 2 * Real.exp (-τ) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ)]
  constructor
  · rw [show 1 - 2 / 3 * Real.exp (-τ) = (3 - 2 * Real.exp (-τ)) / 3 by ring,
      Real.log_div h.ne' (by norm_num), neg_sub, mscTransform]
  · rw [show 1 / 3 * Real.exp (-τ) = Real.exp (-τ) / 3 by ring,
      Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, neg_sub, sub_neg_eq_add]

/-- For `a ≠ b` the two-anchor entry with scale one, offset `log 3` and the coalescent
discount equals the negative log of the matching or discordant formula selected by the
restricted split. Only four distinct labels describe a gene quartet.

Source: Sayyari and Mirarab, Lemma 1 (not read; unverified). -/
theorem anchorEntry_eq_neg_log (T : SplitTree X) (u v a b : X) (hab : a ≠ b) :
    let Q : Finset X := {a, b, u, v}
    let τ := quartetSpan T Q
    anchorEntry T 1 (Real.log 3) mscTransform u v a b =
      -Real.log (if 0 < (T.restrict Q).val (SplitTree.traceSide Q {a, b}) then
        1 - 2 / 3 * Real.exp (-τ) else 1 / 3 * Real.exp (-τ)) := by
  intro Q τ
  have hτ : 0 ≤ τ := div_nonneg (sum_nonneg fun B _ => (T.restrict Q).property.1 B)
    (by norm_num)
  obtain ⟨h₁, h₂⟩ := neg_log_quartet τ hτ
  simp only [anchorEntry, ite_eq_right hab, one_mul]
  split <;> first | exact h₁.symm | exact h₂.symm

end

end Domains.Biology.Phylogenetics.AnchoredQuartet
