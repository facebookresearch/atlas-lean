/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.SupportIdealCube.CountableCompact
public import MathlibExt.Topology.Compactification.SupportIdealCube.Comparison
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# The classical sigma-product and an ideal separating the two criteria
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

@[expose]
def countableSupports (A : Type*) : Order.Ideal (Set A) where
  carrier := {D | D.Countable}
  lower' := fun _ _ sub h => h.mono sub
  nonempty' := ⟨∅, countable_empty⟩
  directed' := fun D h E k => ⟨D ∪ E, h.union k, subset_union_left, subset_union_right⟩

/-- **The Boolean sigma-product is countably compact and has the cube as its Stone–Čech
compactification.** For the ideal of countable coordinate sets, the subspace of countably
supported Boolean functions is countably compact. The canonical map from its Stone–Čech
compactification to the full cube, extending the inclusion, is a homeomorphism and sends
the image of each point under the unit map to that point's bit function.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The countable-support specialization is classical; that passage does not state it. -/
theorem sigma_product (ι : Type*) : let J := countableSupports ι
    CountablyCompactSpace {x : ι → Bool // x ⁻¹' {true} ∈ J} ∧ IsHomeomorph (comparison J) ∧
    ∀ p : {x : ι → Bool // x ⁻¹' {true} ∈ J}, comparison J (stoneCechUnit p) = p.val := by
  let J := countableSupports ι
  have all : AdmitsCountable J := fun _ h => h
  have fin : AdmitsFinite J := fun _ h => h.countable
  exact ⟨countably_compact (fun _ h => countable_iUnion h),
    (comparison_criterion fin).2.2.mpr all, unit_value⟩

abbrev heavy (D : Set (ℕ × ℝ)) : Set ℕ := {n | ¬ ((Prod.mk n) ⁻¹' D).Countable}

@[expose]
def rowIdeal : Order.Ideal (Set (ℕ × ℝ)) where
  carrier := {D | (heavy D).Finite}
  lower' := by
    intro D E sub h; exact h.subset fun n hn => fun cnt => hn (cnt.mono (preimage_mono sub))
  nonempty' := by
    refine ⟨∅, ?_⟩; change (heavy ∅).Finite; simp [heavy]
  directed' := by
    intro D h E k; refine ⟨D ∪ E, (h.union k).subset ?_, subset_union_left, subset_union_right⟩
    intro n hn; by_contra no
    have ne := not_or.mp (show ¬ (n ∈ heavy D ∨ n ∈ heavy E) from no)
    exact hn (show ((Prod.mk n) ⁻¹' (D ∪ E)).Countable from
      (not_not.mp ne.1).union (not_not.mp ne.2))

lemma row_all : AdmitsCountable rowIdeal := by
  intro D h; change (heavy D).Finite
  have empty : heavy D = ∅ := eq_empty_iff_forall_notMem.mpr fun n => not_not.mpr
    (h.preimage (Prod.mk_right_injective n))
  rw [empty]; exact finite_empty

private lemma row_failure : ¬ ClosedUnderUnions rowIdeal := by
  let s (n : ℕ) : Set (ℕ × ℝ) := {p | p.1 = n}
  have mem (n : ℕ) : s n ∈ rowIdeal := by
    apply (finite_singleton n).subset; intro k hk; by_contra ne
    have eq : (Prod.mk k) ⁻¹' s n = (∅ : Set ℝ) := by ext x; simp [s, show k ≠ n from ne]
    exact hk (eq ▸ countable_empty)
  have full : (⋃ n, s n) = univ := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p.1, rfl⟩
  have un : heavy univ = univ := by ext n; simp [heavy, not_countable_univ]
  intro h; have m := h s mem; rw [full] at m; change (heavy univ).Finite at m
  rw [un] at m; exact infinite_univ m

/-- **The row ideal separates the Stone–Čech and countable compactness criteria.**
On $\mathbb N\times\mathbb R$, allow those supports for which only finitely many rows are
uncountable. The canonical comparison from the Stone–Čech compactification is a homeomorphism,
every continuous real observation has bounded range, but the supported space is not countably
compact.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem separating_example : let J := rowIdeal
    IsHomeomorph (comparison J) ∧ (∀ f : C({x : ℕ × ℝ → Bool // x ⁻¹' {true} ∈ J}, ℝ),
    Bornology.IsBounded (range f)) ∧
    ¬ CountablyCompactSpace {x : ℕ × ℝ → Bool // x ⁻¹' {true} ∈ J} := by
  have fin : AdmitsFinite rowIdeal := fun S h => row_all S h.countable
  exact ⟨(comparison_criterion fin).2.2.mpr row_all, (bounded_criterion fin).mpr row_all,
    fun h => row_failure (countable_unions h)⟩

end Topology.SupportIdealCube
