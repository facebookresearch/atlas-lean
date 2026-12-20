/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes

/-!
# Replay a candidate order or exhibit a specific row gap

Read original matrix cells in the proposed order. A `1,0,1` witness in increasing
positions refutes this list independently of the subset recurrence. A list without such
a gap still must use every original ID exactly once to certify recognition.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset
variable {m n : ℕ}

-- The positions index the proposed order, not the original matrix columns.
/-- **Row and three positions witnessing a gap.** A `Gap m len` is a row index together with three
positions of a proposed order of length `len`.

Source: failure of the interval-of-ones condition. -/
abbrev Gap (m len : ℕ) := Fin m × Fin len × Fin len × Fin len

/-- **Literal one-zero-one obstruction in a proposed order.** `IsGap A l (r, i, j, k)` holds when
`i ≤ j ≤ k`, and row `r` has a one at the columns `l[i]` and `l[k]` and a zero at the column `l[j]`.

Source: negation of contiguous ones in one row. -/
@[expose] def IsGap (A : Fin m → Fin n → Bool) (l : List (Fin n)) (g : Gap m l.length) :=
  let (r,i,j,k) := g
  i ≤ j ∧ j ≤ k ∧ A r (l.get i) = true ∧ A r (l.get j) = false ∧ A r (l.get k) = true

private instance (A : Fin m → Fin n → Bool) (l : List (Fin n)) (g : Gap m l.length) :
    Decidable (IsGap A l g) := by unfold IsGap; infer_instance

-- This simple independent checker does not claim the linear running time of a row scan.
/-- **Find an offending row and positions without calling the optimizer.** `gap? A l` is the first
`g` with `IsGap A l g`, in lexicographic order of the row and the three positions, or `none` if
there is none.

Source: finite enumeration of the positional obstruction. -/
def gap? (A : Fin m → Fin n → Bool) (l : List (Fin n)) :=
  let ix := List.finRange l.length
  ((List.finRange m) ×ˢ (ix ×ˢ (ix ×ˢ ix))).find? (fun g => decide (IsGap A l g))

/-- **Exact obstruction test and soundness of every returned gap.** `gap? A l = none` exactly when
no `g` satisfies `IsGap A l g`, and every returned `g` satisfies it.

Source: completeness of the bounded row and position enumerations. -/
theorem gap_spec (A : Fin m → Fin n → Bool) (l : List (Fin n)) :
    (gap? A l = none ↔ ∀ g, ¬IsGap A l g) ∧ ∀ g, gap? A l = some g → IsGap A l g := by
  constructor
  · simp [gap?,List.find?_eq_none,List.mem_product]
  · intro g h; unfold gap? at h; have ok := List.find?_some h; exact of_decide_eq_true ok

/-- **Accept an original-ID order precisely if it is a permutation with no row gap.** `verify A l`
is true exactly when `l` has no repeated entry, contains every column, and `gap? A l = none`.

Source: direct witness replay for the unchanged matrix. -/
@[expose] def verify (A : Fin m → Fin n → Bool) (l : List (Fin n)) :=
  decide (l.Nodup ∧ l.toFinset = univ) && (gap? A l).isNone

-- Two columns with identical entries cannot impersonate each other in this certificate.
/-- **The direct verifier accepts exactly the full valid orders.** `verify A l` holds exactly when
`Valid (supports A) univ l`.

Source: equivalence of the positional condition and the subset residual invariant. -/
theorem verify_iff (A : Fin m → Fin n → Bool) (l : List (Fin n)) :
    verify A l ↔ Valid (supports A) univ l := by
  rw [verify,valid_univ]; simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,
    (gap_spec A l).1]; constructor
  · rintro ⟨⟨nd,ids⟩,no⟩; refine ⟨nd,ids,?_⟩
    intro R mr i j k ij jk a c; obtain ⟨r,rfl⟩ := List.mem_ofFn.mp mr
    simp only [mem_filter,mem_univ,true_and] at a c ⊢; by_contra bad
    exact no (r,i,j,k) ⟨ij,jk,a,Bool.eq_false_iff.mpr bad,c⟩
  · rintro ⟨nd,ids,ok⟩; refine ⟨⟨nd,ids⟩,?_⟩; rintro ⟨r,i,j,k⟩ ⟨ij,jk,a,b,c⟩
    have h := ok _ (List.mem_ofFn.mpr ⟨r,rfl⟩) i j k ij jk (mem_filter.mpr ⟨mem_univ _,a⟩)
      (mem_filter.mpr ⟨mem_univ _,c⟩)
    exact Bool.noConfusion (b.symm.trans (mem_filter.mp h).2)

end Cslib.Algorithms.Lean.ConsecutiveOnes
