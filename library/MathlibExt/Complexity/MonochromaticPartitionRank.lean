/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Disjointness
public import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

/-- **A partition bounds rank without a protocol.** In a finite monochromatic rectangle
partition of a Boolean communication matrix, its real rank is at most the number of rectangles
labelled one. The rectangles need not form the leaves of a protocol tree.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified).
S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), January 2007 web draft,
§12.2.3, Theorem 12.10, p. 224, bounds rank by the number of pieces of a monochromatic tiling.
The bound counting only the one-labelled rectangles of a finite partition is proved here. -/
theorem rank_le_accepting_rectangles {X Y I : Type*} [Fintype Y] [Fintype I]
    (f : X → Y → Bool) (A : I → Set X) (B : I → Set Y) (label : I → Bool)
    (partition : ∀ x y, ∃! i, x ∈ A i ∧ y ∈ B i)
    (mono : ∀ i x y, x ∈ A i → y ∈ B i → f x y = label i) :
    (commMatrix ℝ f).rank ≤ (univ.filter fun i => label i).card := by
  classical
  let term (i : I) := Matrix.vecMulVec (fun x => if x ∈ A i then (1 : ℝ) else 0)
    (fun y => if y ∈ B i then (1 : ℝ) else 0)
  have e : (∑ i ∈ univ.filter (fun i => label i), term i) = commMatrix ℝ f := by
    ext x y
    obtain ⟨k,⟨hx,hy⟩,only⟩ := partition x y
    have h := mono k x y hx hy
    simp only [Matrix.sum_apply, sum_filter]
    rw [sum_eq_single k]
    · cases l : label k <;> simp [commMatrix,h,l,term,Matrix.vecMulVec,hx,hy]
    · intro j _ ne
      by_cases a : x ∈ A j
      · have b : y ∉ B j := fun b => ne (only _ ⟨a,b⟩)
        simp [term,Matrix.vecMulVec,b]
      · simp [term,Matrix.vecMulVec,a]
    · simp
  rw [← e]; exact Matrix.rank_sum_le_card _ _ fun i _ => Matrix.rank_vecMulVec_le ..

end MathlibExt.Computability.CommunicationComplexity
