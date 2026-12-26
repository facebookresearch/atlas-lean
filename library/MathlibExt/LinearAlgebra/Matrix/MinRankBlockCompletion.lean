/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Minimum rank of a matrix with one unspecified corner

Stacking a bottom row of blocks increases the rank of the top row by the dimension of the
bottom row's image on the top row's kernel. Part of this image is mandatory, and a suitable
linear section of the fixed corner realizes exactly that mandatory part.
-/

public section

open Module LinearMap

namespace Matrix
namespace CornerCompletion

variable {K m n p q : Type*} [Field K] [Fintype n] [Fintype q]

private lemma stack (A : Matrix m n K) (C : Matrix p n K) :
    (fromRows A C).rank = A.rank + finrank K ((ker A.mulVecLin).map C.mulVecLin) := by
  let f := A.mulVecLin
  let g := C.mulVecLin
  let h := (fromRows A C).mulVecLin
  have hk (v : n → K) : v ∈ ker h ↔ f v = 0 ∧ g v = 0 := by
    change (fromRows A C *ᵥ v = 0) ↔ _
    rw [fromRows_mulVec]; constructor
    · intro e; exact ⟨congrArg (· ∘ Sum.inl) e, congrArg (· ∘ Sum.inr) e⟩
    · rintro ⟨ha, hc⟩; change Sum.elim (f v) (g v) = 0
      rw [ha, hc]; funext i; cases i <;> rfl
  have le : ker h ≤ ker f := fun v hv ↦ ((hk v).mp hv).1
  have eq : ker (g.domRestrict (ker f)) = (ker h).comap (ker f).subtype := by
    ext v; change g v.val = 0 ↔ v.val ∈ ker h
    rw [hk]; exact (and_iff_right v.property).symm
  have d := (g.domRestrict (ker f)).finrank_range_add_finrank_ker
  rw [range_domRestrict, eq, (Submodule.comapSubtypeEquivOfLe le).finrank_eq] at d
  have dt := f.finrank_range_add_finrank_ker
  have ds := h.finrank_range_add_finrank_ker
  rw [← Matrix.finrank_range_mulVecLin (fromRows A C), ← Matrix.finrank_range_mulVecLin A]
  change finrank K (range h) = finrank K (range f) + finrank K ((ker f).map g)
  omega

private abbrev extra (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p n K) (X : Matrix p q K) :=
  (ker (fromCols A B).mulVecLin).map (fromCols C X).mulVecLin

private lemma mandatory (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p n K)
    (X : Matrix p q K) : (ker A.mulVecLin).map C.mulVecLin ≤ extra A B C X := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨Sum.elim v 0, ?_, ?_⟩
  · change fromCols A B *ᵥ Sum.elim v 0 = 0
    rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero]; exact hv
  · change fromCols C X *ᵥ Sum.elim v 0 = C *ᵥ v
    rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero]

-- Lift on the image of A and extend the lift to the whole codomain. The corner built
-- with this map cancels every contribution to the extra image except C(ker A).
private lemma attain (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p n K) :
    ∃ X : Matrix p q K, extra A B C X = (ker A.mulVecLin).map C.mulVecLin := by
  classical
  let f := A.mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := s.exists_extend
  have innerInv (u : n → K) : f (t (f u)) = f u := by
    have e := LinearMap.congr_fun ht (f.rangeRestrict u)
    change t (f u) = s (f.rangeRestrict u) at e
    rw [e]; exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict u))
  let L := C.mulVecLin ∘ₗ t ∘ₗ B.mulVecLin
  let X := L.toMatrix'
  have hx (w : q → K) : X *ᵥ w = C *ᵥ t (B *ᵥ w) := by
    exact LinearMap.congr_fun (Matrix.toLin'_toMatrix' L) w
  refine ⟨X, le_antisymm ?_ (mandatory A B C X)⟩
  rintro _ ⟨v, hv, rfl⟩
  let u := v ∘ Sum.inl
  let w := v ∘ Sum.inr
  have hz : A *ᵥ u + B *ᵥ w = 0 := by
    change fromCols A B *ᵥ v = 0 at hv
    simpa only [fromCols_mulVec] using hv
  have hb : B *ᵥ w = -(A *ᵥ u) := eq_neg_of_add_eq_zero_right hz
  refine ⟨u + t (B *ᵥ w), ?_, ?_⟩
  · change f (u + t (B *ᵥ w)) = 0
    rw [hb, map_neg, map_add, map_neg, show A *ᵥ u = f u from rfl, innerInv, add_neg_cancel]
  · change C *ᵥ (u + t (B *ᵥ w)) = fromCols C X *ᵥ v
    rw [mulVec_add, fromCols_mulVec]; rw [← hx]

end CornerCompletion

/-- **Minimum rank when one corner block is free.**
Fix compatible rectangular blocks $A,B,C$ over a field. Among the matrices with top row
$[A\ B]$ and bottom row $[C\ X]$, the least attainable rank is the rank of $[A\ B]$ plus
the rank of the vertical stack of $A,C$ minus the rank of $A$. The minimum is taken over
matrices $X$ over the original field, with no nonsingularity requirement on $A$.

Source: E. N. Epperly, N. Govindarajan and S. Chandrasekaran, *Minimal rank completions for
overlapping blocks*, Linear Algebra and its Applications 627 (2021), 185–198,
doi:10.1016/j.laa.2021.06.011, §2, Proposition 2, (4), Construction 1 and Theorem 4,
pp. 3–6 of arXiv:2106.11267v1 (https://arxiv.org/pdf/2106.11267v1). The source uses finite
row and column sets (possibly empty) over an arbitrary field and places the free block on
the lower left. Swapping the column blocks gives this orientation. The extension allowing
arbitrary row index types with finite column sets is derived here. -/
theorem isLeast_rank_fromBlocks {K m n p q : Type*} [Field K] [Fintype n] [Fintype q]
    (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p n K) :
    IsLeast (Set.range fun X : Matrix p q K ↦ (fromBlocks A B C X).rank)
      ((fromCols A B).rank + (fromRows A C).rank - A.rank) := by
  have pair (X : Matrix p q K) : (fromBlocks A B C X).rank =
      (fromCols A B).rank + finrank K (CornerCompletion.extra A B C X) := by
    rw [← fromRows_fromCols_eq_fromBlocks, CornerCompletion.stack]
  have base := CornerCompletion.stack A C
  constructor
  · obtain ⟨X, eq⟩ := CornerCompletion.attain A B C
    refine ⟨X, ?_⟩
    change (fromBlocks A B C X).rank = _
    rw [pair, eq]; omega
  · rintro _ ⟨X, rfl⟩
    have le := Submodule.finrank_mono (CornerCompletion.mandatory A B C X)
    change _ ≤ (fromBlocks A B C X).rank
    rw [pair]; omega

end Matrix
