/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring

/-!
# Smith normal form of the path walk matrix

Walks of length $t$ are unrestricted sufficiently far from either endpoint. One step past the
left boundary distance, exactly the all-left sequence is lost if the other boundary is still
out of reach. Subtracting consecutive rows therefore makes the leading half-size minor upper
triangular with diagonal one. Reflection duplicates the remaining rows. Integer changes of
basis clear these rows and the remaining columns without dividing by a nonunit.
-/

open Matrix SimpleGraph

namespace SimpleGraph

/-- **Integer walk matrix of the path graph, with walk length indexing the columns.**

For the path on $n$ vertices with adjacency matrix $A$, column $j$, starting from $j=0$,
is $A^j\mathbf{1}$. Its $i$-th entry counts walks of length $j$ starting at vertex $i$.

Source: L. Huang, Y. Xu and H. Zhang, *The Smith normal form of the walk matrix of the
Dynkin graph $A_n$*, Linear Algebra and its Applications 698 (2024), 26–39,
[DOI](https://doi.org/10.1016/j.laa.2024.06.003), read in
[arXiv:2406.07795v1, §§1–2, pp. 1–2](https://arxiv.org/pdf/2406.07795v1). -/
@[expose] public noncomputable def pathWalkMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ (((pathGraph n).adjMatrix ℤ ^ j.val) *ᵥ (fun _ ↦ 1)) i

namespace PathWalk

private abbrev r (n : ℕ) := (n + 1) / 2
private abbrev inc {n : ℕ} (i : Fin (r n)) : Fin n :=
  ⟨i.val, by have := i.isLt; unfold r at *; omega⟩
private noncomputable def adj (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := (pathGraph n).adjMatrix ℤ
private noncomputable def cnt (n t : ℕ) : Fin n → ℤ := (adj n ^ t) *ᵥ (fun _ ↦ 1)
private noncomputable abbrev walk := pathWalkMatrix
private noncomputable def block (n : ℕ) : Matrix (Fin (r n)) (Fin (r n)) ℤ :=
  (walk n).submatrix inc inc
private noncomputable def smith (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  diagonal (fun i ↦ if i.val < r n then 1 else 0)

@[local simp] private theorem cnt_zero (n : ℕ) (i : Fin n) : cnt n 0 i = 1 := by
  simp [cnt]

/- Split a walk according to its first step. A missing neighbor contributes zero. -/
private theorem cnt_succ (n t : ℕ) (i : Fin n) :
    cnt n (t + 1) i =
      (if 0 < i.val then cnt n t ⟨i.val - 1, by have := i.isLt; omega⟩ else 0) +
      (if hr : i.val + 1 < n then cnt n t ⟨i.val + 1, hr⟩ else 0) := by
  classical
  have row (j : Fin n) : adj n i j * cnt n t j =
      (if j.val + 1 = i.val then cnt n t j else 0) +
      (if i.val + 1 = j.val then cnt n t j else 0) := by
    rw [adj, adjMatrix_apply]
    by_cases hl : j.val + 1 = i.val <;> by_cases hr : i.val + 1 = j.val
    · omega
    all_goals simp [pathGraph_adj, hl, hr]
  have step : cnt n (t + 1) = adj n *ᵥ cnt n t := by
    rw [cnt, pow_succ', ← mulVec_mulVec, cnt]
  rw [step, mulVec_apply_eq_sum, Finset.sum_congr rfl (fun j _ ↦ row j), Finset.sum_add_distrib]
  congr 1
  · split
    · rename_i hl
      let l : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have key (j : Fin n) : j.val + 1 = i.val ↔ j = l := by
        rw [Fin.ext_iff]; dsimp [l]; omega
      simp [key, l]
    · rename_i hl
      have key (j : Fin n) : j.val + 1 ≠ i.val := by omega
      simp [key]
  · split
    · rename_i hr
      let r : Fin n := ⟨i.val + 1, hr⟩
      have key (j : Fin n) : i.val + 1 = j.val ↔ j = r := by
        rw [Fin.ext_iff]; exact eq_comm
      simp [key, r]
    · rename_i hr
      have key (j : Fin n) : i.val + 1 ≠ j.val := by have := j.isLt; omega
      simp [key]

/- All `2 ^ t` choices of steps are available within distance `t` of `i`
when neither boundary can be crossed. -/
private theorem cnt_full (n t : ℕ) (i : Fin n) (hl : t ≤ i.val) (hr : i.val + t < n) :
    cnt n t i = (2 : ℤ) ^ t := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have hleft : 0 < i.val := by omega
    have hright : i.val + 1 < n := by omega
    rw [cnt_succ, ite_eq_left hleft, dite_eq_left hright,
      ih _ (by dsimp; omega) (by dsimp; omega), ih _ (by dsimp; omega) (by dsimp; omega),
      pow_succ]
    ring

/- One step beyond the distance to the left endpoint, only the all-left
sequence is lost, provided the right endpoint cannot be crossed. -/
private theorem cnt_left_defect (n : ℕ) (i : Fin n) (hr : i.val + (i.val + 1) < n) :
    cnt n (i.val + 1) i = (2 : ℤ) ^ (i.val + 1) - 1 := by
  suffices h : ∀ (k : ℕ) (j : Fin n), j.val = k → k + (k + 1) < n →
      cnt n (k + 1) j = (2 : ℤ) ^ (k + 1) - 1 from h i.val i rfl hr
  intro k
  induction k with
  | zero =>
    intro j hj hn
    have hleft : ¬ 0 < j.val := by omega
    have hright : j.val + 1 < n := by omega
    rw [cnt_succ, ite_eq_right hleft, dite_eq_left hright, cnt_zero]
    norm_num
  | succ k ih =>
    intro j hj hn
    have hleft : 0 < j.val := by omega
    have hright : j.val + 1 < n := by omega
    rw [cnt_succ, ite_eq_left hleft, dite_eq_left hright, ih _ (by dsimp; omega) (by omega),
      cnt_full _ _ _ (by dsimp; omega) (by dsimp; omega), pow_succ (2 : ℤ) (k + 1)]
    ring

/- If the first diagonal entry is one and each subsequent row differs from its
predecessor by zero before the diagonal and by one on it, the determinant is one.
There is no restriction to the right of the diagonal; the empty matrix is allowed. -/
private theorem det_eq_one_of_staircase {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R)
    (hfirst : ∀ i : Fin s, i.val = 0 → M i i = 1)
    (hleft : ∀ p i : Fin s, p.val + 1 = i.val → ∀ j : Fin s, j < i → M i j = M p j)
    (hstep : ∀ p i : Fin s, p.val + 1 = i.val → M i i - M p i = 1) :
    M.det = 1 := by
  classical
  let P : Matrix (Fin s) (Fin s) R := Matrix.of fun i k ↦ if k.val + 1 = i.val then 1 else 0
  let D : Matrix (Fin s) (Fin s) R := 1 - P
  have hD : D.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hn : ¬ j.val + 1 = i.val := by change i.val < j.val at hij; omega
    simp [D, Matrix.sub_apply, P, hij.ne, hn]
  have hDdiag (i : Fin s) : D i i = 1 := by
    simp [D, Matrix.sub_apply, P]
  have hdetD : D.det = 1 := by simp [Matrix.det_of_isLowerTriangular D hD, hDdiag]
  have hpred (i : Fin s) (hi : i.val ≠ 0) : ∃ p : Fin s, p.val + 1 = i.val := by
    refine ⟨⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩, ?_⟩
    change i.val - 1 + 1 = i.val
    omega
  have hdiff (p i j : Fin s) (hp : p.val + 1 = i.val) :
      (D * M) i j = M i j - M p j := by
    have heq (k : Fin s) : k.val + 1 = i.val ↔ k = p := by
      rw [← hp, Nat.add_right_cancel_iff, Fin.ext_iff]
    rw [show D = 1 - P from rfl, sub_mul, one_mul, Matrix.sub_apply]
    simp [P, Matrix.mul_apply, heq, ite_mul]
  have hupper : (D * M).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    have hj' : j.val < i.val := hj
    obtain ⟨p, hp⟩ := hpred i (by omega)
    rw [hdiff p i j hp, hleft p i hp j hj, sub_self]
  have hdiag (i : Fin s) : (D * M) i i = 1 := by
    by_cases hi : i.val = 0
    · rw [show D = 1 - P from rfl, sub_mul, one_mul, Matrix.sub_apply]
      simpa [P, Matrix.mul_apply, hi] using hfirst i hi
    · obtain ⟨p, hp⟩ := hpred i hi
      rw [hdiff p i i hp, hstep p i hp]
  simpa [Matrix.det_mul, hdetD, hdiag] using Matrix.det_of_isUpperTriangular hupper

private theorem block_det (n : ℕ) : (block n).det = 1 := by
  have hhalf (i : Fin (r n)) : 2 * i.val < n := by
    have hi := i.isLt
    unfold r at hi
    omega
  apply det_eq_one_of_staircase
  · intro i hi
    change cnt n i.val (inc i) = 1
    rw [hi]
    simp [cnt]
  · intro p i hpi j hj
    change cnt n j.val (inc i) = cnt n j.val (inc p)
    have hij : j.val < i.val := hj
    have hi := hhalf i
    rw [cnt_full n j.val (inc i) (by change j.val ≤ i.val; omega)
        (by change i.val + j.val < n; omega),
      cnt_full n j.val (inc p) (by change j.val ≤ p.val; omega)
        (by change p.val + j.val < n; omega)]
  · intro p i hpi
    change cnt n i.val (inc i) - cnt n i.val (inc p) = 1
    have hi := hhalf i
    rw [cnt_full n i.val (inc i) (by rfl) (by change i.val + i.val < n; omega)]
    have hd := cnt_left_defect n (inc p) (by change p.val + (p.val + 1) < n; omega)
    change cnt n (p.val + 1) (inc p) = (2 : ℤ) ^ (p.val + 1) - 1 at hd
    rw [hpi] at hd
    rw [hd]
    ring

private theorem adj_rev (n : ℕ) (i j : Fin n) : adj n i.rev j.rev = adj n i j := by
  have h : (pathGraph n).Adj i.rev j.rev ↔ (pathGraph n).Adj i j := by
    simp only [pathGraph_adj, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega
  simp only [adj, adjMatrix_apply, h]

private theorem walk_rev (n : ℕ) (i j : Fin n) : walk n i.rev j = walk n i j := by
  let e := Fin.revPerm (n := n)
  have hA : Matrix.reindexAlgEquiv ℤ ℤ e (adj n) = adj n := by
    ext x y
    exact adj_rev n x y
  have hp := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M ^ j.val) hA
  rw [← map_pow] at hp
  change ((adj n ^ j.val) *ᵥ fun _ ↦ (1 : ℤ)) i.rev = _
  have hrev (x y : Fin n) : (adj n ^ j.val) x.rev y.rev = (adj n ^ j.val) x y :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M x y) hp
  change (∑ l, (adj n ^ j.val) i.rev l * 1) = ∑ l, (adj n ^ j.val) i l * 1
  rw [← Equiv.sum_comp e (fun l ↦ (adj n ^ j.val) i.rev l * 1)]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (· * 1) (hrev i l)

/- If the bottom block row is `C` times the top block row and the leading block is a unit,
then integral changes of basis on the left and right reduce the matrix to `diag(1, 0)`. -/
private theorem unimodular_block_reduction {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a a ℤ) (B : Matrix a b ℤ) (C : Matrix b a ℤ)
    (hA : IsUnit A) :
    ∃ U V : (Matrix (a ⊕ b) (a ⊕ b) ℤ)ˣ,
      U.val * fromBlocks A B (C * A) (C * B) * V.val = fromBlocks 1 0 0 0 := by
  obtain ⟨u, rfl⟩ := hA
  let L : (Matrix (a ⊕ b) (a ⊕ b) ℤ)ˣ :=
    ⟨fromBlocks 1 0 (-C) 1, fromBlocks 1 0 C 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let D : (Matrix (a ⊕ b) (a ⊕ b) ℤ)ˣ :=
    ⟨fromBlocks (↑u⁻¹) 0 0 1, fromBlocks (↑u) 0 0 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let X := (↑u⁻¹ : Matrix a a ℤ) * B
  let R : (Matrix (a ⊕ b) (a ⊕ b) ℤ)ˣ :=
    ⟨fromBlocks 1 (-X) 0 1, fromBlocks 1 X 0 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  refine ⟨D * L, R, ?_⟩
  rw [Units.val_mul, Matrix.mul_assoc D.val L.val]
  simp [D, L, R, X, fromBlocks_multiply, Matrix.neg_mul]

private def foldIndex (n : ℕ) : Fin (r n) ⊕ Fin (n - r n) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by unfold r; omega))

private lemma foldIndex_right_val (n : ℕ) (i : Fin (n - r n)) :
    (foldIndex n (.inr i)).val = r n + i.val := rfl

/- Index in the first half obtained by reflecting an index from the second half. -/
private def reflectedRow (n : ℕ) (i : Fin (n - r n)) : Fin (r n) :=
  ⟨(Fin.rev (foldIndex n (.inr i))).val, by
    rw [Fin.val_rev, foldIndex_right_val]
    have hi := i.isLt
    unfold r at *
    omega⟩

private def foldSelect (n : ℕ) : Matrix (Fin (n - r n)) (Fin (r n)) ℤ :=
  fun i k ↦ if reflectedRow n i = k then 1 else 0

private lemma foldSelect_mul_apply {n : ℕ} {m : Type*} (M : Matrix (Fin (r n)) m ℤ)
    (i : Fin (n - r n)) (j : m) : (foldSelect n * M) i j = M (reflectedRow n i) j := by
  classical
  simp [Matrix.mul_apply, foldSelect, ite_mul]

/- The upper right block, consisting of the remaining columns restricted to the first rows. -/
private noncomputable def foldRight (n : ℕ) : Matrix (Fin (r n)) (Fin (n - r n)) ℤ :=
  (walk n).submatrix inc (fun j ↦ foldIndex n (.inr j))

private lemma walk_fold (n : ℕ) (hmirror : ∀ i j, walk n (Fin.rev i) j = walk n i j) :
    reindexAlgEquiv ℤ ℤ (foldIndex n).symm (walk n) =
      fromBlocks (block n) (foldRight n) (foldSelect n * block n) (foldSelect n * foldRight n) := by
  ext i j
  change walk n (foldIndex n i) (foldIndex n j) = _
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    rw [← hmirror (foldIndex n (.inr i))]
    cases j <;> simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, foldSelect_mul_apply] <;> rfl

private lemma smith_fold (n : ℕ) :
    reindexAlgEquiv ℤ ℤ (foldIndex n).symm (smith n) =
      fromBlocks (1 : Matrix (Fin (r n)) (Fin (r n)) ℤ) 0 0 (0 : Matrix (Fin (n - r n)) _ ℤ) := by
  ext i j
  change smith n (foldIndex n i) (foldIndex n j) = _
  simp only [smith, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  cases i with
  | inl i =>
    have hi : (foldIndex n (.inl i)).val < r n := i.isLt
    cases j <;> simp [hi, Matrix.one_apply]
  | inr i =>
    have hi : ¬(foldIndex n (.inr i)).val < r n := by rw [foldIndex_right_val]; omega
    cases j <;> simp [hi]

/- A unimodular leading block and reflection symmetry of the rows give integral equivalence
with the Smith diagonal. -/
private theorem walk_smith_of_isUnit_of_mirror (n : ℕ) (hunit : IsUnit (block n))
    (hmirror : ∀ i j, walk n (Fin.rev i) j = walk n i j) :
    ∃ U V : (Matrix (Fin n) (Fin n) ℤ)ˣ, U.val * walk n * V.val = smith n := by
  let e := reindexAlgEquiv ℤ ℤ (foldIndex n).symm
  obtain ⟨U, V, huv⟩ := unimodular_block_reduction (block n) (foldRight n) (foldSelect n) hunit
  refine ⟨Units.map e.symm.toMonoidHom U, Units.map e.symm.toMonoidHom V, e.injective ?_⟩
  change e (e.symm U.val * walk n * e.symm V.val) = e (smith n)
  rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
  exact (congrArg (fun M ↦ U.val * M * V.val) (walk_fold n hmirror)).trans
    (huv.trans (smith_fold n).symm)

private theorem rank_smith_map (K : Type*) [Field K] (n : ℕ) :
    ((smith n).map (Int.castRingHom K)).rank = r n := by
  classical
  rw [smith, diagonal_map (map_zero _), rank_diagonal]
  let e : {i : Fin n // ((Int.castRingHom K) (if i.val < r n then 1 else 0)) ≠ 0} ≃ Fin (r n) :=
    { toFun := fun i ↦ ⟨i.val.val, by
        by_contra! hn
        exact i.prop (by simp [not_lt.mpr hn])⟩
      invFun := fun j ↦ ⟨inc j, by simp [j.isLt]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem rank_of_reduction (K : Type*) [Field K] {n : ℕ}
    (U V : (Matrix (Fin n) (Fin n) ℤ)ˣ) (h : U.val * walk n * V.val = smith n) :
    ((walk n).map (Int.castRingHom K)).rank = r n := by
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) K := (Int.castRingHom K).mapMatrix
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp (U.isUnit.map f)
  have hV := (Matrix.isUnit_iff_isUnit_det _).mp (V.isUnit.map f)
  have hm := congrArg f h
  rw [map_mul, map_mul] at hm
  have hr := congrArg Matrix.rank hm
  rw [rank_mul_eq_left_of_isUnit_det _ _ hV, rank_mul_eq_right_of_isUnit_det _ _ hU] at hr
  exact hr.trans (rank_smith_map K n)

/-- **Smith normal form of the integer walk matrix of a path.**

Let $W=[\mathbf{1},A\mathbf{1},\ldots,A^{n-1}\mathbf{1}]$ for the adjacency matrix of the
$n$-vertex path, and put $r=\lceil n/2\rceil$. There are unimodular integer matrices $U,V$
with $UWV=\operatorname{diag}(I_r,0)$. Thus all $r$ nonzero invariant factors are one.

Source: L. Huang, Y. Xu and H. Zhang, *The Smith normal form of the walk matrix of the
Dynkin graph $A_n$*, Linear Algebra and its Applications 698 (2024), 26–39,
[DOI](https://doi.org/10.1016/j.laa.2024.06.003), read in
[arXiv:2406.07795v1](https://arxiv.org/pdf/2406.07795v1).
Theorem 3.1, p. 4, states the Smith form for positive $n$. The empty path case is proved here. -/
public theorem smith_pathWalkMatrix (n : ℕ) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin n) ℤ, U.val * pathWalkMatrix n * V.val =
      diagonal (fun i : Fin n ↦ if i.val < (n + 1) / 2 then (1 : ℤ) else 0) := by
  have hu : IsUnit (block n) := (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [block_det])
  exact walk_smith_of_isUnit_of_mirror n hu (walk_rev n)

/-- **The path walk matrix has rank equal to half its order rounded up over every field.**

After interpreting its integer entries in any field, the walk matrix of the $n$-vertex path
has rank $\lceil n/2\rceil$. This includes fields of positive characteristic.

Source: L. Huang, Y. Xu and H. Zhang, *The Smith normal form of the walk matrix of the
Dynkin graph $A_n$*, Linear Algebra and its Applications 698 (2024), 26–39,
[DOI](https://doi.org/10.1016/j.laa.2024.06.003), read in
[arXiv:2406.07795v1, Theorem 3.1, p. 4](https://arxiv.org/pdf/2406.07795v1#page=4).
The rank over an arbitrary field, including the empty path case, is proved here. -/
public theorem rank_pathWalkMatrix (K : Type*) [Field K] (n : ℕ) :
    ((pathWalkMatrix n).map (Int.castRingHom K)).rank = (n + 1) / 2 := by
  obtain ⟨U, V, h⟩ := smith_pathWalkMatrix n
  exact rank_of_reduction K U V h

end PathWalk

end SimpleGraph
