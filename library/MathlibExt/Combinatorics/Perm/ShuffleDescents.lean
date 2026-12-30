/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleIndex
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import MathlibExt.Combinatorics.Enumerative.PermutationStatistics

/-!
# Adjacent descents and the shuffle cut

For `σ ∈ S_n`, an ordinary descent position is `j` with `j+1<n` and `σ(j)>σ(j+1)`. Its descent
number is the cardinality of this set.

A permutation of `Fin(p+q)` is a `(p,q)`-shuffle precisely when every descent is at the cut
between the blocks, meaning `j+1=p`. Thus a two-block shuffle has at most one descent. Zero
descents characterize the identity permutation, and a positive length `n` gives fewer than `n`
descents.

Reference: Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4.
-/

@[expose] public section
noncomputable section

namespace Equiv.Perm

/-- Let `n : ℕ` and `σ : Equiv.Perm (Fin n)`. `descentPositions σ` is the finite set of `j : Fin
n` such that `j.val+1<n` and `σ j > σ(j+1)`. The successor bound omits the final position. -/
def descentPositions {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => ∃ h : j.val + 1 < n, σ j > σ ⟨j.val + 1, h⟩)

/-- Let `n : ℕ` and `σ : Equiv.Perm (Fin n)`. `descentNumber σ = (descentPositions σ).card`,
counting positions `j` with `j+1<n` and `σ j > σ(j+1)`. -/
def descentNumber {n : ℕ} (σ : Perm (Fin n)) : ℕ := (descentPositions σ).card

/-- For every n : ℕ and σ : Equiv.Perm (Fin n), the adjacent-descent count agrees with the
existing permutation statistic: descentNumber σ = MetaMathlibExt.permDescents σ. Both count
j with j.val+1<n and σ(j+1)<σ(j), omitting the final position and allowing n=0. -/
theorem descentNumber_eq_permDescents {n : ℕ} (σ : Perm (Fin n)) :
    descentNumber σ = MetaMathlibExt.permDescents σ := by
  classical
  unfold descentNumber descentPositions MetaMathlibExt.permDescents
  congr 1

/-- For `p,q : ℕ` and `σ ∈ S_(p+q)`, `IsShuffle σ` holds if and only if every adjacent descent `σ
j > σ(j+1)` with `j+1<p+q` satisfies `j+1=p`. This is equivalent to increasing order inside
each of the two input blocks. -/
theorem isShuffle_iff_descents_at_cut {p q : ℕ} (σ : Perm (Fin (p + q))) :
    AlgebraicTopology.EilenbergZilber.IsShuffle σ ↔
      ∀ (j : Fin (p + q)) (h : j.val + 1 < p + q),
        σ j > σ ⟨j.val + 1, h⟩ → j.val + 1 = p := by
  constructor
  · intro hs j h hd
    cases j using Fin.addCases with
    | left i =>
      by_contra hne
      have hi : i.val + 1 < p := Nat.lt_of_le_of_ne i.isLt hne
      have hlt : i < (⟨i.val + 1, hi⟩ : Fin p) := Nat.lt_succ_self _
      exact (hs.1 hlt).not_gt hd
    | right i =>
      have hi : i.val + 1 < q := Nat.add_lt_add_iff_left.mp h
      have hlt : i < (⟨i.val + 1, hi⟩ : Fin q) := Nat.lt_succ_self _
      exact ((hs.2 hlt).not_gt hd).elim
  · intro hs
    have hstep (j : Fin (p + q)) (h : j.val + 1 < p + q) (hc : j.val + 1 ≠ p) :
        σ j < σ ⟨j.val + 1, h⟩ := by
      have hj : j < (⟨j.val + 1, h⟩ : Fin (p + q)) := Nat.lt_succ_self _
      exact lt_of_le_of_ne (le_of_not_gt fun hd => hc (hs j h hd)) (σ.injective.ne hj.ne)
    constructor
    · cases p with
      | zero => exact Subsingleton.strictMono _
      | succ p =>
        exact Fin.strictMono_iff_lt_succ.mpr fun i =>
          hstep (Fin.castAdd q i.castSucc) (Fin.castAdd q i.succ).isLt i.succ.isLt.ne
    · cases q with
      | zero => exact Subsingleton.strictMono _
      | succ q =>
        exact Fin.strictMono_iff_lt_succ.mpr fun i =>
          hstep (Fin.natAdd p i.castSucc) (Fin.natAdd p i.succ).isLt
            (Nat.lt_add_of_pos_right (Nat.succ_pos i.val)).ne'

/-- Let `n : ℕ` and `σ : Equiv.Perm (Fin n)`. `descentPositions σ = ∅` if and only if `σ = 1`. -/
theorem descentPositions_eq_empty_iff {n : ℕ} (σ : Perm (Fin n)) :
    descentPositions σ = ∅ ↔ σ = 1 := by
  rw [descentPositions, Finset.filter_eq_empty_iff, ← Equiv.Perm.monotone_iff σ]
  constructor
  · intro h
    -- With an empty second block, the first block is the whole permutation.
    have hs := (isShuffle_iff_descents_at_cut (p := n) (q := 0) σ).2 fun j hj hd =>
      (h (Finset.mem_univ j) ⟨hj, hd⟩).elim
    exact hs.1.monotone
  · rintro hm j _ ⟨hj, hd⟩
    exact (hm (Fin.le_def.mpr (Nat.le_succ j.val))).not_gt hd

/-- Let `n : ℕ` and `σ : Equiv.Perm (Fin n)`. `descentNumber σ = 0` if and only if `σ = 1`,
including `n=0`. -/
theorem descentNumber_eq_zero_iff {n : ℕ} (σ : Perm (Fin n)) : descentNumber σ = 0 ↔ σ = 1 := by
  rw [descentNumber, Finset.card_eq_zero, descentPositions_eq_empty_iff]

/-- Let `n : ℕ` and `σ : Equiv.Perm (Fin n)`. If `0<n`, then `descentNumber σ < n`, since at most
the `n-1` successor positions can be descents. -/
theorem descentNumber_lt {n : ℕ} (σ : Perm (Fin n)) (hn : 0 < n) : descentNumber σ < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hss : descentPositions σ ⊂ Finset.univ := by
    refine Finset.filter_ssubset.mpr ⟨Fin.last m, Finset.mem_univ _, ?_⟩
    rintro ⟨h, _⟩
    exact Nat.lt_irrefl _ h
  simpa only [descentNumber, Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss

/-- For `p,q : ℕ` and `σ ∈ S_(p+q)` satisfying the `(p,q)`-shuffle condition, `descentNumber σ ≤
1`. Any descent must lie at the single cut `j+1=p`. -/
theorem descentNumber_le_one_of_shuffle {p q : ℕ} (σ : Perm (Fin (p + q)))
    (hs : AlgebraicTopology.EilenbergZilber.IsShuffle σ) : descentNumber σ ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi', hdi⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hj', hdj⟩ := (Finset.mem_filter.mp hj).2
  have hci := (isShuffle_iff_descents_at_cut σ).1 hs i hi' hdi
  have hcj := (isShuffle_iff_descents_at_cut σ).1 hs j hj' hdj
  apply Fin.ext
  omega

end Equiv.Perm
