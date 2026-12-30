/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PermutationInversions
public import MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016

/-!
# Adjacent-transposition word length of a permutation

* `adjacentTranspositionSet`: the transpositions of `i` and `i + 1` in `Fin n`, for `i + 1 < n`.
* `wordDist_adjacentTranspositions_eq_permInversionCount`: for `n ≥ 2`, the word distance of a
  permutation of `Fin n` from the identity in these transpositions is its number of inversions.
-/

namespace WantedExt.GroupTheory.SymmetricGroupCayley

open MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted (wordDist)
open MetaMathlibExt (permInversionCount)

/-- **Adjacent transpositions.** For a natural number $n$, the finite set of the permutations of
$\{0, 1, \dots, n - 1\}$ that exchange $i$ and $i + 1$ and fix every other element, one for each
$i$ with $0 \le i < n - 1$. For $n \le 1$ there is no such $i$ and the set is empty.

Source: as defined on the repository page *Word length in adjacent transpositions equals
inversion number* (`adjacent-transposition-length-equals-inversion-number.md` under
`graph/roadmap/GroupTheory/permutation-groups/symmetric-group-cayley-capstone`). -/
@[expose] public def adjacentTranspositionSet (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.image fun i : Fin (n - 1) =>
    Equiv.swap (⟨i.val, by have hi := i.isLt; omega⟩ : Fin n)
      ⟨i.val + 1, by have hi := i.isLt; omega⟩

variable {n : ℕ}

-- The adjacent transpositions are the swaps of `a` and `b` with `b = a + 1`.
private theorem mem_adjacentTranspositionSet {s : Equiv.Perm (Fin n)} :
    s ∈ adjacentTranspositionSet n ↔ ∃ a b : Fin n, b.val = a.val + 1 ∧ s = Equiv.swap a b := by
  simp only [adjacentTranspositionSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨⟨a.val, by omega⟩, ?_⟩
    congr 1
    exact Fin.ext hab.symm

-- Swapping `a` and `a + 1` keeps the order of every pair of positions except `(a, a + 1)`.
private theorem swap_lt_swap {a b : Fin n} (hab : b.val = a.val + 1) {i j : Fin n} (hij : i < j)
    (hne : (i, j) ≠ (a, b)) : Equiv.swap a b i < Equiv.swap a b j := by
  rw [Fin.lt_def] at hij ⊢
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

-- Undoing an adjacent descent removes exactly one inversion.
private theorem permInversionCount_mul_swap_add_one {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : b.val = a.val + 1) (hσ : σ b < σ a) :
    permInversionCount (σ * Equiv.swap a b) + 1 = permInversionCount σ := by
  have hlt : a < b := by rw [Fin.lt_def]; omega
  have hmem : (a, b) ∈ MetaMathlibExt.permInversions σ := by
    rw [MetaMathlibExt.permInversions, Finset.mem_filter_univ]
    exact ⟨hlt, hσ⟩
  have hnot : (a, b) ∉ MetaMathlibExt.permInversions (σ * Equiv.swap a b) := by
    rw [MetaMathlibExt.permInversions, Finset.mem_filter_univ]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, not_and,
      not_lt]
    exact fun _ => hσ.le
  unfold permInversionCount
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_nbij' (fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2))
    (fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have hpne : p ≠ (a, b) := fun h => hnot (h ▸ hp)
    rw [Finset.mem_coe, MetaMathlibExt.permInversions, Finset.mem_filter_univ] at hp
    simp only [Equiv.Perm.mul_apply] at hp
    rw [Finset.mem_coe, Finset.mem_erase, MetaMathlibExt.permInversions, Finset.mem_filter_univ]
    refine ⟨?_, swap_lt_swap hab hp.1 hpne, hp.2⟩
    intro h
    simp only [Prod.mk.injEq] at h
    have h1 : p.1 = b := by
      have := congrArg (Equiv.swap a b) h.1
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    have h2 : p.2 = a := by
      have := congrArg (Equiv.swap a b) h.2
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    have := hp.1
    rw [h1, h2] at this
    exact absurd this (not_lt.2 hlt.le)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_erase, MetaMathlibExt.permInversions,
      Finset.mem_filter_univ] at hp
    rw [Finset.mem_coe, MetaMathlibExt.permInversions, Finset.mem_filter_univ]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
    exact ⟨swap_lt_swap hab hp.2.1 hp.1, hp.2.2⟩
  · intro p _
    simp
  · intro p _
    simp

-- Multiplying on the right by an adjacent transposition changes the inversion count by at most
-- one.
private theorem permInversionCount_mul_swap_le {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : b.val = a.val + 1) :
    permInversionCount (σ * Equiv.swap a b) ≤ permInversionCount σ + 1 ∧
      permInversionCount σ ≤ permInversionCount (σ * Equiv.swap a b) + 1 := by
  rcases lt_trichotomy (σ a) (σ b) with h | h | h
  · have key := permInversionCount_mul_swap_add_one (σ := σ * Equiv.swap a b) hab
      (by simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using h)
    rw [mul_assoc, Equiv.swap_mul_self, mul_one] at key
    omega
  · exact absurd (Fin.ext_iff.1 (σ.injective h)) (by omega)
  · have key := permInversionCount_mul_swap_add_one hab h
    omega

-- A permutation other than the identity has an adjacent descent.
private theorem exists_adjacent_descent {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ a b : Fin n, b.val = a.val + 1 ∧ σ b < σ a := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  apply hσ
  have hmono : Monotone σ := by
    intro i j hij
    have key : ∀ d (j : Fin n), j.val = i.val + d → σ i ≤ σ j := by
      intro d
      induction d with
      | zero => intro j hj; rw [show j = i from Fin.ext (by omega)]
      | succ d ih =>
        intro j hj
        have hk : i.val + d < n := by omega
        exact le_trans (ih ⟨i.val + d, hk⟩ rfl) (hcon ⟨i.val + d, hk⟩ j (by simp; omega))
    exact key (j.val - i.val) j (by rw [Fin.le_def] at hij; omega)
  have hfun := ((hmono.strictMono_of_injective σ.injective).range_inj_of_wellFoundedLT
    strictMono_id).1 (by rw [Equiv.range_eq_univ, Set.range_id])
  ext i
  simp [congrFun hfun i]

-- The identity has no inversions.
private theorem permInversionCount_one : permInversionCount (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold permInversionCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [MetaMathlibExt.permInversions, Finset.mem_filter_univ] at hp
  simp only [Equiv.Perm.one_apply] at hp
  exact lt_asymm hp.1 hp.2

-- Undoing descents one at a time gives a walk from the identity of length the inversion count.
private theorem exists_walk_length_eq (σ : Equiv.Perm (Fin n)) :
    ∃ w : (SimpleGraph.mulCayley (adjacentTranspositionSet n : Set (Equiv.Perm (Fin n)))).Walk 1 σ,
      w.length = permInversionCount σ := by
  induction hk : permInversionCount σ generalizing σ with
  | zero =>
    by_cases hσ : σ = 1
    · subst hσ
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · obtain ⟨a, b, hab, hdesc⟩ := exists_adjacent_descent hσ
      have := permInversionCount_mul_swap_add_one hab hdesc
      omega
  | succ k ih =>
    have hσ : σ ≠ 1 := by
      rintro rfl
      rw [permInversionCount_one] at hk
      omega
    obtain ⟨a, b, hab, hdesc⟩ := exists_adjacent_descent hσ
    have hτ : permInversionCount (σ * Equiv.swap a b) = k := by
      have := permInversionCount_mul_swap_add_one hab hdesc
      omega
    obtain ⟨w, hw⟩ := ih (σ * Equiv.swap a b) hτ
    have hadj : (SimpleGraph.mulCayley (adjacentTranspositionSet n : Set (Equiv.Perm (Fin n)))).Adj
        (σ * Equiv.swap a b) σ := by
      rw [SimpleGraph.mulCayley_adj']
      refine ⟨?_, Equiv.swap a b, ?_, Or.inl ?_⟩
      · intro h
        rw [mul_eq_left, Equiv.swap_eq_one_iff, Fin.ext_iff] at h
        omega
      · rw [Finset.mem_coe, mem_adjacentTranspositionSet]
        exact ⟨a, b, hab, rfl⟩
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat, hw]⟩

-- Along a walk, each step changes the inversion count by at most one.
private theorem permInversionCount_le_add_length {u v : Equiv.Perm (Fin n)}
    (w : (SimpleGraph.mulCayley (adjacentTranspositionSet n : Set (Equiv.Perm (Fin n)))).Walk u v) :
    permInversionCount v ≤ permInversionCount u + w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj p ih =>
    rw [SimpleGraph.mulCayley_adj'] at hadj
    obtain ⟨-, g, hg, h | h⟩ := hadj
    · rw [Finset.mem_coe, mem_adjacentTranspositionSet] at hg
      obtain ⟨a, b, hab, rfl⟩ := hg
      have := (permInversionCount_mul_swap_le (σ := x) hab).1
      rw [h] at this
      rw [SimpleGraph.Walk.length_cons]
      omega
    · rw [Finset.mem_coe, mem_adjacentTranspositionSet] at hg
      obtain ⟨a, b, hab, rfl⟩ := hg
      have := (permInversionCount_mul_swap_le (σ := y) hab).2
      rw [← h] at this
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- **Word length in adjacent transpositions equals inversion number.** For `n ≥ 2` and every
permutation `π` of `Fin n`, the word distance from the identity in the finite generating set
of swaps of `i` and `i + 1`, for `0 ≤ i < n - 1`, equals the number of pairs of positions
`i < j` with `π j < π i`. The natural-number count is cast to `ℝ` to match `wordDist`.
The bound `n ≥ 2` records the page's range; the generator set is defined even for `n = 0`
and `n = 1`, where it is empty.

Source: A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer, 2005,
§1.5, Proposition 1.5.2, Eq. (1.27), pp. 20–21, <https://doi.org/10.1007/3-540-27596-7>.
For the inversion convention, see also R. P. Stanley, *Enumerative Combinatorics*,
Vol. 1, 2nd ed., Cambridge University Press, 2012, §1.3, before Proposition 1.3.12,
<https://doi.org/10.1017/cbo9781139058520>. -/
public theorem wordDist_adjacentTranspositions_eq_permInversionCount (n : ℕ)
    (_hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    wordDist (adjacentTranspositionSet n) 1 π = (permInversionCount π : ℝ) := by
  -- Right multiplication by an adjacent transposition changes the number of inversions by exactly
  -- one, which bounds the distance from both sides.
  rw [wordDist]
  norm_cast
  obtain ⟨w, hw⟩ := exists_walk_length_eq π
  apply le_antisymm
  · exact (SimpleGraph.dist_le w).trans hw.le
  · obtain ⟨w', hw'⟩ := w.reachable.exists_walk_length_eq_dist
    have := permInversionCount_le_add_length w'
    rwa [permInversionCount_one, zero_add, hw'] at this

end WantedExt.GroupTheory.SymmetricGroupCayley
