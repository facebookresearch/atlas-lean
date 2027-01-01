/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.LinearCombination

/-!
# Square-labeled heap paths

A cell stores a pointer and an integer. Local conditions on the pointers and the changes in
the integers determine the shape of the entire finite heap and the label at each position.
-/

public section

namespace Cslib.Logic.SeparationLogic

open Function

/-- Let the finite set of allocated locations `D` have head `s` and unallocated endpoint `b`.
Suppose the successor map `p` is injective, avoids `s`, and points only into `D` or to `b`.
Integer labels increase strictly on allocated edges. The head and its allocated successor
have labels zero and one. Along any two consecutive edges within `D`, the second increase
exceeds the first by two.

Then all allocated locations occur exactly once on a path from `s` with at least one
allocated edge. The last location points to `b`. The location at index `i` has label
`i ^ 2`, starting at index zero. The endpoint `b` has no label.

Source: Andrew Reynolds, Radu Iosif and Cristina Serban, *Reasoning in the
Bernays-Schönfinkel-Ramsey Fragment of Separation Logic*, VMCAI 2017,
[published version](https://doi.org/10.1007/978-3-319-52234-0_25). This is the finite-path
argument behind the list, acyclicity, and square-gap clauses in
[arXiv:1610.04707v2](https://arxiv.org/pdf/1610.04707v2), §3.4, pp. 14–15, Theorems 4 and 5
(not read; unverified). -/
theorem exists_square_labeled_path {L : Type*} (D : Set L) [Finite D] (p : D → L) (w : D → ℤ)
    (s : D) (b : L) (hb : b ∉ D) (hinj : Injective p) (hhead : ∀ x, p x ≠ s.val)
    (hdest : ∀ x, p x ∈ D ∨ p x = b) (hinc : ∀ x y : D, p x = y.val → w x < w y)
    (hstart : p s ∈ D) (hzero : w s = 0) (hone : w ⟨p s, hstart⟩ = 1)
    (hgap : ∀ x y z : D, p x = y.val → p y = z.val → w z - w y = w y - w x + 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ e : Fin (N + 1) ≃ D, e 0 = s ∧
      (∀ i : Fin N, p (e i.castSucc) = (e i.succ).val) ∧ p (e (Fin.last N)) = b ∧
      ∀ i, w (e i) = (i.val : ℤ) ^ 2 := by
  classical
  -- Keep the iteration in D even after the first exit.
  let step (x : D) : D := if h : p x ∈ D then ⟨p x, h⟩ else x
  have next (x : D) (h : p x ≠ b) : p x = (step x).val := by
    simp [step, (hdest x).resolve_right h]
  have exits (a : D) : ∃ j : ℕ, p (step^[j] a) = b := by
    let f (j : ℕ) := step^[j] a
    obtain ⟨_, ⟨j, rfl⟩, hmax⟩ :=
      Set.Finite.exists_maximalFor w (Set.range f) (Set.toFinite _) (Set.range_nonempty f)
    refine ⟨j, ?_⟩
    by_contra h
    have hlt := hinc _ _ (next (f j) h)
    have hmem : step (f j) ∈ Set.range f := ⟨j + 1, iterate_succ_apply' step j a⟩
    exact hlt.not_ge (hmax hmem hlt.le)
  let N := Nat.find (exits s)
  let f (j : ℕ) := step^[j] s
  have last : p (f N) = b := Nat.find_spec (exits s)
  have hN : 1 ≤ N := by
    by_contra! h
    rw [show N = 0 by omega] at last
    exact hb (last ▸ hstart)
  have edge (j : ℕ) (hj : j < N) : p (f j) = (f (j + 1)).val :=
    (next _ (Nat.find_min (exits s) hj)).trans (congrArg Subtype.val
      (iterate_succ_apply' step j s).symm)
  let u (i : Fin (N + 1)) := f i.val
  have hmono : StrictMono (w ∘ u) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => hinc _ _ (edge i.val i.isLt)
  -- Trace each exit back through the listed vertices using uniqueness of predecessors.
  have covers (x : D) : ∃ i, u i = x := by
    obtain ⟨j, hj⟩ := exits x
    induction j generalizing x with
    | zero => exact ⟨Fin.last N, hinj (last.trans hj.symm)⟩
    | succ j ih =>
      by_cases hx : p x = b
      · exact ⟨Fin.last N, hinj (last.trans hx.symm)⟩
      rw [iterate_succ_apply] at hj
      obtain ⟨⟨i, hi⟩, he⟩ := ih (step x) hj
      have hpred : p x = (f i).val := (next x hx).trans (congrArg Subtype.val he.symm)
      cases i with
      | zero => exact (hhead x hpred).elim
      | succ k => exact ⟨⟨k, by omega⟩, hinj ((edge k (by omega)).trans hpred.symm)⟩
  refine ⟨N, hN, Equiv.ofBijective u ⟨hmono.injective.of_comp, covers⟩, rfl,
    fun i => edge i.val i.isLt, last, ?_⟩
  have square (j : ℕ) (hj : j ≤ N) : w (f j) = (j : ℤ) ^ 2 := by
    induction j using Nat.twoStepInduction with
    | zero => simpa [f] using hzero
    | one =>
      have he : f 1 = ⟨p s, hstart⟩ := Subtype.ext (edge 0 hN).symm
      simp [he, hone]
    | more k hk hk' =>
      have eq := hgap _ _ _ (edge k (by omega)) (edge (k + 1) (by omega))
      rw [hk (by omega), hk' (by omega)] at eq
      push_cast at eq ⊢
      linear_combination eq
  exact fun i => square i.val (by omega)

end Cslib.Logic.SeparationLogic
