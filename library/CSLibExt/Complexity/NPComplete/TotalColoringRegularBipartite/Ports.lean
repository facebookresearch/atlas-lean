/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Max

/-!
# A block with equal port colors

The rows of a complete bipartite graph with one fewer column each have a single external
edge. In the smallest possible palette every column must see every row color on an edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

open Function

variable {k : ℕ}

private theorem unique_omission (f : Fin k → Fin (k + 1)) (hf : Injective f)
    {a b : Fin (k + 1)} (ha : ∀ i, f i ≠ a) (hb : ∀ i, f i ≠ b) : a = b := by
  have hin := Fin.cons_injective_of_injective (x₀ := a) (by simpa using ha) hf
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hin b
  cases i using Fin.cases with
  | zero => simpa using hi
  | succ i => exact (hb i (by simpa using hi)).elim

/-- In a complete bipartite block with `k + 1` rows and `k` columns, use `k + 2` colors.
Suppose adjacent vertices differ, the internal edges have distinct colors at each endpoint
and avoid both endpoint colors, and each row's port avoids the row and its internal edges.
Then all port edges have the same color. -/
public theorem ports_eq (row : Fin (k + 1) → Fin (k + 2)) (col : Fin k → Fin (k + 2))
    (edge : Fin (k + 1) → Fin k → Fin (k + 2)) (port : Fin (k + 1) → Fin (k + 2))
    (hrc : ∀ i j, row i ≠ col j) (hr : ∀ i j, edge i j ≠ row i)
    (hc : ∀ i j, edge i j ≠ col j) (hp : ∀ i j, edge i j ≠ port i)
    (hpr : ∀ i, port i ≠ row i) (hi : ∀ i, Injective (edge i))
    (hj : ∀ j, Injective (fun i => edge i j)) (u v : Fin (k + 1)) : port u = port v := by
  -- The color of row i occurs once in each column, in k different rows. Hence i
  -- is the only row that can omit it among the internal edges.
  have unique (i l : Fin (k + 1)) (hl : ∀ j, edge l j ≠ row i) : i = l := by
    have used (j : Fin k) : ∃ r, edge r j = row i := by
      by_contra! h
      exact hrc i j (unique_omission _ (hj j) h (fun r => hc r j))
    choose f hf using used
    have hinj : Injective f := by
      intro x y he
      apply hi (f x)
      rw [hf x, he, hf y]
    apply unique_omission f hinj
    · intro j he
      exact hr i j (he ▸ hf j)
    · intro j he
      exact hl j (he ▸ hf j)
  have hinj : Injective row := fun i l h => unique i l (by rw [h]; exact hr l)
  have homit (i l : Fin (k + 1)) : row i ≠ port l := by
    intro he
    have h := unique i l (by rw [he]; exact hp l)
    exact hpr l (h ▸ he.symm)
  exact unique_omission row hinj (fun i => homit i u) (fun i => homit i v)

/-- A nonconstant forbidden color on each of `k` rows can be avoided by a permutation. -/
public theorem avoiding_perm (f : Fin k → Fin k) {a b : Fin k} (h : f a ≠ f b) :
    ∃ e : Equiv.Perm (Fin k), ∀ x, e x ≠ f x := by
  let bad (e : Equiv.Perm (Fin k)) := Finset.univ.filter (fun x => e x = f x)
  obtain ⟨e, _, he⟩ := Finset.exists_min_image Finset.univ (fun e => (bad e).card)
    Finset.univ_nonempty
  refine ⟨e, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, f i ≠ f j := by
    by_cases ha : f i = f a
    · exact ⟨b, ha ▸ h⟩
    · exact ⟨a, ha⟩
  have hn : i ≠ j := ne_of_apply_ne f hj
  -- Swapping i and j fixes i and cannot introduce an agreement at j.
  let e' := (Equiv.swap i j).trans e
  have hi' : e' i ≠ f i := by simpa [e', ← hi] using e.injective.ne hn.symm
  have hj' : e' j ≠ f j := by simpa [e', hi] using hj
  have hlt : bad e' ⊂ bad e := by
    refine ⟨?_, fun hs => hi' (Finset.mem_filter.mp (hs (by simp [bad, hi]))).2⟩
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hzi : z ≠ i := by rintro rfl; exact hi' hz'
    have hzj : z ≠ j := by rintro rfl; exact hj' hz'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [e', Equiv.swap_apply_of_ne_of_ne hzi hzj] using hz'⟩
  exact (Finset.card_lt_card hlt).not_ge (he e' (Finset.mem_univ _))

/-- For a permutation `p` of occurrences, take distinct signal and test colors `g o` and `m o`
from `k + 4` colors at each occurrence `o`, with `g` preserved by `p`. Each of the two copies
can give its `k + 3` rows distinct colors avoiding `g o`. Row zero avoids `m o`, row one of
the first copy differs from row one of the second copy at `p o`, and rows from two onward
differ from their mirrors at `o`. -/
public theorem mirrored_rows {O : Type} (p : Equiv.Perm O) (g m : O → Fin (k + 4))
    (h : ∀ o, g o ≠ m o) (hg : ∀ o, g (p o) = g o) :
    ∃ a b : O → Fin (k + 3) → Fin (k + 4), ∀ o,
      Injective (a o) ∧ Injective (b o) ∧ (∀ i, a o i ≠ g o) ∧ (∀ i, b o i ≠ g o) ∧
      a o 0 ≠ m o ∧ b o 0 ≠ m o ∧ a o 1 ≠ b (p o) 1 ∧
      ∀ i, i ≠ 0 → i ≠ 1 → a o i ≠ b o i := by
  -- First put the missing test color on row one of the first copy.
  choose t ht using fun o => Fin.exists_succAbove_eq (h o).symm
  let a (o : O) (i : Fin (k + 3)) := (g o).succAbove (Equiv.swap 1 (t o) i)
  have ha (o : O) : Injective (a o) :=
    Fin.succAbove_right_injective.comp (Equiv.swap 1 (t o)).injective
  have ha' (o i) : a o i ≠ g o := Fin.succAbove_ne _ _
  have ha1 (o) : a o 1 = m o := by simp [a, ht]
  -- The second copy must avoid the test, the incoming wire and the mirrored rows.
  let F (o : O) (i : Fin (k + 3)) :=
    if i = 0 then m o else if i = 1 then a (p.symm o) 1 else a o i
  have hf (o i) : F o i ≠ g o := by
    unfold F
    split
    · exact (h o).symm
    split
    · have he := hg (p.symm o)
      rw [p.apply_symm_apply] at he
      rw [he]
      exact ha' _ _
    · exact ha' _ _
  choose u hu using fun o i => Fin.exists_succAbove_eq (hf o i)
  have hne (o) : u o 0 ≠ u o 2 := by
    intro he
    have eq := (hu o 0).symm.trans ((congrArg (g o).succAbove he).trans (hu o 2))
    have h20 : (2 : Fin (k + 3)) ≠ 0 := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 3 by omega)]
    have h21 : (2 : Fin (k + 3)) ≠ 1 := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 3 by omega)]
    simp [F, h20, h21, ← ha1 o] at eq
    exact h21 (ha o eq.symm)
  choose e he using fun o => avoiding_perm (u o) (hne o)
  let b (o : O) (i : Fin (k + 3)) := (g o).succAbove (e o i)
  have hb (o i) : b o i ≠ F o i := by
    rw [← hu o i]
    exact Fin.succAbove_right_injective.ne (he o i)
  refine ⟨a, b, fun o => ⟨ha o, Fin.succAbove_right_injective.comp (e o).injective,
    ha' o, fun _ => Fin.succAbove_ne _ _, ?_, ?_, ?_, ?_⟩⟩
  · rw [← ha1]
    exact (ha o).ne (by simp)
  · simpa [F] using hb o 0
  · simpa [F, show (1 : Fin (k + 3)) ≠ 0 by simp] using (hb (p o) 1).symm
  · intro i h0 h1
    simpa [F, h0, h1] using (hb o i).symm

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
