/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Table
public import CSLibExt.Complexity.NPComplete.MinimumFillInDefs
public import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
public import Mathlib.Data.List.OfFn

/-!
# Elimination lists, positional clique witnesses and chordality

Translate between the recursive later-neighbor test, the `idxOf` inequalities of the
existing minimum-fill decision, and the equivalence-based `SimpleGraph` notion of a
perfect elimination order. Original vertex IDs are unchanged throughout.
-/

public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset
variable {n : ℕ}

/-- **Positional later-neighbor clique property**, restricted to the vertices that occur in the list
so it also works on suffixes that are not full permutations. `Positional H l` holds when, for all
`v`, `a`, `b` in `l` with `a ≠ b`, if `l.idxOf v` (the first occurrence) is less than both
`l.idxOf a` and `l.idxOf b`, and `H v a` and `H v b` hold, then `H a b` holds.

Source: positional criterion of `MinimumFillIn.MinimumFillInFeasible`. -/
@[expose] def Positional (H : Fin n → Fin n → Prop) (l : List (Fin n)) :=
  ∀ v ∈ l, ∀ a ∈ l, ∀ b ∈ l, a ≠ b → l.idxOf v < l.idxOf a → l.idxOf v < l.idxOf b →
    H v a → H v b → H a b

/-- **Recursive and positional perfect elimination agree on any duplicate-free list.**

Source: `List.idxOf` at a fresh head and the later-neighbor clique condition. -/
theorem perfect_iff (H : Fin n → Fin n → Prop) (l : List (Fin n)) (nd : l.Nodup) :
    Perfect H l ↔ Positional H l := by
  induction l with
  | nil => simp [Perfect,Positional]
  | cons v q ih =>
    obtain ⟨fresh,nq⟩ := List.nodup_cons.mp nd
    have pos (a : Fin n) (ma : a ∈ q) : (v::q).idxOf a = q.idxOf a + 1 :=
      List.idxOf_cons_ne _ (fun eq => fresh (eq.symm ▸ ma))
    constructor
    · rintro ⟨root,tail⟩ x mx a ma b mb diff xa xb adjA adjB
      have later {y : Fin n} (m : y ∈ v::q) (lt : (v::q).idxOf x < (v::q).idxOf y) : y ∈ q := by
        rcases List.mem_cons.mp m with rfl|hit
        · simp at lt
        · exact hit
      have am := later ma xa; have bm := later mb xb
      rcases List.mem_cons.mp mx with rfl|xm
      · exact root _ am _ bm diff adjA adjB
      · rw [pos x xm,pos a am] at xa; rw [pos x xm,pos b bm] at xb
        exact (ih nq).mp tail _ xm _ am _ bm diff (by omega) (by omega) adjA adjB
    · intro ok; constructor
      · intro a ma b mb diff
        apply ok v (.head _) a (.tail _ ma) b (.tail _ mb) diff <;>
          simp [pos _ ma,pos _ mb]
      · apply (ih nq).mpr; intro x mx a ma b mb diff xa xb
        apply ok x (.tail _ mx) a (.tail _ ma) b (.tail _ mb) diff
        · rw [pos x mx,pos a ma]; omega
        · rw [pos x mx,pos b mb]; omega

/-- **The complete list of original vertices is a permutation of `finRange`.** A list lists
all vertices without repetition (`Lists univ`) if and only if it is a permutation of
`List.finRange n`.

Source: `List.perm_ext_iff_of_nodup` applied to the finite universe. -/
theorem lists_univ {l : List (Fin n)} : Lists univ l ↔ l.Perm (List.finRange n) := by
  constructor
  · rintro ⟨nd,eq⟩; apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro i; have mem : i ∈ l.toFinset := eq ▸ mem_univ _; simpa using List.mem_toFinset.mp mem
  · intro perm; refine ⟨perm.nodup_iff.mpr (List.nodup_finRange _),?_⟩; ext x
    simp only [List.mem_toFinset,mem_univ,iff_true]; exact perm.mem_iff.mpr (List.mem_finRange _)

/-- **A perfect full ordering makes a simple graph chordal.** For every simple graph `G` on
`Fin n`, if `l` is a permutation of all vertices that is perfect for `G.Adj`, then `G` is
chordal in the repository's perfect-elimination-order API.

Source: `SimpleGraph.isPerfectEliminationOrder_iff` and the existing chordality criterion. -/
theorem chordal_of_order (G : SimpleGraph (Fin n)) {l : List (Fin n)}
    (perm : l.Perm (List.finRange n)) (ok : Perfect G.Adj l) : G.IsChordal := by
  have list := lists_univ.mpr perm; have length : l.length = n := by simpa using perm.length_eq
  let f := fun i : Fin n => l.get (Fin.cast length.symm i)
  have inject : Function.Injective f := by
    intro i j e; exact Fin.ext (congrArg (fun a : Fin l.length => a.val) (list.1.get_inj_iff.mp e))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject)
  have idx (i : Fin n) : l.idxOf (σ i) = i.val := by
    change l.idxOf (l.get (Fin.cast length.symm i)) = _; exact List.get_idxOf list.1 _
  apply SimpleGraph.isChordal_iff_exists_perfectEliminationOrder.mpr ⟨n,σ,?_⟩
  apply SimpleGraph.isPerfectEliminationOrder_iff.mpr; intro i j k ij ik jk
  have mem (r : Fin n) : σ r ∈ l := List.get_mem ..
  apply (perfect_iff G.Adj l list.1).mp ok _ (mem i) _ (mem j) _ (mem k) (σ.injective.ne jk)
  · rw [idx,idx]; exact ij
  · rw [idx,idx]; exact ik

end Cslib.Algorithms.Lean.MinimumFill
