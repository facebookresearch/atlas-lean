/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Filter

/-!
# Forward dataflow equations and path values

A control-flow graph is a transition system with `Unit` labels. A path is a finite run from
its entry; the value of the path is obtained by applying every node's transfer in order,
including the entry's transfer. The forward equation map instead joins predecessor values
before applying the transfer. At the entry it uses the given input directly, and at other
nodes reachability from the entry ensures that the predecessor join is nonempty.

## References

- Andrew C. Myers, *The Meet-Over-Paths Criterion*, CS 4120 lecture notes, Cornell University,
  Spring 2022, “Dataflow solution” and “Meet-over-paths solution”.
  https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/mop/index.html
-/

@[expose] public section

namespace Cslib.StaticAnalysis

variable {N L : Type*}

/-- **Value along a path.** For a sequence of nodes `ss` and length `k`, apply the transfers
at `ss 0, …, ss k` in that order to the initial value `ι`. In particular the zero-edge
path has value `f (ss 0) ι`. This fold does not itself check that each pair of consecutive
nodes is an edge. -/
def pathValue (f : N → L → L) (ι : L) (ss : ℕ → N) : ℕ → L
  | 0 => f (ss 0) ι
  | k + 1 => f (ss (k + 1)) (pathValue f ι ss k)

/-- **Values over all paths.** The set of values of all finite runs from `s` to `n`, with
transfers applied at both endpoints. The zero-edge run from `s` to itself is included;
paths may revisit nodes. -/
def pathValues (g : LTS N Unit) (s : N) (f : N → L → L) (ι : L) (n : N) : Set L :=
  {v | ∃ (ss : ℕ → N) (k : ℕ), ss 0 = s ∧ ss k = n ∧ g.FiniteRun ss k ∧
    pathValue f ι ss k = v}

/-- **Path values at an entry without predecessors.** Only the zero-edge path can end at
such an entry `s`, so its path-value set is the singleton `{f s ι}`. -/
theorem pathValues_entry (g : LTS N Unit) (s : N) (f : N → L → L) (ι : L)
    (hentry : ∀ p, ¬ g.Tr p () s) : pathValues g s f ι s = {f s ι} := by
  ext v
  constructor
  · rintro ⟨ss, k, hs, hn, hr, rfl⟩
    cases k with
    | zero => simp [pathValue, hs]
    | succ k =>
      obtain ⟨⟨⟩, he⟩ := hr k k.lt_succ_self
      exact (hentry (ss k) (hn ▸ he)).elim
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    exact ⟨fun _ => s, 0, rfl, rfl, LTS.finiteRun_zero, hv.symm⟩

/-- **Path values by their last edge.** At any node `n ≠ s`, a path value is exactly the
transfer `f n` of a path value at a predecessor `p` of `n`. -/
theorem mem_pathValues_of_ne {g : LTS N Unit} {s n : N} (f : N → L → L) (ι : L)
    (hn : n ≠ s) {v : L} :
    v ∈ pathValues g s f ι n ↔ ∃ p, g.Tr p () n ∧ ∃ w ∈ pathValues g s f ι p, f n w = v := by
  constructor
  · rintro ⟨ss, k, hs, hlast, hr, rfl⟩
    cases k with
    | zero => exact (hn (hlast.symm.trans hs)).elim
    | succ k =>
      obtain ⟨⟨⟩, he⟩ := hr k k.lt_succ_self
      exact ⟨ss k, hlast ▸ he, pathValue f ι ss k,
        ⟨ss, k, hs, rfl, LTS.finiteRun_mono hr k.le_succ, rfl⟩, by rw [pathValue, hlast]⟩
  · rintro ⟨p, he, w, ⟨ss, k, hs, hp, hr, hw⟩, rfl⟩
    -- Replace the unconstrained state immediately after the prefix.
    let tt (j : ℕ) := if j = k + 1 then n else ss j
    have hprefix (j : ℕ) (hj : j ≤ k) : tt j = ss j := ite_eq_right (by omega)
    have hlast : tt (k + 1) = n := ite_eq_left rfl
    have hvalue (j : ℕ) (hj : j ≤ k) : pathValue f ι tt j = pathValue f ι ss j := by
      induction j with
      | zero => rw [pathValue, pathValue, hprefix 0 hj]
      | succ j ih => rw [pathValue, pathValue, hprefix _ hj, ih (by omega)]
    refine ⟨tt, k + 1, (hprefix 0 (Nat.zero_le k)).trans hs, hlast, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
      · rw [hprefix _ hjk.le, hprefix _ (Nat.succ_le_of_lt hjk)]
        exact hr j hjk
      · rw [hprefix _ le_rfl, hlast, hp]
        exact ⟨(), he⟩
    · rw [pathValue, hlast, hvalue _ le_rfl, hw]

variable [Fintype N]

/-- **Predecessors in a finite control-flow graph.** The finite set of nodes with an edge
into `n`, including `n` itself if it has a self-loop. -/
noncomputable def predecessors (g : LTS N Unit) (n : N) : Finset N := by
  classical
  exact Finset.univ.filter (fun p => g.Tr p () n)

/-- **Membership in the predecessor set.** A node belongs to the finite predecessor set
of `n` exactly when it has an edge to `n`. -/
@[simp] theorem mem_predecessors {g : LTS N Unit} {p n : N} :
    p ∈ predecessors g n ↔ g.Tr p () n := by
  classical
  simp [predecessors]

/-- **Reachable non-entry nodes have predecessors.** A run from `s` to `n ≠ s` has at least
one edge, whose source on the last step belongs to the predecessor set of `n`. -/
theorem predecessors_nonempty {g : LTS N Unit} {s n : N}
    (hreach : g.CanReach s n) (hn : n ≠ s) : (predecessors g n).Nonempty := by
  obtain ⟨ss, k, hs, hlast, hr⟩ := LTS.exists_finiteRun_of_canReach hreach
  cases k with
  | zero => exact (hn (hlast.symm.trans hs)).elim
  | succ k =>
    obtain ⟨⟨⟩, he⟩ := hr k k.lt_succ_self
    exact ⟨ss k, mem_predecessors.mpr (hlast ▸ he)⟩

variable [SemilatticeSup L]

/-- **Forward dataflow equation map.** On a finite control-flow graph in which every node is
reachable from `s`, send a vector `x` to the vector whose entry is `f s ι` and whose component
at any other node `n` is `f n` applied to the nonempty join of `x p` over predecessors `p`.
The componentwise vector map is monotone because the transfers `f n` are monotone. -/
noncomputable def forwardMap (g : LTS N Unit) (s : N) (f : N → L →o L) (ι : L)
    (hreach : ∀ n, g.CanReach s n) : (N → L) →o (N → L) := by
  classical
  refine ⟨fun x n => if hn : n = s then f s ι else
    f n ((predecessors g n).sup' (predecessors_nonempty (hreach n) hn) x), ?_⟩
  intro x y h n
  dsimp only
  split
  · exact le_rfl
  · exact (f n).monotone (Finset.sup'_le _ _ fun p hp => (h p).trans (Finset.le_sup' y hp))

/-- **Entry equation.** The forward map at `s` applies the entry transfer to `ι` regardless
of the current vector `x`. -/
@[simp] theorem forwardMap_entry (g : LTS N Unit) (s : N) (f : N → L →o L) (ι : L)
    (hreach : ∀ n, g.CanReach s n) (x : N → L) : forwardMap g s f ι hreach x s = f s ι := by
  classical
  change (if h : s = s then f s ι else
    f s ((predecessors g s).sup' (predecessors_nonempty (hreach s) h) x)) = f s ι
  simp

/-- **Non-entry equation.** At a reachable node `n ≠ s`, the forward map applies the transfer
at `n` to the nonempty join of the current values of its predecessors. -/
theorem forwardMap_of_ne {g : LTS N Unit} {s n : N} (f : N → L →o L) (ι : L)
    (hreach : ∀ j, g.CanReach s j) (x : N → L) (hn : n ≠ s) :
    forwardMap g s f ι hreach x n =
      f n ((predecessors g n).sup' (predecessors_nonempty (hreach n) hn) x) := by
  classical
  change (if h : n = s then f s ι else
    f n ((predecessors g n).sup' (predecessors_nonempty (hreach n) h) x)) = _
  simp [hn]

end Cslib.StaticAnalysis
