/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.UndirectedConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-! # The graph represented by a USTCON instance

Only edges with two distinct in-range endpoints enter the simple graph. An edge that touches
an out-of-range label is ignored; its presence does not make the whole input malformed.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open MetaMathlibExt.Complexity.KeyTheorems.USTCONInL MetaMathlibExt.BitstringEncoding
open SimpleGraph

/-- **Graph of a bounded edge list.** Distinct natural numbers below $n$ are adjacent if the
list contains their pair in either order; all other labels are isolated. -/
def inputGraph (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ a < n ∧ b < n ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem valid_of_reachable {n s v : ℕ} {E : List (ℕ × ℕ)} (hs : s < n)
    (h : (inputGraph n E).Reachable s v) : v < n := by
  induction (reachable_iff_reflTransGen _ _).mp h with
  | refl => exact hs
  | tail _ e _ => exact e.2.2.1

private theorem list_reachable {n : ℕ} {E : List (ℕ × ℕ)} (p : List ℕ)
    (hv : ∀ v ∈ p, v < n) (he : ∀ j, j + 1 < p.length →
      (p.getD j 0, p.getD (j + 1) 0) ∈ E ∨ (p.getD (j + 1) 0, p.getD j 0) ∈ E) :
    (inputGraph n E).Reachable (p.getD 0 0) (p.getD (p.length - 1) 0) := by
  by_cases hp : p.length = 0
  · simp [hp]
  have reach (j : ℕ) (hj : j < p.length) :
      (inputGraph n E).Reachable (p.getD 0 0) (p.getD j 0) := by
    induction j with
    | zero => exact .rfl
    | succ j ih =>
      have hj' : j < p.length := by omega
      by_cases h : p.getD j 0 = p.getD (j + 1) 0
      · exact h ▸ ih hj'
      apply (ih hj').trans (Adj.reachable (G := inputGraph n E) ?_)
      have mem (k : ℕ) (hk : k < p.length) : p.getD k 0 ∈ p := by
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem hk
      exact ⟨h, hv _ (mem j hj'), hv _ (mem _ hj), he j hj⟩
  exact reach _ (by omega)

/-- **Reachability characterizes a decoded yes-instance.** After successful decoding, the
instance is accepted exactly when both designated labels are below the vertex count and are
joined by a walk of the input graph. -/
theorem ustconDec_true_iff {n s t : ℕ} {E : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t)) :
    ustconDec x = true ↔ s < n ∧ t < n ∧ (inputGraph n E).Reachable s t := by
  classical
  simp only [ustconDec, hx, decide_eq_true_eq]
  refine and_congr_right fun hs => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨p, -, h0, hlast, hv, he⟩
    simpa only [h0, hlast] using list_reachable p hv he
  · rintro ⟨w⟩
    let p := w.toPath.val
    have get (j : ℕ) (hj : j ≤ p.length) : p.support.getD j 0 = p.getVert j := by
      rw [List.getD_eq_getElem _ _ (by rw [p.length_support]; omega), p.support_getElem_eq_getVert]
    refine ⟨p.support, w.toPath.property.support_nodup, ?_, ?_, ?_, ?_⟩
    · rw [get 0 (Nat.zero_le _), p.getVert_zero]
    · simp [p.length_support]
    · intro v hv
      exact valid_of_reachable hs (p.takeUntil v hv).reachable
    · intro j hj
      rw [p.length_support] at hj
      rw [get j (by omega), get (j + 1) (by omega)]
      exact (p.adj_getVert_succ (by omega)).2.2.2

end Cslib.Complexity.USTCON
