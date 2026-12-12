/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.OrientationClicks
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

open SimpleGraph SimpleGraph.Click Finset

-- Initially all three edges point toward 0. The requested normal form points away from it.
private abbrev P := pathGraph 4
private def down : Digraph (Fin 4) := ⟨fun i j => j.val + 1 = i.val⟩
private def up : Digraph (Fin 4) := ⟨fun i j => i.val + 1 = j.val⟩
private instance : DecidableRel down.Adj :=
  fun i j => inferInstanceAs (Decidable (j.val + 1 = i.val))
private lemma down_orients : P.IsOrientation down.Adj := by
  constructor
  · intro i j edge; exact pathGraph_adj.mpr (.inr edge)
  · intro i j edge; rcases pathGraph_adj.mp edge with h | h <;>
      change (_ + 1 = _ ∧ ¬ _ + 1 = _) ∨ (_ + 1 = _ ∧ ¬ _ + 1 = _) <;> omega
private lemma up_orients : P.IsOrientation up.Adj := by
  constructor
  · intro i j edge; exact pathGraph_adj.mpr (.inl edge)
  · intro i j edge; rcases pathGraph_adj.mp edge with h | h <;>
      change (_ + 1 = _ ∧ ¬ _ + 1 = _) ∨ (_ + 1 = _ ∧ ¬ _ + 1 = _) <;> omega
private lemma down_dag : down.IsAcyclic := by
  apply Digraph.isAcyclic_iff_wellFounded.mpr
  apply Subrelation.wf (r := InvImage (· < ·) (fun i : Fin 4 => 3 - i.val))
    _ (InvImage.wf _ Nat.lt_wfRel.wf)
  intro i j edge; change j.val + 1 = i.val at edge; change 3 - i.val < 3 - j.val; omega
private lemma fits : Fits P down up (fun i => (i.val : ℤ)) := by
  intro i j edge; rcases pathGraph_adj.mp edge with h | h <;>
    simp only [up, down] <;> split_ifs <;> omega

example : (greedy 0 6 down).1 = [3, 2, 1, 3, 2, 3] := by decide +kernel
example : (greedy 0 5 down).1 = [3, 2, 1, 3, 2] := by decide +kernel
example : (∃ l, Trace down l up ∧ ∀ i, l.count i = i.val) :=
  (prescribed_counts down_orients down_dag up_orients Fin.val).mpr fits

-- Propp (EJC 32(4), #P4.26, 2025), Example 19 and Propositions 24–25: reversing all arcs
-- translates the sharp N(N−1)/2 bound on a path from sink pushes to source clicks. Here N=4.
-- Theorem 1 and Propositions 6, 8, 11, 14–17 provide the height and move interpretation.
-- The test also checks every possible length: each additional complete round contributes four.
example (n : ℕ) : (∃ l, Trace down l up ∧ l.length = n) ↔ ∃ k, n = 6 + 4 * k := by
  obtain ⟨w, tr, counts⟩ := (prescribed_counts down_orients down_dag up_orients Fin.val).mpr fits
  obtain ⟨c, ⟨r, zero⟩, _, all, sz⟩ :=
    length_spectrum (connected_pathGraph_add_one 3) down_orients down_dag ⟨w, tr⟩
  obtain ⟨shift, offset⟩ := (all Fin.val).mp ⟨w, tr, counts⟩
  have atZero := offset 0; change 0 = c 0 + shift at atZero; have eq : shift = 0 := by omega
  have same (i : Fin 4) : c i = i.val := by simpa [eq] using (offset i).symm
  rw [sz]; simp only [same, Fintype.card_fin]; rfl

-- Two acyclic triangle orientations have sole source 0 but disagree on edge 1–2.
private def total (f : Fin 3 → ℕ) : Digraph (Fin 3) := ⟨fun i j => f i < f j⟩
private def g : Fin 3 → ℕ := ![0, 2, 1]
private lemma first_orients : (⊤ : SimpleGraph (Fin 3)).IsOrientation (total Fin.val).Adj := by
  constructor
  · intro i j e; exact fun h => by subst j; exact lt_irrefl _ e
  · intro i j edge; change i ≠ j at edge; change (_ < _ ∧ ¬ _ < _) ∨ (_ < _ ∧ ¬ _ < _)
    have ne : i.val ≠ j.val := fun h => edge (Fin.ext h); omega
example : ¬∃ l, Trace (total Fin.val) l (total g) := by
  rintro ⟨l, tr⟩
  have dag : (total Fin.val).IsAcyclic :=
    Digraph.isAcyclic_iff_wellFounded.mpr (InvImage.wf Fin.val Nat.lt_wfRel.wf)
  obtain ⟨_, _, _, _, _, uniq⟩ :=
    rooted_normal_form (G := (⊤ : SimpleGraph (Fin 3)))
      SimpleGraph.connected_top 0 first_orients dag
  have src : ∀ a, Source (total Fin.val) a → a = 0 := by unfold Source total; decide +kernel
  have src' : ∀ a, Source (total g) a → a = 0 := by unfold Source total; decide +kernel
  have eq := (uniq _ l tr src').trans (uniq _ [] (.nil _) src).symm
  have edge : (total Fin.val).Adj 1 2 := by change (1 : ℕ) < 2; decide
  have notEdge : ¬(total g).Adj 1 2 := by change ¬(2 : ℕ) < 1; decide
  exact notEdge (eq.symm ▸ edge)

-- The rooted order need not be total. Pointwise extrema are still admissible heights.
private def p : heights down 0 := ⟨![0, 1, 1, 1], by
  constructor
  · rfl
  · change ∀ u v : Fin 4, v.val + 1 = u.val → _; decide +kernel⟩
private def q : heights down 0 := ⟨![0, 0, 1, 2], by
  constructor
  · rfl
  · change ∀ u v : Fin 4, v.val + 1 = u.val → _; decide +kernel⟩
example : ((p ⊓ q : heights down 0) : Fin 4 → ℤ) = ![0, 0, 1, 1] ∧
    ((p ⊔ q : heights down 0) : Fin 4 → ℤ) = ![0, 1, 1, 2] := by decide +kernel
example : ¬∃ l, Trace (fromHeight down p) l (fromHeight down q) ∧ 0 ∉ l := by
  rw [← height_le_iff (connected_pathGraph_add_one 3) down_orients down_dag]
  intro le; have h := le (1 : Fin 4); change (1 : ℤ) ≤ 0 at h; omega
