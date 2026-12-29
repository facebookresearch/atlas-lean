/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
Two layers of eleven vertices give a triangle-free graph with no independent seven-set.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven

open _root_.SimpleGraph Finset

/-- Two eleven-cycles of labels: within the first layer the jumps are ±1 and ±3,
within the second they are ±2 and ±3, and across layers the shifts are 0 and 4. -/
private def edge (i j : Fin 22) : Bool :=
  let d := (j.val + 22 - i.val) % 11
  if i.val < 11 then
    if j.val < 11 then [1, 3, 8, 10].contains d else d == 0 || d == 4
  else if j.val < 11 then d == 0 || d == 7 else [2, 3, 8, 9].contains d

private def witness : SimpleGraph (Fin 22) where
  Adj i j := edge i j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private instance decidableWitnessAdj : DecidableRel witness.Adj := fun i j =>
  inferInstanceAs (Decidable (edge i j = true))

/-- Check cliques by extending their least vertex into its larger neighbors. -/
private def noClique {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → List (Fin n) → Bool
  | 0, _ => false
  | k + 1, vs => vs.all fun v =>
      noClique G k (vs.filter fun w => decide (v < w ∧ G.Adj v w))

private lemma noClique_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (vs : List (Fin n)) (ok : noClique G k vs = true)
    (s : Finset (Fin n)) (hs : ∀ w ∈ s, w ∈ vs) : ¬ G.IsNClique k s := by
  intro hc
  induction k generalizing s vs with
  | zero => simp [noClique] at ok
  | succ k ih =>
    have hne : s.Nonempty := card_pos.mp (hc.card_eq ▸ Nat.succ_pos k)
    let v := s.min' hne
    have hv : v ∈ s := s.min'_mem hne
    apply ih _ (List.all_eq_true.mp ok v (hs _ hv)) (s.erase v)
    · intro w hw
      obtain ⟨hne', hw⟩ := mem_erase.mp hw
      have hlt := lt_of_le_of_ne (s.min'_le w hw) hne'.symm
      exact List.mem_filter.mpr ⟨hs _ hw, decide_eq_true ⟨hlt, hc.isClique hv hw hne'.symm⟩⟩
    · exact ⟨fun _ hx _ hy hxy =>
        hc.isClique (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy,
        by simp [card_erase_of_mem hv, hc.card_eq]⟩

/-- A graph on twenty-two vertices with no triangle and no independent seven-set. -/
public def lowerWitness : {G : SimpleGraph (Fin 22) // G.CliqueFree 3 ∧ Gᶜ.CliqueFree 7} := by
  have checked {k : ℕ} (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
      (h : noClique G k (List.finRange 22) = true) : G.CliqueFree k :=
    fun s => noClique_sound G k _ h s (by simp)
  have ht : witness.CliqueFree 3 := checked witness (by decide +kernel)
  have hi : witnessᶜ.CliqueFree 7 := checked witnessᶜ (by decide +kernel)
  exact ⟨witness, ht, hi⟩

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven
