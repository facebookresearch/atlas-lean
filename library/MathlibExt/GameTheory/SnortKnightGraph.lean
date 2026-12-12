/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SnortAlmostOppositionStrategy
public import MathlibExt.GameTheory.SnortOppositionStrategy
import Mathlib.Data.Fin.Rev

/-!
# Peaceable Knights

A reflection across an even side pairs the vertices without joining any pair by a knight move.
When both sides are odd, the half-turn pairs the vertices outside the central square.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Knight's graph.** For natural numbers $n$ and $m$, the knight's graph of the $n \times m$
board is the simple graph whose vertices are the pairs $(i, j)$ with $0 \le i < n$ and
$0 \le j < m$, in which two pairs $(i, j)$ and $(i', j')$ are adjacent when either
$|i - i'| = 1$ and $|j - j'| = 2$, or $|i - i'| = 2$ and $|j - j'| = 1$.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 5 (proof of
Theorem 9). -/
def knightGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.fromRel fun x y =>
    (|(x.1 : ℤ) - y.1| = 1 ∧ |(x.2 : ℤ) - y.2| = 2) ∨
      (|(x.1 : ℤ) - y.1| = 2 ∧ |(x.2 : ℤ) - y.2| = 1)

instance instDecidableRelProdFinAdjKnightGraph (n m : ℕ) :
    DecidableRel (knightGraph n m).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ _))

end

private theorem knightGraph_adj_iff {n m : ℕ} {x y : Fin n × Fin m} :
    (knightGraph n m).Adj x y ↔
      (|(x.1 : ℤ) - y.1| = 1 ∧ |(x.2 : ℤ) - y.2| = 2) ∨
        (|(x.1 : ℤ) - y.1| = 2 ∧ |(x.2 : ℤ) - y.2| = 1) := by
  let R (v w : Fin n × Fin m) : Prop :=
    (|(v.1 : ℤ) - w.1| = 1 ∧ |(v.2 : ℤ) - w.2| = 2) ∨
      (|(v.1 : ℤ) - w.1| = 2 ∧ |(v.2 : ℤ) - w.2| = 1)
  have hsymm : R y x ↔ R x y := by
    dsimp [R]
    rw [abs_sub_comm (y.1 : ℤ) x.1, abs_sub_comm (y.2 : ℤ) x.2]
  change (x ≠ y ∧ (R x y ∨ R y x)) ↔ R x y
  rw [hsymm, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp [R] at h

private theorem intCast_finRev {n : ℕ} (x : Fin n) :
    (x.rev : ℤ) = (n : ℤ) - ((x : ℤ) + 1) := by
  simp only [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt x.isLt), Nat.cast_succ]

private theorem abs_finRev_sub_finRev {n : ℕ} (x y : Fin n) :
    |(x.rev : ℤ) - y.rev| = |(x : ℤ) - y| := by
  calc
    |(x.rev : ℤ) - y.rev| = |(y : ℤ) - x| := by
      rw [intCast_finRev x, intCast_finRev y]
      congr 1
      omega
    _ = _ := abs_sub_comm _ _

private theorem finRev_ne_self_of_even {n : ℕ} (hn : Even n) (x : Fin n) : x.rev ≠ x := by
  intro h
  have hx := intCast_finRev x
  rw [h] at hx
  obtain ⟨k, hk⟩ := hn
  omega

private theorem finRev_eq_self_iff_of_odd {n : ℕ} (hn : Odd n) (x : Fin n) :
    x.rev = x ↔ (x : ℕ) = n / 2 := by
  rw [← Fin.val_inj]
  have hx := intCast_finRev x
  obtain ⟨k, hk⟩ := hn
  omega

private theorem abs_sub_finRev_ne_one_of_odd {n : ℕ} (hn : Odd n) (x : Fin n) :
    |(x : ℤ) - x.rev| ≠ 1 := by
  intro h
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1), intCast_finRev x] at h
  obtain ⟨k, hk⟩ := hn
  rcases h with h | h <;> omega

-- Applying independent distance-preserving permutations to the two coordinates preserves moves.
private def knightGraphCongr {n m : ℕ} (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m))
    (he : ∀ x y, |(e x : ℤ) - e y| = |(x : ℤ) - y|)
    (hf : ∀ x y, |(f x : ℤ) - f y| = |(x : ℤ) - y|) : knightGraph n m ≃g knightGraph n m :=
  ⟨e.prodCongr f, by
    intro x y
    change (knightGraph n m).Adj (e x.1, f x.2) (e y.1, f y.2) ↔ _
    simp only [knightGraph_adj_iff, he, hf]⟩

private theorem knightGraph_isOpposable_of_even_left {n m : ℕ} (hn : Even n) :
    IsOpposable (knightGraph n m) := by
  let f : knightGraph n m ≃g knightGraph n m :=
    knightGraphCongr Fin.revPerm (Equiv.refl (Fin m)) abs_finRev_sub_finRev (fun _ _ => rfl)
  refine ⟨f, fun x => ⟨?_, ?_, ?_⟩⟩
  · change (x.1.rev.rev, x.2) = x
    simp
  · exact fun h => finRev_ne_self_of_even hn x.1 (congrArg Prod.fst h)
  · change ¬ (knightGraph n m).Adj x (x.1.rev, x.2)
    simp [knightGraph_adj_iff]

private theorem knightGraph_isOpposable_of_even_right {n m : ℕ} (hm : Even m) :
    IsOpposable (knightGraph n m) := by
  let f : knightGraph n m ≃g knightGraph n m :=
    knightGraphCongr (Equiv.refl (Fin n)) Fin.revPerm (fun _ _ => rfl) abs_finRev_sub_finRev
  refine ⟨f, fun x => ⟨?_, ?_, ?_⟩⟩
  · change (x.1, x.2.rev.rev) = x
    simp
  · exact fun h => finRev_ne_self_of_even hm x.2 (congrArg Prod.snd h)
  · change ¬ (knightGraph n m).Adj x (x.1, x.2.rev)
    simp [knightGraph_adj_iff]

private theorem knightGraph_isAlmostOpposable_of_odd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hno : Odd n) (hmo : Odd m) : IsAlmostOpposable (knightGraph n m) := by
  let u : Fin n × Fin m := (⟨n / 2, by omega⟩, ⟨m / 2, by omega⟩)
  let f : knightGraph n m ≃g knightGraph n m :=
    knightGraphCongr Fin.revPerm Fin.revPerm abs_finRev_sub_finRev abs_finRev_sub_finRev
  have hinv : Function.Involutive f := by
    intro x
    change (x.1.rev.rev, x.2.rev.rev) = x
    simp
  have hfixed (x : Fin n × Fin m) : f x = x ↔ x = u := by
    constructor
    · intro h
      exact Prod.ext (Fin.ext ((finRev_eq_self_iff_of_odd hno x.1).mp (congrArg Prod.fst h)))
        (Fin.ext ((finRev_eq_self_iff_of_odd hmo x.2).mp (congrArg Prod.snd h)))
    · rintro rfl
      exact Prod.ext ((finRev_eq_self_iff_of_odd hno u.1).mpr rfl)
        ((finRev_eq_self_iff_of_odd hmo u.2).mpr rfl)
  -- The singleton centre is admissible, and the half-turn restricts to its complement.
  refine ⟨u, {u}, by simp, Set.singleton_subset_iff.mpr (by simp), ?_⟩
  have houtside : ∀ x ∉ ({u} : Set (Fin n × Fin m)),
      f x ∉ ({u} : Set (Fin n × Fin m)) ∧ (knightGraph n m)ᶜ.Adj x (f x) := by
    intro x hx
    have hxu : x ≠ u := fun h => hx (Set.mem_singleton_iff.mpr h)
    refine ⟨?_, ((knightGraph n m).compl_adj x (f x)).mpr ⟨?_, ?_⟩⟩
    · intro h
      exact hxu (f.injective ((Set.mem_singleton_iff.mp h).trans ((hfixed u).mpr rfl).symm))
    · exact fun h => hxu ((hfixed x).mp h.symm)
    · change ¬ (knightGraph n m).Adj x (x.1.rev, x.2.rev)
      rw [knightGraph_adj_iff]
      rintro (h | h)
      · exact abs_sub_finRev_ne_one_of_odd hno x.1 h.1
      · exact abs_sub_finRev_ne_one_of_odd hmo x.2 h.2
  obtain ⟨g, hg, _⟩ := (exists_compatible_opposition_iff hinv).mpr houtside
  exact ⟨g, hg⟩

/-- **Snort on the knight's graph.** For natural numbers $n \ge 1$ and $m \ge 1$, the
second player wins Snort on the knight's graph of the $n \times m$ board (the Peaceable
Knights game) if and only if $n$ is even or $m$ is even.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Theorem 9. -/
public theorem snortSecondPlayerWins_knightGraph_iff (n m : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ m) : SnortSecondPlayerWins (knightGraph n m) ↔ Even n ∨ Even m := by
  constructor
  · intro h
    by_contra! hodd
    have hfirst := snortFirstPlayerWins_of_isAlmostOpposable (knightGraph n m)
      (knightGraph_isAlmostOpposable_of_odd hn hm hodd.1 hodd.2)
    unfold SnortFirstPlayerWins at hfirst
    unfold SnortSecondPlayerWins at h
    rw [hfirst] at h
    contradiction
  · rintro (he | he)
    · exact snortSecondPlayerWins_of_isOpposable _ (knightGraph_isOpposable_of_even_left he)
    · exact snortSecondPlayerWins_of_isOpposable _ (knightGraph_isOpposable_of_even_right he)

end MetaMathlibExt
