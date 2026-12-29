/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Alternation
public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# A parity obstruction to subdivisions of K₃,₃

For each two rows of the subdivision sum the six comparisons between walks in
different columns. The contributions at row vertices cancel. The three pairs of
columns contribute an odd total, forcing three pairwise distinct parities.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

variable {V : Type*} {G : SimpleGraph V}

private theorem support_cases {u v x : V} (p : G.Walk u v) (h : x ∈ p.support) :
    x = u ∨ x = v ∨ x ∈ p.support.tail.dropLast := by
  rcases p.mem_support_iff.mp h with h | h
  · exact Or.inl h
  right
  cases p with
  | nil => simp at h
  | cons _ q =>
    change x ∈ q.support at h
    rw [← List.dropLast_append_getLast q.support_ne_nil, List.mem_append,
      List.mem_singleton, q.getLast_support] at h
    exact h.symm

private theorem row_parity (X Y : Fin 3 → V) (B : V → V → ZMod 2)
    (A : Fin 3 → Fin 3 → V → ZMod 2)
    (hY : ∀ j l, j ≠ l → B (Y j) (Y l) + B (Y l) (Y j) = 1)
    (h : ∀ i k, i ≠ k → ∀ j l, j ≠ l →
      A i j (X k) + A i j (Y l) + (A k l (X i) + A k l (Y j)) =
        alternation B (X i) (Y j) (X k) (Y l)) : False := by
  let R (i : Fin 3) := A i 0 (Y 1) + A i 0 (Y 2) + A i 1 (Y 0) +
    A i 1 (Y 2) + A i 2 (Y 0) + A i 2 (Y 1)
  have different (i k : Fin 3) (hik : i ≠ k) : R i + R k = 1 := by
    let e := h i k hik
    have eq := congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (e 0 1 (by decide)) (e 1 0 (by decide)))
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (e 1 2 (by decide)) (e 2 1 (by decide)))
        (congrArg₂ (· + ·) (e 0 2 (by decide)) (e 2 0 (by decide))))
    have odd := congrArg₂ (· + ·) (hY 0 1 (by decide))
      (congrArg₂ (· + ·) (hY 1 2 (by decide)) (hY 0 2 (by decide)))
    unfold alternation at eq
    ring_nf at eq odd
    simp only [show (6 : ZMod 2) = 0 by decide, CharTwo.two_eq_zero, mul_zero,
      add_zero, zero_add] at eq
    rw [show (3 : ZMod 2) = 1 by decide] at odd
    unfold R
    exact (by ring : _ = _).trans (eq.trans ((by ring : _ = _).trans odd))
  have h01 := different 0 1 (by decide)
  have h12 := different 1 2 (by decide)
  have h02 := different 0 2 (by decide)
  have he : R 0 = R 2 := add_right_cancel (h01.trans ((add_comm _ _).trans h12).symm)
  rw [he, CharTwo.add_self_eq_zero] at h02
  exact zero_ne_one h02

/-- A comparison function summing to one on reversed distinct vertices and an edge
potential satisfying the alternation equation for vertex-disjoint edges exclude
every subdivision of K₃,₃ in the graph. -/
public theorem noSubdivision (B : V → V → ZMod 2) (A : V → V → V → ZMod 2)
    (hB : ∀ x y, x ≠ y → B x y + B y x = 1)
    (hA : ∀ u v x y, G.Adj u v → G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      A u v x + A u v y + (A x y u + A x y v) = alternation B u v x y) :
    ¬ HasK33Subdivision G := by
  rintro ⟨f, hf, p, _, avoid, disj⟩
  apply row_parity (fun i => f (.inl i)) (fun j => f (.inr j)) B
    (fun i j => walkPotential A (p i j))
  · exact fun j l hjl => hB _ _ (hf.ne (by simp [hjl]))
  intro i k hik j l hjl
  apply walkPotential_add A B hA
  refine List.disjoint_left.mpr fun {x} hx hy => ?_
  rcases support_cases _ hx with h | h | h <;> rcases support_cases _ hy with g | g | g
  · exact hik (Sum.inl.inj (hf (h.symm.trans g)))
  · cases hf (h.symm.trans g)
  · exact avoid k l x g _ h
  · cases hf (h.symm.trans g)
  · exact hjl (Sum.inr.inj (hf (h.symm.trans g)))
  · exact avoid k l x g _ h
  · exact avoid i j x h _ g
  · exact avoid i j x h _ g
  · exact List.disjoint_left.mp (disj i j k l (by simp [hik])) h g

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
