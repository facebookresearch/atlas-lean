/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelperValueOne
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# P&R Helper positions of Sprague–Grundy value two

Let `x ≤ y ≤ z` be natural numbers. Theorem 13 of Friedman's paper lists the positions `[x, y, z]`
of P&R Helper that have Sprague–Grundy value two, that is, are equivalent to the Nim heap `*2`,
region by region: nine cases on `U` (`z < x + y`, `y ≤ 2x + 1`), the parity pattern `[E, O, O]`
on `R` (`z < x + y`, `y > 2x + 1`) and on `D` (`z ≥ x + y`, `y > 2x`), and the condition
`y + 2z - 2x ≡ 3 (mod 4)` on `L` (`z ≥ x + y`, `y ≤ 2x`).

A position has value two exactly when it has neither value zero nor value one and none of its
options has value two (`equiv_nimHeap_iff_mem_of_forall_mem_iff`). The sorted triples of value
zero and one are known (`princessRosesHelper_equiv_nimHeap_zero_iff`,
`princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add` and
`princessRosesHelper_equiv_nimHeap_one_iff_of_add_le`). The proof checks three facts about the set
`V` of sorted triples that Theorem 13 lists for the value two: no triple of `V` has value zero or
one, no legal move joins two triples of `V`, and from every other sorted triple of value neither
zero nor one some legal move leads into `V`. On `U` that move is chosen by the parities of `x`,
`y`, `z` and by `y + z - x` modulo 8, except for some triples with `y ≤ x + 2`, with
`z + 2 = x + y`, or with `y = z` (`x`, `y`, `z` odd and `y + z - x ≡ 7 (mod 8)`); on `R` and `D`
by the parities; and on `L` by the parity of `y`, by `y + 2z - 2x` modulo 4 and by whether
`x < y`.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U`: for `x ≤ y ≤ z` in `U`,
  the positions of P&R Helper equivalent to `*2`.

## Implementation notes

The value-two criteria on `R`, `L` and `D`,
`MetaMathlibExt.princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R`, `…_of_mem_L` and
`…_of_mem_D`, are public for the parts of Theorem 13 about the other values, since a position in
one region can have options in another.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (third bullet, pp. 11–12).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

-- The sorted triples of value two in the region `U` (`z < x + y`, `y ≤ 2x + 1`): the cases (a)–(i)
-- of Theorem 13, in order, with (g) split into its three alternatives and (i) into the residues
-- `y + z - x ≡ 2` and `≡ 6 (mod 8)`. For `x ≤ y`, `(y + z) % 8 = (x + r) % 8` says
-- `y + z - x ≡ r (mod 8)`, and `0 < x % 2 + y % 2 + z % 2` says that `x`, `y`, `z` are not all
-- even. The statement avoids truncated subtraction, which `omega` splits on.
private def ValueTwoU (x y z : ℕ) : Prop :=
  (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1) ∨
    (y = x ∧ z = x + 1 ∧ x % 4 = 3) ∨
    (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2) ∨
    (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1) ∨
    (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0) ∨
    (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3) ∨
    ((y + z) % 8 = (x + 7) % 8 ∧ x + 4 < z ∧ y = x) ∨
    ((y + z) % 8 = (x + 7) % 8 ∧ x + 5 < z ∧ y = x + 1) ∨
    ((y + z) % 8 = (x + 7) % 8 ∧ x + 2 < z ∧ z + 1 = x + y) ∨
    ((y + z) % 8 = (x + 4) % 8 ∧ x = y ∧ x % 2 = 1 ∧ x + 4 < z) ∨
    ((y + z) % 8 = (x + 2) % 8 ∧ 0 < x % 2 + y % 2 + z % 2 ∧ x + 2 < z) ∨
    ((y + z) % 8 = (x + 6) % 8 ∧ 0 < x % 2 + y % 2 + z % 2 ∧ x + 2 < z ∧
      (z ≤ x + 4 ∨ x + 1 < y) ∧ z + 2 ≠ x + y)

-- The sorted triples of value two in Theorem 13, region by region: `U`, `R` (`z < x + y`,
-- `y > 2x + 1`), `L` (`z ≥ x + y`, `y ≤ 2x`; for `x ≤ z`, `(y + 2z) % 4 = (2x + 3) % 4` says
-- `y + 2z - 2x ≡ 3 (mod 4)`) and `D` (`z ≥ x + y`, `y > 2x`).
private def ValueTwo (x y z : ℕ) : Prop :=
  (z < x + y ∧ y ≤ 2 * x + 1 ∧ ValueTwoU x y z) ∨
    (z < x + y ∧ 2 * x + 1 < y ∧ x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1) ∨
    (x + y ≤ z ∧ y ≤ 2 * x ∧ (y + 2 * z) % 4 = (2 * x + 3) % 4) ∨
    (x + y ≤ z ∧ 2 * x < y ∧ x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1)

section constructors

variable {x y z : ℕ}

private theorem valueTwo_a (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inl h.2.2⟩

private theorem valueTwo_b (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x ∧ z = x + 1 ∧ x % 4 = 3) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inl h.2.2)⟩

private theorem valueTwo_c
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inl h.2.2))⟩

private theorem valueTwo_d
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inl h.2.2)))⟩

private theorem valueTwo_e
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inl h.2.2))))⟩

private theorem valueTwo_f (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inl h.2.2)))))⟩

private theorem valueTwo_g₁
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 7) % 8 ∧ x + 4 < z ∧ y = x) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2))))))⟩

private theorem valueTwo_g₂
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 7) % 8 ∧ x + 5 < z ∧ y = x + 1) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2)))))))⟩

private theorem valueTwo_g₃
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 7) % 8 ∧ x + 2 < z ∧ z + 1 = x + y) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2))))))))⟩

private theorem valueTwo_h
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 4) % 8 ∧ x = y ∧ x % 2 = 1 ∧ x + 4 < z) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2)))))))))⟩

private theorem valueTwo_i₂ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 2) % 8 ∧
    0 < x % 2 + y % 2 + z % 2 ∧ x + 2 < z) : ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    h.2.2))))))))))⟩

private theorem valueTwo_i₆ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 6) % 8 ∧
    0 < x % 2 + y % 2 + z % 2 ∧ x + 2 < z ∧ (z ≤ x + 4 ∨ x + 1 < y) ∧ z + 2 ≠ x + y) :
    ValueTwo x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    h.2.2))))))))))⟩

private theorem valueTwo_R
    (h : z < x + y ∧ 2 * x + 1 < y ∧ x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1) : ValueTwo x y z :=
  .inr (.inl h)

private theorem valueTwo_L (h : x + y ≤ z ∧ y ≤ 2 * x ∧ (y + 2 * z) % 4 = (2 * x + 3) % 4) :
    ValueTwo x y z :=
  .inr (.inr (.inl h))

private theorem valueTwo_D (h : x + y ≤ z ∧ 2 * x < y ∧ x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1) :
    ValueTwo x y z :=
  .inr (.inr (.inr h))

end constructors

/-! ### No move joins two triples of value two -/

-- Each lemma below fixes one move, from `p` to `q = (a, b, c)`, and compares every case of
-- `ValueTwo` at `p` with every case at `q`; writing `p` as `q` plus the move avoids truncated
-- subtraction.

private theorem not_valueTwo_of_add_one_add_one_add_one {a b c : ℕ}
    (h : ValueTwo (a + 1) (b + 1) (c + 1)) : ¬ ValueTwo a b c := by
  intro h'
  unfold ValueTwo ValueTwoU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'⟩ |
      h' | h' | h' <;>
    omega

private theorem not_valueTwo_of_add_one {a b c : ℕ} (hab : a + 1 ≤ b)
    (h : ValueTwo (a + 1) b c) : ¬ ValueTwo a b c := by
  intro h'
  unfold ValueTwo ValueTwoU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'⟩ |
      h' | h' | h' <;>
    omega

private theorem not_valueTwo_of_add_one_add_two_add_one {a b c : ℕ} (hab : a ≤ b)
    (h : ValueTwo (a + 1) (b + 2) (c + 1)) : ¬ ValueTwo a b c := by
  intro h'
  unfold ValueTwo ValueTwoU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'⟩ |
      h' | h' | h' <;>
    omega

private theorem not_valueTwo_of_add_one_add_one_add_two {a b c : ℕ}
    (h : ValueTwo (a + 1) (b + 1) (c + 2)) : ¬ ValueTwo a b c := by
  intro h'
  unfold ValueTwo ValueTwoU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'⟩ |
      h' | h' | h' <;>
    omega

private theorem not_valueTwo_of_add_zero_add_one_add_zero {a b c : ℕ}
    (h : ValueTwo a (b + 1) c) : ¬ ValueTwo a b c := by
  intro h'
  unfold ValueTwo ValueTwoU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'⟩ |
      h' | h' | h' <;>
    omega

private theorem not_valueTwo_of_add_zero_add_one_add_one {a b c : ℕ} (hab : a ≤ b)
    (h : ValueTwo a (b + 1) (c + 1)) : ¬ ValueTwo a b c := by
  intro h'
  unfold ValueTwo ValueTwoU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'⟩ |
      h' | h' | h' <;>
    omega

private theorem not_valueTwo_of_add_zero_add_zero_add_one {a b c : ℕ}
    (h : ValueTwo a b (c + 1)) : ¬ ValueTwo a b c := by
  intro h'
  unfold ValueTwo ValueTwoU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'⟩ |
      h' | h' | h' <;>
    omega

-- No legal move leads from a triple of value two to another one.
private theorem not_valueTwo_of_mem_moves {x y z x' y' z' : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) (h : ValueTwo x y z) :
    ¬ ValueTwo x' y' z' := by
  have hm' := (mem_princessRosesHelperMoves_of_le hxy hyz).mp hm
  simp only [Prod.mk.injEq] at hm'
  rcases hm' with ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, hlt, rfl, rfl, rfl⟩ |
      ⟨hx, hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueTwo_of_add_one_add_one_add_one h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueTwo_of_add_one (by omega) h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 2 := ⟨y - 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueTwo_of_add_one_add_two_add_one (by omega) h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 2 := ⟨z - 2, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueTwo_of_add_one_add_one_add_two h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueTwo_of_add_zero_add_one_add_zero h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueTwo_of_add_zero_add_one_add_one (by omega) h
  · obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueTwo_of_add_zero_add_zero_add_one h


/-! ### Reaching value two

From a sorted triple outside `ValueTwo` of value neither zero nor one, a move reaches
`ValueTwo`. -/

-- The cases of `princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add` that a triple of `U ∪ R`
-- without value one avoids.
private theorem valueOne_facts {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (hUR : z < x + y)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) :
    ¬ (x = 1 ∧ y = 1 ∧ z = 1) ∧ ¬ (y = x ∧ z = x ∧ x % 4 = 3) ∧
      ¬ (y = x ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1) ∧
      ¬ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0) ∧ ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z) := by
  rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
    Prod.mk.injEq] at h1
  simpa only [not_or] using h1

-- In `U`, the move depends on the parities of `x`, `y`, `z` and on `y + z - x` modulo 8, except
-- for some triples with `y ≤ x + 2`, with `z + 2 = x + y`, or with `y = z` (`x`, `y`, `z` odd and
-- `y + z - x ≡ 7 (mod 8)`); each lemma below treats one parity pattern. The facts taken from `h1`
-- and `h2` exclude the triples of value one or two that the conditions of a branch would
-- otherwise allow.

private theorem exists_valueTwo_of_mem_U_EEO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 0) (hy : y % 2 = 0) (hz : z % 2 = 1)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rcases (by omega : (y + z - x) % 4 = 1 ∨ (y + z - x) % 8 = 3 ∨ (y + z - x) % 8 = 7) with
    hs | hs | hs
  · -- Only `[x, x, x + 1]` with `x ≡ 0 (mod 4)` remains.
    have := (valueOne_facts hxy hyz hUR h1).2.2.2.2
    exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_b (by omega)⟩
  · by_cases hd : y = x ∧ z = x + 1 ∧ x ≠ 2
    · exact ⟨_, _, _, sub_one_sub_one_sub_two_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_a (by omega)⟩
    by_cases hL : z + 1 = x + y
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_L (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₂ (by omega)⟩
  · by_cases hd : y = x ∧ z = x + 1
    · exact ⟨_, _, _, sub_one_sub_one_sub_two_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_a (by omega)⟩
    have := mt valueTwo_g₁ h2
    have := mt valueTwo_g₃ h2
    exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_i₆ (by omega)⟩

private theorem exists_valueTwo_of_mem_U_EOE {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 0) (hy : y % 2 = 1) (hz : z % 2 = 0)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rcases (by omega : (y + z - x) % 4 = 1 ∨ (y + z - x) % 8 = 3 ∨ (y + z - x) % 8 = 7) with
    hs | hs | hs
  · have := (valueOne_facts hxy hyz hUR h1).2.2.2.2
    omega
  · have := mt valueTwo_e h2
    exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_i₂ (by omega)⟩
  · have := mt valueTwo_e h2
    have := mt valueTwo_g₂ h2
    exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_i₆ (by omega)⟩

private theorem exists_valueTwo_of_mem_U_EOO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 0) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rcases (by omega : (y + z - x) % 8 = 0 ∨ (y + z - x) % 8 = 2 ∨ (y + z - x) % 8 = 4 ∨
      (y + z - x) % 8 = 6) with hs | hs | hs | hs
  · by_cases h₁ : y = x + 1 ∧ z = x + 3
    · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_e (by omega)⟩
    by_cases h₂ : y = x + 1
    · have := mt valueTwo_c h2
      exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_g₁ (by omega)⟩
    by_cases h₃ : z + 2 = x + y
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_g₃ (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_i₆ (by omega)⟩
  · have := mt valueTwo_i₂ h2
    have := (valueOne_facts hxy hyz hUR h1).2.2.2.1
    omega
  · by_cases hL : z + 2 = x + y
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_L (by omega)⟩
    · have := mt valueTwo_c h2
      exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_i₂ (by omega)⟩
  · have := mt valueTwo_i₆ h2
    have := (valueOne_facts hxy hyz hUR h1).2.2.2.1
    exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueTwo_h (by omega)⟩

private theorem exists_valueTwo_of_mem_U_OEE {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 0) (hz : z % 2 = 0)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rcases (by omega : (y + z - x) % 4 = 1 ∨ (y + z - x) % 8 = 3 ∨ (y + z - x) % 8 = 7) with
    hs | hs | hs
  · -- Only `[x, x + 1, x + 1]` with `x ≡ 3 (mod 4)` remains.
    have := (valueOne_facts hxy hyz hUR h1).2.2.2.2
    exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_b (by omega)⟩
  · by_cases h₁ : y = x + 1 ∧ z = x + 1 ∧ x ≠ 1
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_a (by omega)⟩
    by_cases hL : z + 1 = x + y
    · by_cases hD : y = 2 * x
      · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_D (by omega)⟩
      · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_L (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₂ (by omega)⟩
  · by_cases h₁ : y = x + 1 ∧ z = x + 1
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_a (by omega)⟩
    by_cases h₂ : y = x + 1 ∧ z = x + 5
    · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₆ (by omega)⟩
    have := mt valueTwo_g₂ h2
    have := mt valueTwo_g₃ h2
    exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_i₆ (by omega)⟩

private theorem exists_valueTwo_of_mem_U_OEO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 0) (hz : z % 2 = 1)
    (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rcases (by omega : (y + z - x) % 8 = 0 ∨ (y + z - x) % 8 = 2 ∨ (y + z - x) % 8 = 4 ∨
      (y + z - x) % 8 = 6) with hs | hs | hs | hs
  · by_cases h₁ : y = x + 1 ∧ z ≠ x + 4
    · by_cases h₂ : z = x + 2
      · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_e (by omega)⟩
      · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_g₂ (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₆ (by omega)⟩
  · have := mt valueTwo_i₂ h2
    exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_b (by omega)⟩
  · by_cases h₁ : y = x + 1 ∧ z = x + 2
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_e (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₂ (by omega)⟩
  · by_cases h₁ : z + 2 = x + y
    · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_g₃ (by omega)⟩
    have := mt valueTwo_i₆ h2
    by_cases h₂ : z ≤ x + 2
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_b (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_h (by omega)⟩

private theorem exists_valueTwo_of_mem_U_OOE {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 0)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rcases (by omega : (y + z - x) % 8 = 0 ∨ (y + z - x) % 8 = 2 ∨ (y + z - x) % 8 = 4 ∨
      (y + z - x) % 8 = 6) with hs | hs | hs | hs
  · by_cases h₁ : y = x
    · by_cases h₂ : z = x + 3
      · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_d (by omega)⟩
      · have := mt valueTwo_b h2
        exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_g₁ (by omega)⟩
    by_cases h₂ : z + 2 = x + y
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_g₃ (by omega)⟩
    by_cases h₃ : y = x + 2 ∧ z = x + 5
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₆ (by omega)⟩
    by_cases h₄ : y = x + 2 ∧ x + 5 < z
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_g₂ (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_i₆ (by omega)⟩
  · have := mt valueTwo_i₂ h2
    have := (valueOne_facts hxy hyz hUR h1).2.2.1
    omega
  · by_cases h₁ : y = x
    · have := mt valueTwo_b h2
      have := mt valueTwo_h h2
      exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_d (by omega)⟩
    by_cases hL : z + 2 = x + y
    · by_cases hD : y = 2 * x + 1
      · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
          (by omega), valueTwo_D (by omega)⟩
      · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
          (by omega), valueTwo_L (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_i₂ (by omega)⟩
  · have := mt valueTwo_i₆ h2
    have := (valueOne_facts hxy hyz hUR h1).2.2.1
    exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_g₂ (by omega)⟩

private theorem exists_valueTwo_of_mem_U_OOO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rcases (by omega : (y + z - x) % 4 = 1 ∨ (y + z - x) % 8 = 3 ∨ (y + z - x) % 8 = 7) with
    hs | hs | hs
  · -- Only `[x, x, x]` with `x ≡ 1 (mod 4)` remains, which has value one or two.
    have := (valueOne_facts hxy hyz hUR h1).1
    have := (valueOne_facts hxy hyz hUR h1).2.2.2.2
    have := mt valueTwo_a h2
    omega
  · by_cases h₁ : x < y
    · have := mt valueTwo_f h2
      exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz h₁,
        valueTwo_i₂ (by omega)⟩
    · have := (valueOne_facts hxy hyz hUR h1).2.1
      have := mt valueTwo_d h2
      exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₂ (by omega)⟩
  · by_cases h₁ : y < z
    · have := mt valueTwo_d h2
      have := mt valueTwo_g₁ h2
      exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz h₁,
        valueTwo_i₆ (by omega)⟩
    · have := (valueOne_facts hxy hyz hUR h1).2.1
      have := mt valueTwo_f h2
      exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_i₆ (by omega)⟩

-- In `R`, the move depends only on the parities; its result lies in `R`, in `D` or, from
-- `y = 2x + 2`, in `U`. A triple of `R` with `y + z - x ≡ 1 (mod 4)` has value one.
private theorem exists_valueTwo_of_mem_R {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hR : 2 * x + 1 < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  have h₁ := (valueOne_facts hxy hyz hUR h1).2.2.2.2
  have h₂ := mt valueTwo_R h2
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · omega
  · -- `[E, E, O]`
    by_cases hU : y = 2 * x + 2
    · by_cases hD : z + 1 = x + y
      · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_D (by omega)⟩
      rcases (by omega : (y + z - x) % 8 = 3 ∨ (y + z - x) % 8 = 7) with hs | hs
      · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_i₂ (by omega)⟩
      · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueTwo_i₆ (by omega)⟩
    by_cases hD : z + 1 = x + y
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_D (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_R (by omega)⟩
  · -- `[E, O, E]`
    exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_R (by omega)⟩
  · omega
  · -- `[O, E, E]`
    by_cases hD : z + 1 = x + y
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_D (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_R (by omega)⟩
  · -- `[O, E, O]`
    exact ⟨_, _, _, sub_one_sub_one_sub_two_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueTwo_R (by omega)⟩
  · -- `[O, O, E]`
    by_cases hD : z + 2 < x + y
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_R (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueTwo_D (by omega)⟩
  · -- `[O, O, O]`
    by_cases hD : z + 1 = x + y
    · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_D (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_R (by omega)⟩

-- In `L`, the move depends on the parity of `y`, on `y + 2z - 2x` modulo 4 and on whether `x < y`;
-- a triple of `L` of parity `[E, E, O]` has value one.
private theorem exists_valueTwo_of_mem_L {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hL : y ≤ 2 * x) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  have h₂ := mt valueTwo_L h2
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · rcases (by omega : (y + 2 * z) % 4 = (2 * x) % 4 ∨ (y + 2 * z) % 4 = (2 * x + 2) % 4) with
      ht | ht
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_L (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_L (by omega)⟩
  · by_cases h₁ : x < y
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega) h₁,
        valueTwo_L (by omega)⟩
    by_cases h₃ : x = 1
    · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_D (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_L (by omega)⟩

-- In `D`, the move depends only on the parities.
private theorem exists_valueTwo_of_mem_D {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hD : 2 * x < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  have h₂ := mt valueTwo_D h2
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · omega
  · omega
  · -- `[E, O, E]`
    by_cases hR : z = x + y
    · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_R (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueTwo_D (by omega)⟩
  · omega
  · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_D (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_one_sub_two_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueTwo_D (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueTwo_D (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueTwo_D (by omega)⟩

-- From a sorted triple that is not all even and has neither value one nor value two, a legal move
-- reaches value two.
private theorem exists_valueTwo_mem_moves {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h0 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 0))
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1)) (h2 : ¬ ValueTwo x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueTwo x' y' z' := by
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  have hA : 0 < x % 2 + y % 2 + z % 2 := by omega
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
        rcases Nat.mod_two_eq_zero_or_one z with hz | hz
      · omega
      · exact exists_valueTwo_of_mem_U_EEO hxy hyz hUR hU hx hy hz h1 h2
      · exact exists_valueTwo_of_mem_U_EOE hxy hyz hUR hU hx hy hz h1 h2
      · exact exists_valueTwo_of_mem_U_EOO hxy hyz hUR hU hx hy hz h1 h2
      · exact exists_valueTwo_of_mem_U_OEE hxy hyz hUR hU hx hy hz h1 h2
      · exact exists_valueTwo_of_mem_U_OEO hxy hyz hUR hU hx hy hz h2
      · exact exists_valueTwo_of_mem_U_OOE hxy hyz hUR hU hx hy hz h1 h2
      · exact exists_valueTwo_of_mem_U_OOO hxy hyz hUR hU hx hy hz h1 h2
    · exact exists_valueTwo_of_mem_R hxy hyz hUR hR hA h1 h2
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hLD, Nat.even_iff,
      Nat.even_iff, Nat.odd_iff] at h1
    rcases le_or_gt y (2 * x) with hL | hD
    · exact exists_valueTwo_of_mem_L hxy hyz hLD hL hA h1 h2
    · exact exists_valueTwo_of_mem_D hxy hyz hLD hD hA h1 h2

/-! ### The sorted triples of value two -/

-- No triple of value two is all even.
private theorem not_allEven_of_valueTwo {x y z : ℕ} (h : ValueTwo x y z) :
    ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) := by
  unfold ValueTwo ValueTwoU at h
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;> omega

-- No triple of value two in `U ∪ R` has value one there: first the four special cases of
-- `princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add`, then the general one.
private theorem not_valueOne_special_of_valueTwo {x y z : ℕ} (h : ValueTwo x y z) :
    ¬ ((x = 1 ∧ y = 1 ∧ z = 1) ∨ (y = x ∧ z = x ∧ x % 4 = 3) ∨
      (y = x ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1) ∨ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0)) := by
  unfold ValueTwo ValueTwoU at h
  rintro (h' | h' | h' | h') <;>
    rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;> omega

private theorem not_valueOne_general_of_valueTwo {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (h : ValueTwo x y z) : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z) := by
  -- With `x ≤ y + z`, `omega` need not split on the truncated subtraction.
  have hsub : x ≤ y + z := Nat.le_add_right_of_le hxy
  unfold ValueTwo ValueTwoU at h
  intro h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h <;> omega

private theorem not_valueOne_of_valueTwo_of_lt_add {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (h : ValueTwo x y z) :
    ¬ ((x, y, z) = (1, 1, 1) ∨ (y = x ∧ z = x ∧ x % 4 = 3) ∨
      (y = x ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1) ∨ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0) ∨
      ((y + z - x) % 4 = 1 ∧ x + 1 < z)) := by
  rw [Prod.mk.injEq, Prod.mk.injEq]
  rintro (h' | h' | h' | h' | h')
  · exact not_valueOne_special_of_valueTwo h (.inl h')
  · exact not_valueOne_special_of_valueTwo h (.inr (.inl h'))
  · exact not_valueOne_special_of_valueTwo h (.inr (.inr (.inl h')))
  · exact not_valueOne_special_of_valueTwo h (.inr (.inr (.inr h')))
  · exact not_valueOne_general_of_valueTwo hxy hUR h h'

-- No triple of value two in `L ∪ D` has parity `[E, E, O]`, the value-one pattern there.
private theorem not_valueOne_of_valueTwo_of_add_le {x y z : ℕ} (hLD : x + y ≤ z)
    (h : ValueTwo x y z) : ¬ (Even x ∧ Even y ∧ Odd z) := by
  rw [Nat.even_iff, Nat.even_iff, Nat.odd_iff]
  unfold ValueTwo ValueTwoU at h
  rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩ | h | h <;> omega

-- The sorted triples of value two are those of `ValueTwo`.
private theorem princessRosesHelper_equiv_nimHeap_two_iff_valueTwo {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) : Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) ↔ ValueTwo x y z := by
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (princessRosesHelper (x, y, z)) 2
    {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} {p | ValueTwo p.1 p.2.1 p.2.2} ?_ ?_
    (p := (x, y, z)) ⟨hxy, hyz⟩
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ hq
    obtain ⟨-, -, -, hab, hbc, -⟩ := mem_princessRosesHelperMoves.mp hq
    exact ⟨hab, hbc⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc⟩
    dsimp only at hab hbc
    -- Changing the start of the helper game gives the helper game started there.
    change ValueTwo a b c ↔ (∀ m < 2, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ∧
      ∀ q ∈ princessRosesHelperMoves (a, b, c), ¬ ValueTwo q.1 q.2.1 q.2.2
    constructor
    · intro hV
      refine ⟨fun m hm hm' => ?_, fun ⟨a', b', c'⟩ hq => not_valueTwo_of_mem_moves hab hbc hq hV⟩
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · rw [princessRosesHelper_equiv_nimHeap_zero_iff a b c hab hbc, Nat.even_iff, Nat.even_iff,
          Nat.even_iff] at hm'
        exact not_allEven_of_valueTwo hV hm'
      · rcases Nat.lt_or_ge c (a + b) with hUR | hLD
        · exact not_valueOne_of_valueTwo_of_lt_add hab hUR hV
            ((princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add a b c hab hbc hUR).mp hm')
        · exact not_valueOne_of_valueTwo_of_add_le hLD hV
            ((princessRosesHelper_equiv_nimHeap_one_iff_of_add_le a b c hab hbc hLD).mp hm')
    · rintro ⟨h01, hnone⟩
      by_contra hV
      obtain ⟨a', b', c', hq, hV'⟩ :=
        exists_valueTwo_mem_moves hab hbc (h01 0 (by decide)) (h01 1 (by decide)) hV
      exact hnone (a', b', c') hq hV'

-- On `U`, `ValueTwo` says what Theorem 13 lists for the value two, with `Odd` and `Even` written
-- as residues modulo 2.
private theorem rhs_of_valueTwo_of_mem_U {x y z : ℕ} (hxy : x ≤ y)
    (hU : z < x + y ∧ y ≤ 2 * x + 1) (h : ValueTwo x y z) :
    (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1) ∨
      (y = x ∧ z = x + 1 ∧ x % 4 = 3) ∨
      (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2) ∨
      (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1) ∨
      (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0) ∨
      (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3) ∨
      ((y + z - x) % 8 = 7 ∧
        ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))) ∨
      ((y + z - x) % 8 = 4 ∧ x = y ∧ x % 2 = 1 ∧ x + 4 < z) ∨
      ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
        ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧
        ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2)) := by
  unfold ValueTwo ValueTwoU at h
  rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h⟩ | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, .inl h.2⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, .inr (.inl h.2)⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, .inr (.inr ⟨h.2.1,
      by omega⟩)⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, h.2⟩)))))))
  · obtain ⟨hs, hA, hz⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, hz, by omega,
      by omega⟩)))))))
  · obtain ⟨hs, hA, hz, hy, hne⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, hz, by omega,
      by omega⟩)))))))
  all_goals exfalso; omega

-- The converse of `rhs_of_valueTwo_of_mem_U`.
private theorem valueTwo_of_rhs_of_mem_U {x y z : ℕ} (hU : z < x + y ∧ y ≤ 2 * x + 1)
    (h : (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1) ∨
      (y = x ∧ z = x + 1 ∧ x % 4 = 3) ∨
      (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2) ∨
      (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1) ∨
      (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0) ∨
      (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3) ∨
      ((y + z - x) % 8 = 7 ∧
        ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))) ∨
      ((y + z - x) % 8 = 4 ∧ x = y ∧ x % 2 = 1 ∧ x + 4 < z) ∨
      ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
        ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧
        ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2))) : ValueTwo x y z := by
  rcases h with h | h | h | h | h | h | ⟨hs, h | h | h⟩ | h | ⟨hs, hA, hz, hy, hne⟩
  · exact valueTwo_a ⟨hU.1, hU.2, h⟩
  · exact valueTwo_b ⟨hU.1, hU.2, h⟩
  · exact valueTwo_c ⟨hU.1, hU.2, h⟩
  · exact valueTwo_d ⟨hU.1, hU.2, h⟩
  · exact valueTwo_e ⟨hU.1, hU.2, h⟩
  · exact valueTwo_f ⟨hU.1, hU.2, h⟩
  · exact valueTwo_g₁ ⟨hU.1, hU.2, by omega, h⟩
  · exact valueTwo_g₂ ⟨hU.1, hU.2, by omega, h⟩
  · exact valueTwo_g₃ ⟨hU.1, hU.2, by omega, h.1, by omega⟩
  · exact valueTwo_h ⟨hU.1, hU.2, by omega, h.2⟩
  · rcases (by omega : (y + z - x) % 8 = 2 ∨ (y + z - x) % 8 = 6) with hs' | hs'
    · exact valueTwo_i₂ ⟨hU.1, hU.2, by omega, by omega, hz⟩
    · exact valueTwo_i₆ ⟨hU.1, hU.2, by omega, by omega, hz, by omega, by omega⟩

/-- **P&R Helper positions of Sprague–Grundy value 2 on region U.** For natural numbers
$x \le y \le z$ with $z < x + y$ and $y \le 2x + 1$ (the region $U$), write $s = y + z - x$. The
P&R Helper game started at $[x, y, z]$ is equivalent to the Nim heap of size $2$ (that is, has
Sprague–Grundy value $2$) if and only if one of the following holds:
(a) $y = x$, $z = x$, $x \equiv 1 \pmod 4$ and $x \ne 1$;
(b) $y = x$, $z = x + 1$ and $x \equiv 3 \pmod 4$;
(c) $y = x + 1$, $z = x + 1$, $x \equiv 2 \pmod 4$ and $x \ne 2$;
(d) $y = x$, $z = x + 2$, $x \equiv 1 \pmod 4$ and $x \ne 1$;
(e) $y = x + 1$, $z = x + 2$, $x \equiv 0 \pmod 4$ and $x \ne 0$;
(f) $y = x + 2$, $z = x + 2$ and $x \equiv 3 \pmod 4$;
(g) $s \equiv 7 \pmod 8$, and either $z > x + 4$ and $y = x$, or $z > x + 5$ and $y = x + 1$,
or $z > x + 2$ and $z = x + y - 1$;
(h) $s \equiv 4 \pmod 8$, $y = x$, $x$ is odd and $z > x + 4$;
(i) $s \equiv 2 \pmod 4$, $x$, $y$, $z$ are not all even, $z > x + 2$, it is not the case that
$s \equiv 6 \pmod 8$, $z > x + 4$ and $y \le x + 1$, and it is not the case that
$s \equiv 6 \pmod 8$ and $z = x + y - 2$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), value `2` on `U`. -/
public theorem princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) ↔
      (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1) ∨
        (y = x ∧ z = x + 1 ∧ x % 4 = 3) ∨
        (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2) ∨
        (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1) ∨
        (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0) ∨
        (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3) ∨
        ((y + z - x) % 8 = 7 ∧
          ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))) ∨
        ((y + z - x) % 8 = 4 ∧ x = y ∧ Odd x ∧ x + 4 < z) ∨
        ((y + z - x) % 4 = 2 ∧ ¬ (Even x ∧ Even y ∧ Even z) ∧ x + 2 < z ∧
          ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧
          ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2)) := by
  rw [princessRosesHelper_equiv_nimHeap_two_iff_valueTwo hxy hyz]
  simp only [Nat.odd_iff, Nat.even_iff]
  exact ⟨rhs_of_valueTwo_of_mem_U hxy hU, valueTwo_of_rhs_of_mem_U hU⟩

-- For `x ≤ y ≤ z` with `z < x + y` and `y > 2x + 1` (the region `R`), `[x, y, z]` has value two
-- exactly when it has parity `[E, O, O]` (Theorem 13, third bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `R`.
public theorem princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hR : z < x + y ∧ 2 * x + 1 < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) ↔ Even x ∧ Odd y ∧ Odd z := by
  rw [princessRosesHelper_equiv_nimHeap_two_iff_valueTwo hxy hyz, Nat.even_iff, Nat.odd_iff,
    Nat.odd_iff]
  constructor
  · rintro (⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · exact h
    all_goals omega
  · exact fun h => valueTwo_R ⟨hR.1, hR.2, h⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y ≤ 2x` (the region `L`), `[x, y, z]` has value two
-- exactly when `y + 2z - 2x ≡ 3 (mod 4)` (Theorem 13, third bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `L`.
public theorem princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hL : x + y ≤ z ∧ y ≤ 2 * x) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) ↔ (y + 2 * z - 2 * x) % 4 = 3 := by
  rw [princessRosesHelper_equiv_nimHeap_two_iff_valueTwo hxy hyz]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩) <;> omega
  · exact fun h => valueTwo_L ⟨hL.1, hL.2, by omega⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y > 2x` (the region `D`), `[x, y, z]` has value two
-- exactly when it has parity `[E, O, O]` (Theorem 13, third bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `D`.
public theorem princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hD : x + y ≤ z ∧ 2 * x < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) ↔ Even x ∧ Odd y ∧ Odd z := by
  rw [princessRosesHelper_equiv_nimHeap_two_iff_valueTwo hxy hyz, Nat.even_iff, Nat.odd_iff,
    Nat.odd_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩)
    all_goals first | exact h | omega
  · exact fun h => valueTwo_D ⟨hD.1, hD.2, h⟩

end MetaMathlibExt
