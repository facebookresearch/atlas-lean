/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Order.Fin.Basic

/-!
# A normal form for permutations of `Fin n` as products of transpositions

Every permutation `σ` of `Fin n` is, in exactly one way, a product of transpositions
`swap a₁ b₁ * swap a₂ b₂ * ⋯` with `aᵢ < bᵢ` and `b₁ > b₂ > ⋯` strictly decreasing.

Existence and uniqueness are proved together, by induction on a bound `m ≤ n`: if `σ` fixes every
element at or above `m`, then `σ` has exactly one such factorization with all `bᵢ < m`. In the step
to `m + 1`, let `z` be the element with value `m`. If `σ` moves `z`, the list must start with
`swap (σ z) z`, and the rest of the list factors `swap (σ z) z * σ`, which fixes every element at or
above `m`. If `σ` fixes `z`, then no transposition in the list involves `z`, and the bound `m`
already applies. The normal form is the case `m = n`.

## Main results

* `Equiv.Perm.existsUnique_swap_list_prod_eq`: existence and uniqueness of the normal form.
-/

@[expose] public section

open Equiv

/-- A product of transpositions `swap p.1 p.2` with `p.1 < p.2 < x` for each pair fixes `x`. -/
private theorem prod_apply_of_lt {n : ℕ} {x : Fin n} {l : List (Fin n × Fin n)}
    (h : ∀ p ∈ l, p.1 < p.2 ∧ p.2 < x) : (l.map fun p => swap p.1 p.2).prod x = x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih fun q hq => h q (.tail _ hq)]
    exact swap_apply_of_ne_of_ne (hp.1.trans hp.2).ne' hp.2.ne'

/-- For `m ≤ n`, a permutation `σ` of `Fin n` that fixes every `x` with `m ≤ x` is the product of a
unique list of transpositions `swap p.1 p.2` with `p.1 < p.2` and `p.2 < m` for each pair and
strictly decreasing second components. -/
private theorem existsUnique_of_fixes {n : ℕ} : ∀ m ≤ n, ∀ σ : Perm (Fin n),
    (∀ x : Fin n, m ≤ x → σ x = x) → ∃! l : List (Fin n × Fin n),
      (∀ p ∈ l, p.1 < p.2 ∧ (p.2 : ℕ) < m) ∧ l.Pairwise (fun a b => a.2 > b.2) ∧
        (l.map fun p => swap p.1 p.2).prod = σ
  | 0, _, σ, hσ => ⟨[], ⟨by simp, .nil, (Equiv.ext fun x => hσ x x.val.zero_le).symm⟩,
      fun l hl => List.eq_nil_iff_forall_not_mem.2 fun p hp => Nat.not_lt_zero _ (hl.1 p hp).2⟩
  | m + 1, hm, σ, hσ => by
    let z : Fin n := ⟨m, hm⟩
    -- A list of this form with entries below `m + 1` either has all its entries below `m`, or is
    -- `(a, z) :: l'` with `a < z` and all entries of `l'` below `m`.
    have split {l : List (Fin n × Fin n)} (h : ∀ p ∈ l, p.1 < p.2 ∧ (p.2 : ℕ) < m + 1)
        (hl : l.Pairwise fun a b => a.2 > b.2) : (∀ p ∈ l, p.1 < p.2 ∧ (p.2 : ℕ) < m) ∨
          ∃ a l', l = (a, z) :: l' ∧ a < z ∧ ∀ p ∈ l', p.1 < p.2 ∧ (p.2 : ℕ) < m := by
      cases l with
      | nil => simp
      | cons p l =>
        obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
        have hlt := (List.pairwise_cons.1 hl).1
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1.2 with hp | hp
        · exact .inl (List.forall_mem_cons.2
            ⟨⟨h1.1, hp⟩, fun q hq => ⟨(h2 q hq).1, (Fin.lt_def.1 (hlt q hq)).trans hp⟩⟩)
        · have hz : p.2 = z := Fin.ext hp
          exact .inr ⟨p.1, l, hz ▸ rfl, hz ▸ h1.1, fun q hq => ⟨(h2 q hq).1, hp ▸ hlt q hq⟩⟩
    have weaken {l : List (Fin n × Fin n)} (h : ∀ p ∈ l, p.1 < p.2 ∧ (p.2 : ℕ) < m) :
        ∀ p ∈ l, p.1 < p.2 ∧ (p.2 : ℕ) < m + 1 := fun p hp =>
      ⟨(h p hp).1, (h p hp).2.trans m.lt_succ_self⟩
    by_cases hz : σ z = z
    · obtain ⟨l, ⟨h1, h2, h3⟩, hu⟩ := existsUnique_of_fixes m (by omega) σ fun x hx =>
        hx.eq_or_lt.elim (fun h => (Fin.ext h : z = x) ▸ hz) (hσ x)
      refine ⟨l, ⟨weaken h1, h2, h3⟩, fun k ⟨k1, k2, k3⟩ => ?_⟩
      rcases split k1 k2 with h | ⟨a, k, rfl, ha, h⟩
      · exact hu k ⟨h, k2, k3⟩
      · rw [List.map_cons, List.prod_cons] at k3
        rw [← k3, Perm.mul_apply, prod_apply_of_lt h, swap_apply_right] at hz
        exact absurd hz ha.ne
    · have hlt : σ z < z :=
        lt_of_le_of_ne (not_lt.1 fun h => h.ne' (σ.injective (hσ _ h))) hz
      obtain ⟨l, ⟨h1, h2, h3⟩, hu⟩ := existsUnique_of_fixes m (by omega) (swap (σ z) z * σ)
        fun x hx => by
          rcases hx.eq_or_lt with h | h
          · rw [← (Fin.ext h : z = x), Perm.mul_apply, swap_apply_left]
          · rw [Perm.mul_apply, hσ x h]
            exact swap_apply_of_ne_of_ne (hlt.trans h).ne' (Fin.ne_of_gt h)
      refine ⟨(σ z, z) :: l, ⟨List.forall_mem_cons.2 ⟨⟨hlt, m.lt_succ_self⟩, weaken h1⟩,
        List.pairwise_cons.2 ⟨fun p hp => (h1 p hp).2, h2⟩, ?_⟩, fun k ⟨k1, k2, k3⟩ => ?_⟩
      · rw [List.map_cons, List.prod_cons, h3, swap_mul_self_mul]
      · rcases split k1 k2 with h | ⟨a, k, rfl, ha, h⟩
        · exact absurd (k3 ▸ prod_apply_of_lt h) hz
        · rw [List.map_cons, List.prod_cons] at k3
          obtain rfl : σ z = a := by rw [← k3, Perm.mul_apply, prod_apply_of_lt h, swap_apply_right]
          rw [hu k ⟨h, k2.of_cons, eq_inv_mul_of_mul_eq k3⟩]

namespace Equiv.Perm

/-- Every permutation `σ` of `Fin n` is the product of a unique list of transpositions
`swap p.1 p.2` with `p.1 < p.2` for each pair and strictly decreasing second components. -/
theorem existsUnique_swap_list_prod_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃! l : List (Fin n × Fin n),
      (∀ p ∈ l, p.1 < p.2) ∧
      l.Pairwise (fun a b => a.2 > b.2) ∧
      (l.map (fun p => Equiv.swap p.1 p.2)).prod = σ := by
  simpa using existsUnique_of_fixes n le_rfl σ fun x hx => absurd x.2 hx.not_gt

end Equiv.Perm
