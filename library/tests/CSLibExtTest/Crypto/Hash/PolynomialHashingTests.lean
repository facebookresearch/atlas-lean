/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.UniversalHashing
public import CSLibExt.Crypto.Hash.PolynomialHashing

import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for polynomial universal hashing

Boundary and non-vacuity checks for `Cslib.Crypto.PolynomialHashing`: the coefficient order of
`polyHash`, constant hashes are not universal in either library notion, the bound `ℓ / |F|` is
attained at `ℓ = 1`, the leading term is needed for messages of different lengths, the length
`0` edge case, and Lemma 7.2 at concrete parameters.
-/

@[expose] public section

namespace Cslib.Crypto.PolynomialHashing.Tests

open Cslib.Crypto.BoundedUniversalHashing

/-- **Collision probability of an always-colliding pair.** If two inputs collide under every
key and the key type is nonempty, their collision probability is `1`. -/
private theorem collisionProbability_eq_one_of_forall_eq {K Input Output : Type*} [Fintype K]
    (hash : K → Input → Output) (x y : Input) (hK : Nonempty K)
    (h : ∀ k : K, hash k x = hash k y) :
    collisionProbability hash x y = 1 := by
  unfold collisionProbability
  let p := fun k : K => hash k x = hash k y
  change ((@Finset.filter K p (fun k => Classical.propDecidable (p k)) Finset.univ).card :
    ℝ) / Fintype.card K = 1
  have hfil : @Finset.filter K p (fun k => Classical.propDecidable (p k)) Finset.univ =
      Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (h k)
  rw [hfil, Finset.card_univ]
  have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr hK
  exact div_self (by exact_mod_cast ne_of_gt hpos)

/-- **Coefficient order.** In `ZMod 7`, `polyHash 2 [3, 4] = 2 ^ 2 + 3 * 2 + 4 = 14 = 0`. The
reversed order `2 ^ 2 + 4 * 2 + 3 = 15` would give `1`. -/
theorem polyHash_two_three_four : polyHash (2 : ZMod 7) [3, 4] = 0 := by
  decide

/-- **A constant hash is not bounded universal.** If the input type has two distinct elements,
a hash that ignores both key and input is not `ε`-bounded universal for any `ε < 1`: the two
inputs collide under every key. -/
theorem const_not_isBoundedUniversal {K M Y : Type*} [Fintype K] (c : Y) {x y : M}
    (hxy : x ≠ y) {ε : ℝ} (hε : ε < 1) :
    ¬ IsBoundedUniversal (fun (_ : K) (_ : M) => c) ε := by
  intro h
  obtain ⟨hne, -, hbound⟩ := h
  have hle := hbound x y hxy
  have heq := collisionProbability_eq_one_of_forall_eq (fun (_ : K) (_ : M) => c) x y hne
    (fun _ => rfl)
  rw [heq] at hle
  linarith

/-- **A constant indexed family is not universal.** For `m ≥ 2` and two distinct keys, a family
whose every member is the same constant function to `Fin m` is not universal on any index set:
all members collide on the two keys, while universality allows at most a `1 / m` fraction. -/
theorem const_not_isUniversalOn {ι α : Type*} {m : ℕ} (hm : 2 ≤ m) (s : Finset ι)
    (c : Fin m) {x y : α} (hxy : x ≠ y) :
    ¬ Cslib.Algorithms.Lean.UniversalHashing.IsUniversalOn s (fun (_ : ι) (_ : α) => c) := by
  intro h
  obtain ⟨-, hne, hbound⟩ := h
  have hle := hbound x y hxy
  change (s.filter (fun _ : ι => c = c)).card * m ≤ s.card at hle
  have hfil : s.filter (fun _ : ι => c = c) = s :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  rw [hfil] at hle
  obtain ⟨i, hi⟩ := hne
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
  have h2 : s.card * 2 ≤ s.card * m := by gcongr
  have h3 : s.card * 2 ≤ s.card := le_trans h2 hle
  omega

/-- **The bound is attained at length one.** Over a finite field `F`, the empty message and the
message `(a)` collide under exactly one key, `1 - a`, so their collision probability is
`1 / |F|`. -/
theorem collisionProbability_polyHash_nil_singleton {F : Type*} [Field F] [Fintype F]
    (a : F) :
    collisionProbability (fun (k : F) (m : List F) => polyHash k m) [] [a] =
      1 / Fintype.card F := by
  have hnil : ∀ k : F, polyHash k [] = 1 := fun k => rfl
  have hsingle : ∀ k : F, polyHash k [a] = k + a := fun k => by simp [polyHash]
  unfold collisionProbability
  let p := fun k : F => polyHash k [] = polyHash k [a]
  change ((@Finset.filter F p (fun k => Classical.propDecidable (p k)) Finset.univ).card :
    ℝ) / Fintype.card F = 1 / Fintype.card F
  have hkeys : @Finset.filter F p (fun k => Classical.propDecidable (p k)) Finset.univ =
      {1 - a} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    show polyHash k [] = polyHash k [a] ↔ k = 1 - a
    rw [hnil k, hsingle k]
    constructor
    · intro h
      have h2 : (1 : F) - a = k + a - a := congrArg (· - a) h
      rw [add_sub_cancel_right] at h2
      exact h2.symm
    · intro h
      rw [h, sub_add_cancel]
  rw [hkeys]
  simp

/-- **The bound cannot be lowered at length one.** On messages of length at most `1`, the
polynomial hash over a finite field `F` is not `ε`-bounded universal for any `ε < 1 / |F|`. -/
theorem polyHash_not_isBoundedUniversal_of_lt {F : Type*} [Field F] [Fintype F] {ε : ℝ}
    (hε : ε < 1 / Fintype.card F) :
    ¬ IsBoundedUniversal (fun (k : F) (m : {m : List F // m.length ≤ 1}) => polyHash k m.1) ε := by
  intro h
  obtain ⟨hne, -, hbound⟩ := h
  obtain ⟨a⟩ := hne
  have h0 : ([] : List F).length ≤ 1 := by simp
  have h1 : ([a] : List F).length ≤ 1 := by simp
  have hne' : (⟨[], h0⟩ : {m : List F // m.length ≤ 1}) ≠ ⟨[a], h1⟩ := by simp
  have hle := hbound _ _ hne'
  have heq : collisionProbability
      (fun (k : F) (m : {m : List F // m.length ≤ 1}) => polyHash k m.1)
      ⟨[], h0⟩ ⟨[a], h1⟩ = 1 / Fintype.card F :=
    collisionProbability_polyHash_nil_singleton a
  rw [heq] at hle
  linarith

/-- **The leading term is needed.** Horner evaluation from `0`, which drops the leading term
`k ^ v`, is not `ε`-bounded universal for any `ε < 1` on messages of length at most `ℓ ≥ 1`:
the empty message and the message `(0)` both hash to `0` under every key. -/
theorem foldl_zero_not_isBoundedUniversal {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : ε < 1) :
    ¬ IsBoundedUniversal
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => m.1.foldl (fun t a => t * k + a) 0) ε := by
  intro h
  obtain ⟨hne, -, hbound⟩ := h
  have h0 : ([] : List F).length ≤ ℓ := by simp
  have h1 : ([0] : List F).length ≤ ℓ := by simpa using hℓ
  have hne' : (⟨[], h0⟩ : {m : List F // m.length ≤ ℓ}) ≠ ⟨[0], h1⟩ := by simp
  have hle := hbound _ _ hne'
  have heq := collisionProbability_eq_one_of_forall_eq
    (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => m.1.foldl (fun t a => t * k + a) 0)
    ⟨[], h0⟩ ⟨[0], h1⟩ hne (fun k => by
      show List.foldl (fun t a => t * k + a) 0 ([] : List F) =
        List.foldl (fun t a => t * k + a) 0 ([0] : List F)
      simp)
  rw [heq] at hle
  linarith

/-- **Length zero.** On messages of length at most `0`, only the empty message, the polynomial
hash is `0`-bounded universal. -/
theorem polyHash_isBoundedUniversal_length_zero {F : Type*} [Field F] [Fintype F] :
    IsBoundedUniversal (fun (k : F) (m : {m : List F // m.length ≤ 0}) => polyHash k m.1) 0 := by
  refine ⟨⟨0⟩, le_rfl, fun x y hxy => ?_⟩
  have hx : x.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hy : y.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact absurd (Subtype.ext (by rw [hx, hy])) hxy

/-- **Lemma 7.2 at concrete parameters.** With `p = 7` and `ℓ = 3`, the polynomial hash is
`3 / 7`-bounded universal. -/
theorem polyHash_isBoundedUniversal_seven_three :
    IsBoundedUniversal
      (fun (k : ZMod 7) (m : {m : List (ZMod 7) // m.length ≤ 3}) => polyHash k m.1)
      (3 / 7 : ℝ) := by
  have hfact : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact_mod_cast @polyHash_isBoundedUniversal_zmod 7 3 hfact

end Cslib.Crypto.PolynomialHashing.Tests
