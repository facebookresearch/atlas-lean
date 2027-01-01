/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Degrees
public import MathlibExt.Computability.KleeneO
import Mathlib.Data.Nat.Prime.Basic

/-!
# The jump hierarchy along Kleene notations

The recursion follows the strict predecessor relation on notation codes. At a limit,
the pairing records the index of each constituent set in the given sequence.
-/

public section

namespace Cslib.Decidability

open KleeneO
open Denumerable (ofNat)
open Nat.Partrec (Code)

private theorem three_not_dvd_pow_two (b : ℕ) : ¬ 3 ∣ 2 ^ b :=
  fun h ↦ (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

private theorem limit_inj {d e : ℕ} (h : 3 * 5 ^ d = 3 * 5 ^ e) : d = e :=
  Nat.pow_right_injective (by decide : 1 < 5) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h)

private theorem limit_lt {e : ℕ} (he : 3 * 5 ^ e ∈ O) {f : ℕ → ℕ}
    (hf : ∀ n, f n ∈ (ofNat Code e).eval n) (n : ℕ) : KleeneO.lt (f n) (3 * 5 ^ e) := by
  obtain ⟨_, _, ha⟩ := exists_assignment_of_mem_O he
  generalize h : 3 * 5 ^ e = a at ha
  cases ha with
  | zero =>
    have : 3 ≤ 3 * 5 ^ e := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  | succ =>
    have hd : 3 ∣ 3 * 5 ^ e := dvd_mul_right _ _
    rw [h] at hd
    exact (three_not_dvd_pow_two _ hd).elim
  | limit d eval assigned inc =>
    obtain rfl := limit_inj h
    rw [Part.mem_unique (hf n) (eval n)]
    exact (Assignment.limit _ eval assigned inc).lt_iff.mpr (Set.mem_iUnion.mpr ⟨n + 1, inc n⟩)

/-- A computable bijection from pairs of natural numbers to natural numbers. -/
abbrev ComputablePairing := {p : ℕ × ℕ ≃ ℕ // Computable p}

/-- The jump equations along Kleene notations, for the specified computable pairing.
Successor exponents are themselves notations. The total evaluation at a limit is the
increasing sequence certified by `Assignment.limit`. There is no condition outside `O`.

Source: [R. Weisshaar, *Some Results in Computability Theory* (version 1, §1.2.2,
p. 5, empty base and limit join)][weisshaar2019computability] (not read; unverified). -/
structure IsJumpHierarchy (p : ComputablePairing) (H : ℕ → Set ℕ) : Prop where
  /-- The notation for zero has empty value. -/
  zero : H 1 = ∅
  /-- A successor takes the Turing jump of the preceding set. -/
  succ (b : ℕ) : b ∈ O → H (2 ^ b) = {x | Jump (fun i ↦ i ∈ H b) x}
  /-- A limit tags each member of the nth constituent set with the index n. -/
  limit (e : ℕ) : 3 * 5 ^ e ∈ O → ∀ f : ℕ → ℕ, (∀ n, f n ∈ (ofNat Code e).eval n) →
    H (3 * 5 ^ e) = {z | ∃ x n, p.val (x, n) = z ∧ x ∈ H (f n)}

variable (p : ComputablePairing)

private def jumpStep (a : ℕ) (prev : ∀ b, KleeneO.lt b a → Set ℕ) : Set ℕ :=
  if 3 ∣ a then
    {z | ∃ e, 3 * 5 ^ e = a ∧ ∃ x n, p.val (x, n) = z ∧
      ∃ b, b ∈ (ofNat Code e).eval n ∧ ∃ h : KleeneO.lt b a, x ∈ prev b h}
  else
    {x | ∃ b, 2 ^ b = a ∧ ∃ h : KleeneO.lt b a, Jump (fun i ↦ i ∈ prev b h) x}

/-- The family obtained by iterating the Turing jump from the empty set along Kleene
notations, using the given computable pairing at limits. Values are indexed by notation
codes. Only the restriction to `O` matters.

Source: [R. Weisshaar, *Some Results in Computability Theory* (version 1, §1.2.2,
p. 5, empty base and limit join)][weisshaar2019computability] (not read; unverified). -/
noncomputable def jumpHierarchy : ℕ → Set ℕ := wellFounded_lt.fix (jumpStep p)

/-- The family satisfies the base, successor and tagged limit equations. -/
theorem isJumpHierarchy : IsJumpHierarchy p (jumpHierarchy p) := by
  constructor
  · unfold jumpHierarchy
    rw [WellFounded.fix_eq, jumpStep, ite_eq_right (by decide : ¬ 3 ∣ 1)]
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨b, _, hb, _⟩
    exact Assignment.zero.lt_iff.mp hb
  · intro b hb
    obtain ⟨_, _, h⟩ := exists_assignment_of_mem_O hb
    unfold jumpHierarchy
    rw [WellFounded.fix_eq, jumpStep, ite_eq_right (three_not_dvd_pow_two b)]
    ext x
    constructor
    · rintro ⟨c, hc, _, hx⟩
      obtain rfl := Nat.pow_right_injective (by decide : 1 < 2) hc
      exact hx
    · exact fun hx ↦ ⟨b, rfl, h.succ.lt_iff.mpr (Set.mem_insert _ _), hx⟩
  · intro e he f hf
    unfold jumpHierarchy
    rw [WellFounded.fix_eq, jumpStep, ite_eq_left (dvd_mul_right 3 (5 ^ e))]
    ext z
    constructor
    · rintro ⟨d, hd, x, n, rfl, b, hb, _, hx⟩
      obtain rfl := limit_inj hd
      obtain rfl := Part.mem_unique hb (hf n)
      exact ⟨x, n, rfl, hx⟩
    · rintro ⟨x, n, rfl, hx⟩
      exact ⟨e, rfl, x, n, rfl, f n, hf n, limit_lt he hf n, hx⟩

variable {p} {H G : ℕ → Set ℕ}

/-- The nth section of a limit in any jump hierarchy is precisely the set at the
nth notation returned by the limit code. -/
theorem IsJumpHierarchy.coordinate (h : IsJumpHierarchy p H)
    {e : ℕ} (he : 3 * 5 ^ e ∈ O) {f : ℕ → ℕ}
    (hf : ∀ n, f n ∈ (ofNat Code e).eval n) (x n : ℕ) :
    p.val (x, n) ∈ H (3 * 5 ^ e) ↔ x ∈ H (f n) := by
  rw [h.limit e he f hf]
  simp

/-- Two hierarchies with the same pairing agree at each notation in `O`.
No comparison of different codes denoting the same ordinal is made. -/
theorem IsJumpHierarchy.eqOn (h : IsJumpHierarchy p H) (g : IsJumpHierarchy p G) :
    Set.EqOn H G O := by
  intro a ha
  obtain ⟨_, _, hassign⟩ := exists_assignment_of_mem_O ha
  clear ha
  induction hassign with
  | zero => exact h.zero.trans g.zero.symm
  | succ hb ih => rw [h.succ _ hb.mem_O, g.succ _ hb.mem_O, ih]
  | limit e eval assigned inc ih =>
    have he := (Assignment.limit e eval assigned inc).mem_O
    rw [h.limit e he _ eval, g.limit e he _ eval]
    simp_rw [ih]

end Cslib.Decidability
