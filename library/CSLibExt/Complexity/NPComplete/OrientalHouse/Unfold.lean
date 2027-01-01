/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Stitches

/-!
# First returns between the switch and its outlets

Each closed core contour has two stops, the switch contact and the
northern outlet. The first stop after either is the other one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv Perm

namespace Orbit

/-- For a finite permutation with exactly two distinct stop positions in one orbit,
starting just past the first reaches the second first. -/
theorem two_stops {X J : Type} [Finite X] (c : Perm X) (stop : J → X) (a b : J)
    (ne : stop a ≠ stop b) (same : c.SameCycle (stop a) (stop b))
    (only : ∀ j, c.SameCycle (stop j) (stop b) → stop j = stop a ∨ stop j = stop b) :
    ToMark c stop b (c (stop a)) := by
  classical
  have walk (n : ℕ) (x : X) (hit : (c ^ n) x = stop b)
      (before : ∀ t, (c ^ t) (stop a) = stop b → n < t) : ToMark c stop b x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, Perm.one_apply] at hit
      rw [hit]
      exact .here
    | succ n ih =>
      by_cases done : x = stop b
      · rw [done]; exact .here
      refine .step (fun j hj => ?_) ?_
      · have cyc : c.SameCycle x (stop b) := hit ▸ SameCycle.rfl.pow_right
        rw [hj] at cyc
        have e := only j cyc
        have eq := hj.trans (e.resolve_right (fun he => done (hj.trans he)))
        exact (lt_irrefl (n + 1)) (before _ (eq ▸ hit))
      · rw [pow_succ, Perm.mul_apply] at hit
        exact ih _ hit (fun t ht => Nat.lt_of_succ_lt (before t ht))
  have reach := same.exists_nat_pow_eq
  have hit := Nat.find_spec reach
  generalize eq : Nat.find reach = k at hit
  cases k with
  | zero => exact (ne hit).elim
  | succ k =>
    rw [pow_succ, Perm.mul_apply] at hit
    exact walk k _ hit (fun t ht => show k + 1 ≤ t from eq ▸ Nat.find_min' reach ht)

/-- For injectively named stops, a deterministic walk has at most one first stop. -/
theorem ToMark.unique {X J : Type} {f : X → X} {s : J → X} (inj : Function.Injective s)
    {a b : J} {x : X} (ha : ToMark f s a x) (hb : ToMark f s b x) : a = b := by
  induction ha with
  | here =>
    generalize eq : s a = y at hb
    cases hb with
    | here => exact inj eq
    | step hn _ => exact (hn a eq.symm).elim
  | step hn _ ih =>
    cases hb with
    | here => exact (hn b rfl).elim
    | step _ h => exact ih h

end Orbit

namespace Core

variable {w : ℕ} (upper : w ≤ 6) (cut : Bool)

/-- The two stops of a slot. `true` denotes its northern outlet. -/
def stop (a : Fin (2 * w) × Bool) : (sewing w cut).White × Fin 4 :=
  if a.2 then port upper cut a.1 else mark upper cut a.1

theorem stop_slot (a : Fin (2 * w) × Bool) : ToOutlet cut a.1 (stop upper cut a).1.val := by
  rcases a with ⟨j, _ | _⟩ <;> have := bounds upper j
  · exact toOutlet_track upper j 1 le_rfl (by omega)
  · exact toOutlet_track upper j (length j) (by omega) le_rfl

theorem stop_ne (j : Fin (2 * w)) : mark upper cut j ≠ port upper cut j := by
  intro he
  have pos : track j 1 = track j (length j) :=
    congrArg (fun x : (sewing w cut).White × Fin 4 => x.1.val) he
  rw [(ends upper j).2.1, (ends upper j).2.2, Prod.mk.injEq] at pos
  split at pos <;> omega

variable (lo : 1 ≤ w)
include lo

theorem common_slot (a b : Fin (2 * w) × Bool) :
    (sewing w cut).seams.contour.SameCycle (stop upper cut a) (stop upper cut b) ↔ a.1 = b.1 := by
  have reach (z) := reach_port lo upper _ (stop_slot upper cut z)
  constructor
  · intro h
    obtain ⟨n, eq⟩ := h.exists_nat_pow_eq
    have along (k : ℕ) : ToOutlet cut a.1
        (((sewing w cut).seams.contour ^ k) (stop upper cut a)).1.val := by
      induction k with
      | zero => exact stop_slot upper cut a
      | succ k ih => rw [pow_succ', Perm.mul_apply]; exact slot_step lo upper _ ih
    have slot := along n
    rw [eq] at slot
    exact ToOutlet.unique lo upper slot (stop_slot upper cut b)
  intro he
  have h := reach a
  rw [he] at h
  exact h.trans (reach b).symm

/-- In a closed core of width one through six, each slot's two stops alternate
without an intervening stop. -/
theorem first_return (j : Fin (2 * w)) (b : Bool) :
    let c := (sewing w cut).seams.contour
    Orbit.ToMark c (stop upper cut) (j, !b) (c (stop upper cut (j, b))) := by
  intro c
  apply Orbit.two_stops
  · cases b
    · exact stop_ne upper cut j
    · exact (stop_ne upper cut j).symm
  · exact (common_slot upper cut lo _ _).mpr rfl
  rintro ⟨k, t⟩ h
  have eq : k = j := (common_slot upper cut lo _ _).mp h
  subst k
  cases t <;> cases b <;> simp

theorem cover (x : (sewing w cut).White × Fin 4) :
    ∃ a, Orbit.ToMark (sewing w cut).seams.contour (stop upper cut) a x := by
  obtain ⟨s, h, -⟩ := closed_core lo upper x
  obtain ⟨n, eq⟩ := h.exists_nat_pow_eq
  clear h
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Perm.one_apply] at eq
    exact ⟨(s, false), by rw [eq]; exact .here⟩
  | succ n ih =>
    by_cases hit : ∃ a, x = stop upper cut a
    · obtain ⟨a, rfl⟩ := hit
      exact ⟨a, .here⟩
    rw [pow_succ, Perm.mul_apply] at eq
    obtain ⟨a, ha⟩ := ih _ eq
    exact ⟨a, .step (not_exists.mp hit) ha⟩

theorem stop_injective : Function.Injective (stop upper cut) := by
  rintro ⟨j, a⟩ ⟨k, b⟩ h
  have eq : j = k := (common_slot upper cut lo (j, a) (k, b)).mp (by rw [h])
  subst k
  cases a <;> cases b <;>
    first | rfl | exact (stop_ne upper cut j h).elim | exact (stop_ne upper cut j h.symm).elim

end Core

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
