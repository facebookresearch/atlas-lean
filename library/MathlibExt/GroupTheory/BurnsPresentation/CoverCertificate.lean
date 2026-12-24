/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# A certificate on the quaternion quotient of the Fibonacci group

The nine successive right steps are recorded together with the labels on them. A row of
19 labels is a base-five numeral, least significant digit first. Only one seed is needed:
translation by the inverse of the first quaternion generator gives the other seed, and
translation in the cyclic coordinate gives nine independent copies of each.
-/

namespace BurnsPresentation

open QuaternionGroup Multiplicative

/-- The coefficient field for the edge labels. -/
public abbrev K := ZMod 5

/-- The quotient in which the Fibonacci generators have quaternion components `i` and `j`. -/
public abbrev Q := Multiplicative (ZMod 19) × QuaternionGroup 2

/-- The first step in the quotient. -/
@[expose] public def X : Q := (ofAdd 1, a 1)

/-- The second step in the quotient. -/
@[expose] public def Y : Q := (ofAdd 5, xa 0)

/-- The central involution in the quaternion factor. -/
@[expose] public def Z : Q := (ofAdd 0, a 2)

private def vertex (n : ℕ) : Q :=
  match n % 9 with
  | 0 => X
  | 1 => Y
  | 2 => (ofAdd 6, xa 3)
  | 3 => (ofAdd 11, a 1)
  | 4 => (ofAdd 17, xa 0)
  | 5 => (ofAdd 9, xa 3)
  | 6 => (ofAdd 7, a 1)
  | 7 => (ofAdd 16, xa 0)
  | _ => (ofAdd 4, xa 3)

-- Within each step the order is i^k and then j i^k for k = 0,1,2,3.
private def packed (n : ℕ) : ℕ → ℕ :=
  match n % 9 with
  | 0 => fun _ => 0
  | 1 | 8 => ![2045841796876, 0, 2685906250004, 0,
      1454602792650, 17567897394091, 3313524258100, 5358189028564] ∘ Fin.ofNat 8
  | 2 => ![0, 15795970312500, 0, 4223865625000,
      7328276744443, 662704851620, 16330426868212, 290920558530] ∘ Fin.ofNat 8
  | 3 => ![5360930986059, 13916108719578, 17565399564721, 9887907378052,
      1454602792650, 17566838822716, 3313524258100, 5353388228064] ∘ Fin.ofNat 8
  | 4 => ![11369971523096, 5694617924927, 12471827402684, 18139671610203,
      4518864637771, 1948446385428, 15477778425384, 2818655665327] ∘ Fin.ofNat 8
  | 5 => ![16298107586434, 14396842959371, 7512986573721, 9445014950784,
      164728906929, 11855072733320, 636357033826, 8172087520580] ∘ Fin.ofNat 8
  | 6 => ![14536045758696, 18315848513812, 8542862542084, 4579964083218,
      1454602792650, 17600465584716, 3313524258100, 5478452869189] ∘ Fin.ofNat 8
  | _ => ![13647319371896, 2536246527115, 10163972128134, 2201607086160,
      7774902343888, 0, 11489013672392, 0] ∘ Fin.ofNat 8

private def row (q : QuaternionGroup 2) : ℕ :=
  match q with
  | a k => k.val
  | xa k => 4 + k.val

private def label (n : ℕ) (q : Q) : K := ↑(packed n (row q.2) / 5 ^ q.1.toAdd.val)

private theorem transition (n : Fin 9) (q : Q) :
    label (n.val + 2) q = label n q + label (n.val + 1) (q * vertex n) := by
  obtain ⟨r, a | a⟩ := q <;> change Fin 4 at a <;> change Fin 19 at r <;>
    revert r <;> fin_cases n <;> fin_cases a <;> decide +kernel

private def sample (j : Fin 18) : Q := (ofAdd ↑(j.val % 9), a ↑(j.val / 9))

private def shifted (i : Fin 18) (n : ℕ) (q : Q) : K := label n ((sample i)⁻¹ * q)

private theorem triangular (i j : Fin 18) (h : i ≤ j) :
    shifted i 1 (sample j) = if i = j then 1 else 0 := by
  revert j
  fin_cases i <;> decide +kernel

private theorem independent : LinearIndependent K (fun i => shifted i 1) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb j
  have wf : WellFounded ((· > ·) : Fin 18 → Fin 18 → Prop) := wellFounded_gt
  induction j using wf.induction with
  | h j ih =>
    have e := congrFun hb (sample j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at e
    rw [Finset.sum_eq_single j] at e
    · simpa [triangular j j le_rfl] using e
    · intro i _ hij
      rcases hij.lt_or_gt with h | h
      · simp [triangular i j h.le, hij]
      · simp [ih i h]
    · simp

private theorem seed_odd (q : Q) : label 1 (q * Z) = -label 1 q := by
  obtain ⟨r, a | a⟩ := q <;> change Fin 4 at a <;> change Fin 19 at r <;>
    revert r <;> fin_cases a <;> decide +kernel

/-- Eighteen independent odd second labels with zero first label close up after nine
Fibonacci steps. The equations give the step and label recurrences on the same vertices. -/
public theorem certificate :
    ∃ (v : ℕ → Q) (b : Fin 18 → ℕ → Q → K),
      v 0 = X ∧ v 1 = Y ∧ v 9 = X ∧ v 10 = Y ∧
      (∀ n < 9, v (n + 2) = v n * v (n + 1)) ∧
      (∀ i n, n < 9 → ∀ q, b i (n + 2) q = b i n q + b i (n + 1) (q * v n)) ∧
      (∀ i, b i 0 = 0 ∧ b i 9 = 0 ∧ b i 10 = b i 1 ∧ ∀ q, b i 1 (q * Z) = -b i 1 q) ∧
      LinearIndependent K (fun i => b i 1) := by
  refine ⟨vertex, shifted, rfl, rfl, rfl, rfl, ?_, ?_, ?_, independent⟩
  · suffices ∀ n : Fin 9, vertex (n.val + 2) = vertex n * vertex (n.val + 1) from
      fun n h => this ⟨n, h⟩
    decide +kernel
  · intro i n hn q
    unfold shifted
    rw [← mul_assoc]
    exact transition ⟨n, hn⟩ _
  · intro i
    have h : shifted i 0 = 0 := by
      funext q
      change ((0 / 5 ^ _ : ℕ) : K) = 0
      simp
    refine ⟨h, h, rfl, fun q => ?_⟩
    unfold shifted
    rw [← mul_assoc, seed_odd]

end BurnsPresentation
