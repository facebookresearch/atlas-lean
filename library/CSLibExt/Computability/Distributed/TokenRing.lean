/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Dijkstra's token ring: non-deadlock and closure

Dijkstra's `K`-state token ring, the first protocol of E. W. Dijkstra, *Self-stabilizing systems
in spite of distributed control*, CACM 17(11), 1974. There are `n + 1` machines on a ring,
indexed by `ZMod (n + 1)`, each with a state in `ZMod K`. Machine `0` is privileged when its
state equals that of its predecessor `-1`, and then increments its state. Every other machine
`i` is privileged when its state differs from that of its predecessor `i - 1`, and then copies
it. Under a central daemon, a step lets one privileged machine, chosen arbitrarily, make its
move (`Step`). A configuration is legitimate when exactly one machine is privileged (`Legit`).

* `exists_privileged`: every configuration has a privileged machine (no deadlock).
* `legit_closed`: every step from a legitimate configuration leads to a legitimate one.

Dijkstra's protocol is the case `K ≠ 0`, with the states `0, …, K - 1` added modulo `K`. For
`K = 0`, Mathlib's `ZMod 0` is `ℤ`, so the same definitions describe a variant with unbounded
integer states rather than a `K`-state protocol. Both theorems hold for every `n` and every `K`,
including the one-machine ring `n = 0` and the integer variant `K = 0`. Convergence in the
finite-state protocol does not follow for arbitrary `K` from these properties.
`CSLibExt.Computability.Distributed.TokenRingConvergence` treats the case `K = n + 2`.
-/

@[expose] public section

namespace Cslib.Distributed.TokenRing

/-- In Dijkstra's token ring on `n + 1` machines arranged on a
ring (indices in `ZMod (n + 1)`), machine `0` is privileged
when its state equals its predecessor's; every other machine
is privileged when its state differs from its predecessor's. -/
def privileged {n K : ℕ} (x : ZMod (n + 1) → ZMod K)
    (i : ZMod (n + 1)) : Prop :=
  if i = 0 then x 0 = x (-1) else x i ≠ x (i - 1)

/-- The value a privileged machine moves to: machine `0`
increments, every other machine copies its predecessor. -/
def moveVal {n K : ℕ} (x : ZMod (n + 1) → ZMod K)
    (i : ZMod (n + 1)) : ZMod K :=
  if i = 0 then x 0 + 1 else x (i - 1)

/-- One central-daemon step: a privileged machine moves. -/
def Step {n K : ℕ} (x y : ZMod (n + 1) → ZMod K) : Prop :=
  ∃ i, privileged x i ∧ y = Function.update x i (moveVal x i)

/-- A legitimate configuration has exactly one privileged
machine. -/
def Legit {n K : ℕ} (x : ZMod (n + 1) → ZMod K) : Prop :=
  ∃! i, privileged x i

private lemma priv_zero {n K : ℕ} {x : ZMod (n + 1) → ZMod K} :
    privileged x 0 ↔ x 0 = x (-1) := by
  simp [privileged]

private lemma priv_ne {n K : ℕ} {x : ZMod (n + 1) → ZMod K} {i : ZMod (n + 1)}
    (hi : i ≠ 0) : privileged x i ↔ x i ≠ x (i - 1) := by
  simp [privileged, hi]

private lemma moveVal_zero {n K : ℕ} {x : ZMod (n + 1) → ZMod K} :
    moveVal x 0 = x 0 + 1 := by
  simp [moveVal]

private lemma moveVal_ne {n K : ℕ} {x : ZMod (n + 1) → ZMod K} {i : ZMod (n + 1)}
    (hi : i ≠ 0) : moveVal x i = x (i - 1) := by
  simp [moveVal, hi]

private lemma one_ne_zero_of {n : ℕ} (hn : 1 ≤ n) : (1 : ZMod (n + 1)) ≠ 0 := by
  have : Fact (1 < n + 1) := ⟨by omega⟩
  exact one_ne_zero

private lemma neg_one_ne_zero_of {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ZMod (n + 1)) ≠ 0 :=
  neg_ne_zero.2 (one_ne_zero_of hn)

/-- Non-deadlock: every configuration has a privileged
machine. -/
theorem exists_privileged {n K : ℕ} (x : ZMod (n + 1) → ZMod K) :
    ∃ i, privileged x i := by
  by_contra! hnone
  -- Without a privileged machine every state equals that of machine `0`, so `0` is privileged.
  have hall : ∀ k : ℕ, x k = x 0 := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      have h := hnone ((k + 1 : ℕ) : ZMod (n + 1))
      by_cases h0 : ((k + 1 : ℕ) : ZMod (n + 1)) = 0
      · rw [h0]
      · rw [priv_ne h0, not_ne_iff, Nat.cast_succ, add_sub_cancel_right] at h
        rw [Nat.cast_succ, h, ih]
  refine hnone 0 (priv_zero.2 ?_)
  rw [← ZMod.natCast_zmod_val (-1 : ZMod (n + 1)), hall]

/-- Updating the state of machine `i` does not change the privilege status of a machine `j`
other than `i` and its successor `i + 1`. -/
private lemma privileged_update_of_ne {n K : ℕ} {x : ZMod (n + 1) → ZMod K}
    {i j : ZMod (n + 1)} {v : ZMod K} (hji : j ≠ i) (hjs : j ≠ i + 1) :
    privileged (Function.update x i v) j ↔ privileged x j := by
  have hpre : j - 1 ≠ i := fun h => hjs (sub_eq_iff_eq_add.mp h)
  by_cases hj : j = 0
  · subst hj
    rw [priv_zero, priv_zero, Function.update_of_ne hji,
      Function.update_of_ne (by simpa using hpre)]
  · rw [priv_ne hj, priv_ne hj, Function.update_of_ne hji, Function.update_of_ne hpre]

/-- Legitimate configurations, those with exactly one privileged machine, are closed under
central-daemon steps. -/
theorem legit_closed {n K : ℕ} {x y : ZMod (n + 1) → ZMod K}
    (hx : Legit x) (hstep : Step x y) : Legit y := by
  -- With one state, only machine `0` is ever privileged. With one machine, uniqueness is automatic.
  rcases subsingleton_or_nontrivial (ZMod K) with hK | hK
  · refine ⟨0, by simp [privileged, eq_iff_true_of_subsingleton], fun j hj => ?_⟩
    by_contra h0
    simp [privileged, h0, eq_iff_true_of_subsingleton] at hj
  rcases subsingleton_or_nontrivial (ZMod (n + 1)) with hn | hn
  · exact (exists_privileged y).imp fun i hi => ⟨hi, fun _ _ => Subsingleton.elim _ _⟩
  -- Otherwise the machine that moves loses its privilege, so only its successor can have one.
  obtain ⟨i, hi, rfl⟩ := hstep
  obtain ⟨m, -, hm⟩ := hx
  have huniq : ∀ j, privileged (Function.update x i (moveVal x i)) j → j = i + 1 := by
    intro j hj
    by_contra hjs
    by_cases hji : j = i
    · subst hji
      by_cases h0 : j = 0
      · subst h0
        simp [priv_zero, moveVal_zero, ← priv_zero.1 hi] at hj
      · simp [priv_ne h0, moveVal_ne h0] at hj
    · have hpj := (privileged_update_of_ne hji hjs).1 hj
      exact hji ((hm j hpj).trans (hm i hi).symm)
  obtain ⟨j, hj⟩ := exists_privileged (Function.update x i (moveVal x i))
  exact ⟨j, hj, fun k hk => (huniq k hk).trans (huniq j hj).symm⟩

end Cslib.Distributed.TokenRing
