/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.PartrecCode
public import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Algebra.Ring.Parity

/-!
# Kleene's system of ordinal notations

`KleeneO.Assignment` presents the notation rules inductively, carrying the ordinal and the
set of strict predecessors as indices. Its three projections are:

* `KleeneO.O`, the set of natural numbers admitting an assignment;
* `KleeneO.lt a b`, membership of `a` in the predecessor set assigned to `b`;
* `KleeneO.denote`, the uniquely assigned ordinal of an element of `KleeneO.O`.

`KleeneO.Assignment.lt_iff` and `KleeneO.Assignment.denote_eq` let clients read off the relation
and the denotation from an assignment.
-/

public section

set_option autoImplicit false

namespace KleeneO

open Denumerable (ofNat)
open Nat.Partrec (Code)

/-- **The assignment rules for Kleene's ordinal notations.** `Assignment a α P` assigns the
natural number $a$ the ordinal $\alpha$ and the set $P$ of strict predecessors. Use Mathlib's
enumeration $\varphi_e$ given by evaluating `ofNat Code e`. Instead of recursion over the
computable ordinals, use the least judgment closed under these rules:

* $1$ is assigned $0$ and the empty set.
* If $b$ is assigned $\beta$ and $P$, then $2^b$ is assigned $\beta+1$ and $\{b\}\cup P$.
* If $\varphi_e$ is total, each value $f(n)=\varphi_e(n)$ is assigned $\alpha_n$ and $P_n$,
  and $f(n)\in P_{n+1}$ for each $n$, then $3\cdot5^e$ is assigned $\sup_n\alpha_n$ and
  $\bigcup_n P_n$. The hypothesis is increase in the notation order, not just in denotation.

The set $O$ consists of the numbers with an assignment. For a number $b$ assigned $\beta$ and $P$,
its denotation is $|b|_O=\beta$ and $a<_O b$ holds exactly for $a\in P$. The rules do not use a
bound at the Church–Kleene ordinal or characterize which ordinals receive notations.

Source: [R. Weisshaar, *Some Results in Computability Theory*
(§1.2.2, pp. 4–5)][weisshaar2019computability] (not read; unverified). -/
inductive Assignment : ℕ → Ordinal.{0} → Set ℕ → Prop
  | zero : Assignment 1 0 ∅
  | succ {b : ℕ} {β : Ordinal.{0}} {P : Set ℕ} :
      Assignment b β P → Assignment (2 ^ b) (β + 1) (insert b P)
  | limit (e : ℕ) {f : ℕ → ℕ} {α : ℕ → Ordinal.{0}} {P : ℕ → Set ℕ}
      (eval : ∀ n, f n ∈ (ofNat Code e).eval n)
      (assigned : ∀ n, Assignment (f n) (α n) (P n))
      (increasing : ∀ n, f n ∈ P (n + 1)) :
      Assignment (3 * 5 ^ e) (⨆ n, α n) (⋃ n, P n)

private theorem Assignment.pos {a : ℕ} {α : Ordinal.{0}} {P : Set ℕ}
    (h : Assignment a α P) : 0 < a := by
  cases h with
  | zero => exact Nat.zero_lt_one
  | succ _ => exact Nat.pow_pos (by decide)
  | limit _ _ _ _ => exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

private theorem Assignment.even_succ {b : ℕ} {β : Ordinal.{0}} {P : Set ℕ}
    (h : Assignment b β P) : Even (2 ^ b : ℕ) :=
  (show Even (2 : ℕ) by decide).pow_of_ne_zero h.pos.ne'

private theorem odd_limit (e : ℕ) : Odd (3 * 5 ^ e : ℕ) :=
  (show Odd (3 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow

private theorem one_ne_limit (e : ℕ) : 1 ≠ (3 * 5 ^ e : ℕ) :=
  (lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))).ne

private theorem assignment_unique {a b : ℕ} {α β : Ordinal.{0}} {P Q : Set ℕ}
    (h : Assignment a α P) (h' : Assignment b β Q) (eq : a = b) : α = β ∧ P = Q := by
  induction h generalizing b β Q with
  | zero =>
    cases h' with
    | zero => exact ⟨rfl, rfl⟩
    | succ hb => exact (Nat.not_even_iff_odd.mpr odd_one (eq ▸ hb.even_succ)).elim
    | limit e _ _ _ => exact (one_ne_limit e eq).elim
  | @succ a α P ha ih =>
    cases h' with
    | zero => exact (Nat.not_even_iff_odd.mpr odd_one (eq ▸ ha.even_succ)).elim
    | @succ b β Q hb =>
      have hab : a = b := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective eq
      obtain ⟨rfl, rfl⟩ := ih hb hab
      exact ⟨rfl, congrArg (fun n => insert n P) hab⟩
    | limit e _ _ _ => exact (Nat.not_even_iff_odd.mpr (odd_limit e) (eq ▸ ha.even_succ)).elim
  | @limit e f α P he _ _ ih =>
    cases h' with
    | zero => exact (one_ne_limit e eq.symm).elim
    | succ hb => exact (Nat.not_even_iff_odd.mpr (odd_limit e) (eq ▸ hb.even_succ)).elim
    | @limit d g β Q hd hb _ =>
      have hed : e = d := (pow_right_strictMono₀ (by decide : 1 < (5 : ℕ))).injective
        (mul_left_cancel₀ (by decide : (3 : ℕ) ≠ 0) eq)
      subst d
      have hvals (n : ℕ) : α n = β n ∧ P n = Q n :=
        ih n (hb n) (Part.mem_unique (he n) (hd n))
      rw [show α = β from funext fun n => (hvals n).1,
        show P = Q from funext fun n => (hvals n).2]
      exact ⟨rfl, rfl⟩

def O : Set ℕ := {a | ∃ α P, Assignment a α P}

/-- If the natural number `a` has an assignment with ordinal `α` and strict predecessor set `P`,
then `a` belongs to Kleene's set `O`. -/
theorem Assignment.mem_O {a : ℕ} {α : Ordinal.{0}} {P : Set ℕ}
    (h : Assignment a α P) : a ∈ O :=
  ⟨α, P, h⟩

def lt (a b : ℕ) : Prop := ∃ α P, Assignment b α P ∧ a ∈ P

noncomputable def denote (a : O) : Ordinal.{0} := Classical.choose a.property

-- Client lemma for reading a predecessor set from an assignment.
theorem Assignment.lt_iff {a b : ℕ} {β : Ordinal.{0}} {P : Set ℕ}
    (h : Assignment b β P) : lt a b ↔ a ∈ P :=
  ⟨fun ⟨_, _, h', ha⟩ => (assignment_unique h' h rfl).2 ▸ ha, fun ha => ⟨β, P, h, ha⟩⟩

-- Client lemma for reading the ordinal from an assignment.
theorem Assignment.denote_eq {a : O} {α : Ordinal.{0}} {P : Set ℕ}
    (h : Assignment a.val α P) : denote a = α := by
  obtain ⟨_, h'⟩ := Classical.choose_spec a.property
  exact (assignment_unique h' h rfl).1

/-- Membership in `O` supplies an assigned ordinal and a strict predecessor set. -/
theorem exists_assignment_of_mem_O {a : ℕ} (ha : a ∈ O) : ∃ α P, Assignment a α P := ha

private theorem accessible {a : ℕ} {α : Ordinal.{0}} {P : Set ℕ}
    (h : Assignment a α P) : Acc lt a := by
  induction h with
  | zero =>
    exact Acc.intro _ fun _ hb ↦ False.elim (Assignment.zero.lt_iff.mp hb)
  | succ h ih =>
    refine Acc.intro _ fun b hb ↦ ?_
    rcases (Assignment.succ h).lt_iff.mp hb with rfl | hb
    · exact ih
    · exact ih.inv (h.lt_iff.mpr hb)
  | limit e eval assigned increasing ih =>
    refine Acc.intro _ fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
      ((Assignment.limit e eval assigned increasing).lt_iff.mp hb)
    exact (ih n).inv ((assigned n).lt_iff.mpr hn)

/-- The strict predecessor relation is well founded on the natural numbers.
Numbers outside `O` have no predecessors. -/
theorem wellFounded_lt : WellFounded lt := by
  refine ⟨fun a ↦ ?_⟩
  by_cases h : a ∈ O
  · obtain ⟨_, _, ha⟩ := exists_assignment_of_mem_O h
    exact accessible ha
  · exact Acc.intro _ fun _ ⟨_, _, ha, _⟩ ↦ False.elim (h ha.mem_O)

end KleeneO
