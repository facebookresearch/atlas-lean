/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.RepeatedLetter
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Hom.Set

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Example 4: the repeated-letter languages over ordered atoms

This module formalizes Example 4 of Section 3 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) and the
remark after Theorem 1 that the theorem fails over densely ordered atoms.

* `lastFreshOrderNRA`: over any linearly ordered atom type, the complement of Example 2 (the words
  whose last atom does not occur earlier) is recognized by a nondeterministic automaton with two
  registers and no guessing (`lastFreshOrderNRA_language`). The registers hold the endpoints of an
  open interval containing no atom read so far, which is guessed to contain the last atom; an
  undefined register stands for an infinite endpoint.
* `not_isDRARecognizable_lastRepeated_rat`: over `(ℚ, ≤)`, Example 2 is not recognized by any
  deterministic register automaton.
* `theorem1_fails_rat`: over `(ℚ, ≤)`, Example 2 and its complement are both recognized by
  nondeterministic register automata, but neither is deterministically recognizable.

The construction of `lastFreshOrderNRA` uses only that the order is linear; density is used only
for the negative result over `ℚ`. That two registers are needed for the complement (the paper's
appeal to Theorem 2 for ordered atoms) is not formalized here.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 3 (Example 4) and Section 4.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal
open scoped Pointwise

/-! ### Order guards over two registers -/

section Guards

variable {Atom : Type*} [LinearOrder Atom]

/-- The guard `u ≤ v` over two registers and the current atom. -/
def orderLeGuard (u v : Option (Fin 2)) : QFFormula OrderSig 2 :=
  .rel OrderSig.le fun j => if j = 0 then u else v

/-- The guard `u < v`, written `¬ v ≤ u`. -/
def orderLtGuard (u v : Option (Fin 2)) : QFFormula OrderSig 2 :=
  .neg (orderLeGuard v u)

/-- The guard "the current atom lies strictly between the defined registers": register `0` is a
lower endpoint when `dl`, register `1` is an upper endpoint when `dh`, and an undefined endpoint
is infinite. -/
def inIntervalGuard (dl dh : Bool) : QFFormula OrderSig 2 :=
  .and (if dl then orderLtGuard (some 0) none else .top)
    (if dh then orderLtGuard none (some 1) else .top)

/-- The atom `x` lies strictly between the defined registers of `regs`. -/
def InInterval (regs : Fin 2 → Option Atom) (x : Atom) : Prop :=
  (∀ lo, regs 0 = some lo → lo < x) ∧ ∀ hi, regs 1 = some hi → x < hi

theorem evalPartial_inIntervalGuard {regs : Fin 2 → Option Atom} {x : Atom} {dl dh : Bool}
    (h0 : (regs 0).isSome = dl) (h1 : (regs 1).isSome = dh) :
    QFFormula.evalPartial (orderStructure Atom) regs x (inIntervalGuard dl dh) ↔
      InInterval regs x := by
  subst h0 h1
  cases hr0 : regs 0 <;> cases hr1 : regs 1 <;>
    simp [inIntervalGuard, InInterval, orderLtGuard, orderLeGuard, QFFormula.evalPartial,
      QFFormula.evalTotal, QFFormula.evalVar, QFFormula.usedRegs, orderStructure, hr0, hr1,
      Fin.forall_fin_two]

theorem evalPartial_neg_inIntervalGuard {regs : Fin 2 → Option Atom} {x : Atom} {dl dh : Bool}
    (h0 : (regs 0).isSome = dl) (h1 : (regs 1).isSome = dh) :
    QFFormula.evalPartial (orderStructure Atom) regs x (.neg (inIntervalGuard dl dh)) ↔
      ¬InInterval regs x := by
  rw [← evalPartial_inIntervalGuard h0 h1]
  have hdef : ∀ i ∈ (inIntervalGuard dl dh).usedRegs, (regs i).isSome := by
    intro i hi
    subst h0 h1
    cases hr0 : regs 0 <;> cases hr1 : regs 1 <;> fin_cases i <;>
      simp_all [inIntervalGuard, orderLtGuard, orderLeGuard, QFFormula.usedRegs]
  simp only [QFFormula.evalPartial, QFFormula.usedRegs, QFFormula.evalTotal]
  exact ⟨fun h h' => h.2 h'.2, fun h => ⟨hdef, fun h' => h ⟨hdef, h'⟩⟩⟩

end Guards

/-! ### The two-register automaton -/

section Automaton

variable {Atom : Type*} [LinearOrder Atom] (S : Type*) [Finite S]

/-- The two-register interval automaton for Example 4. A control state `(dl, dh, acc)` records
whether the lower (register `0`) and upper (register `1`) endpoints are defined and whether the
word is empty or the most recent input atom lay inside the interval just before it was read.
Reading an atom inside the interval sets `acc = true` and nondeterministically updates the lower or
upper endpoint; reading an atom outside sets `acc = false` and keeps the registers. -/
def lastFreshOrderNRA : RegisterAutomaton (orderStructure Atom) S (Bool × Bool × Bool) 2 where
  init := {(false, false, true)}
  accept := {q | q.2.2 = true}
  rules := ⋃ s : S, ⋃ q : Bool × Bool × Bool,
    {⟨q, s, inIntervalGuard q.1 q.2.1, some 0, (true, q.2.1, true)⟩,
      ⟨q, s, inIntervalGuard q.1 q.2.1, some 1, (q.1, true, true)⟩,
      ⟨q, s, .neg (inIntervalGuard q.1 q.2.1), none, (q.1, q.2.1, false)⟩}
  rules_finite := Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    ((Set.finite_singleton _).insert _).insert _

variable {S}

theorem mem_lastFreshOrderNRA_rules {t : TransitionRule (Bool × Bool × Bool) S OrderSig 2} :
    t ∈ (lastFreshOrderNRA (Atom := Atom) S).rules ↔ ∃ (s : S) (q : Bool × Bool × Bool),
      t = ⟨q, s, inIntervalGuard q.1 q.2.1, some 0, (true, q.2.1, true)⟩ ∨
        t = ⟨q, s, inIntervalGuard q.1 q.2.1, some 1, (q.1, true, true)⟩ ∨
        t = ⟨q, s, .neg (inIntervalGuard q.1 q.2.1), none, (q.1, q.2.1, false)⟩ := by
  simp [lastFreshOrderNRA]

/-- The control state records which registers are defined. -/
def OrderConsistent (c : Config (Bool × Bool × Bool) Atom 2) : Prop :=
  (c.regs 0).isSome = c.state.1 ∧ (c.regs 1).isSome = c.state.2.1

/-- Run invariant: the control state records the defined registers, no atom read so far lies in
the interval, and in an accepting state the last atom read does not occur earlier. -/
theorem lastFreshOrderNRA_run_inv {w : List (S × Atom)} {c : Config (Bool × Bool × Bool) Atom 2}
    (hr : (lastFreshOrderNRA S).Run (Config.init (false, false, true)) w c) :
    OrderConsistent c ∧ (∀ b ∈ w.map Prod.snd, ¬InInterval c.regs b) ∧
      (c.state.2.2 = true → w ∈ (lastRepeated : Language (S × Atom))ᶜ) := by
  induction w using List.reverseRecOn generalizing c with
  | nil =>
    cases hr
    refine ⟨⟨rfl, rfl⟩, by simp, fun _ => nil_notMem_lastRepeated⟩
  | append_singleton w x ih =>
    obtain ⟨c₁, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    obtain ⟨⟨hc0, hc1⟩, hout, -⟩ := ih h₁
    cases h₂ with
    | cons hs hnil =>
      cases hnil
      obtain ⟨t, ht, hsrc, -, hdst, hg, hregs⟩ := hs
      obtain ⟨s, q, rfl | rfl | rfl⟩ := mem_lastFreshOrderNRA_rules.mp ht
      · -- Store `x` as the new lower endpoint.
        subst hsrc
        have hin := (evalPartial_inIntervalGuard hc0 hc1).mp hg
        have hr0 : c.regs 0 = some x.2 := by rw [hregs]; simp [Config.update]
        have hr1 : c.regs 1 = c₁.regs 1 := by rw [hregs]; simp [Config.update]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hr0, ← hdst]; rfl
        · rw [hr1, ← hdst]; exact hc1
        · intro b hb hbin
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hb
          rcases hb with hb | rfl
          · refine hout b hb ⟨fun lo hlo => (hin.1 lo hlo).trans (hbin.1 x.2 hr0), fun hi hhi => ?_⟩
            exact hbin.2 hi (hr1.trans hhi)
          · exact lt_irrefl _ (hbin.1 _ hr0)
        · intro _
          change w ++ [x] ∉ lastRepeated
          rw [append_singleton_mem_lastRepeated]
          exact fun hx => hout x.2 hx hin
      · -- Store `x` as the new upper endpoint.
        subst hsrc
        have hin := (evalPartial_inIntervalGuard hc0 hc1).mp hg
        have hr1 : c.regs 1 = some x.2 := by rw [hregs]; simp [Config.update]
        have hr0 : c.regs 0 = c₁.regs 0 := by rw [hregs]; simp [Config.update]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hr0, ← hdst]; exact hc0
        · rw [hr1, ← hdst]; rfl
        · intro b hb hbin
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hb
          rcases hb with hb | rfl
          · refine hout b hb ⟨fun lo hlo => hbin.1 lo (hr0.trans hlo), fun hi hhi => ?_⟩
            exact (hbin.2 x.2 hr1).trans (hin.2 hi hhi)
          · exact lt_irrefl _ (hbin.2 _ hr1)
        · intro _
          change w ++ [x] ∉ lastRepeated
          rw [append_singleton_mem_lastRepeated]
          exact fun hx => hout x.2 hx hin
      · -- Read `x` outside the interval.
        subst hsrc
        have hnin := (evalPartial_neg_inIntervalGuard hc0 hc1).mp hg
        change c.regs = c₁.regs at hregs
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hregs, ← hdst]; exact hc0
        · rw [hregs, ← hdst]; exact hc1
        · intro b hb
          rw [hregs]
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hout b hb
          · exact hnin
        · intro h
          rw [← hdst] at h
          cases h

/-- Completeness: along a prefix not containing `x`, some run keeps `x` strictly inside the
interval. -/
theorem lastFreshOrderNRA_exists_run (x : Atom) {u : List (S × Atom)}
    (hu : x ∉ u.map Prod.snd) :
    ∃ c, (lastFreshOrderNRA S).Run (Config.init (false, false, true)) u c ∧ OrderConsistent c ∧
      InInterval c.regs x := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨_, .nil _, ⟨rfl, rfl⟩, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
  | append_singleton u y ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, not_or] at hu
    obtain ⟨c₁, h₁, ⟨hc0, hc1⟩, hin⟩ := ih hu.1
    have hyx : y.2 ≠ x := fun h => hu.2 h.symm
    obtain ⟨⟨dl, dh, acc⟩, regs⟩ := c₁
    change (regs 0).isSome = dl at hc0
    change (regs 1).isSome = dh at hc1
    have hmem : ∀ {t}, (∃ q : Bool × Bool × Bool,
        t = ⟨q, y.1, inIntervalGuard q.1 q.2.1, some 0, (true, q.2.1, true)⟩ ∨
        t = ⟨q, y.1, inIntervalGuard q.1 q.2.1, some 1, (q.1, true, true)⟩ ∨
        t = ⟨q, y.1, .neg (inIntervalGuard q.1 q.2.1), none, (q.1, q.2.1, false)⟩) →
        t ∈ (lastFreshOrderNRA (Atom := Atom) S).rules := fun ⟨q, hq⟩ =>
      mem_lastFreshOrderNRA_rules.mpr ⟨y.1, q, hq⟩
    by_cases hy : InInterval regs y.2
    · have hg := (evalPartial_inIntervalGuard (x := y.2) hc0 hc1).mpr hy
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · -- `y < x`: `y` becomes the lower endpoint.
        let c : Config (Bool × Bool × Bool) Atom 2 :=
          ⟨(true, dh, true), Config.update regs (some 0) y.2⟩
        have hs : (lastFreshOrderNRA S).Step ⟨(dl, dh, acc), regs⟩ y c :=
          ⟨_, hmem ⟨(dl, dh, acc), Or.inl rfl⟩, rfl, rfl, rfl, hg, rfl⟩
        refine ⟨c, h₁.append (.cons hs (.nil _)), ⟨by simp [c, Config.update], ?_⟩, ?_, ?_⟩
        · simpa [c, Config.update] using hc1
        · intro lo hlo
          simp only [c, Config.update, Function.update_self, Option.some.injEq] at hlo
          exact hlo ▸ hlt
        · intro hi hhi
          simp only [c, Config.update] at hhi
          rw [Function.update_of_ne (by decide)] at hhi
          exact hin.2 hi hhi
      · -- `x < y`: `y` becomes the upper endpoint.
        let c : Config (Bool × Bool × Bool) Atom 2 :=
          ⟨(dl, true, true), Config.update regs (some 1) y.2⟩
        have hs : (lastFreshOrderNRA S).Step ⟨(dl, dh, acc), regs⟩ y c :=
          ⟨_, hmem ⟨(dl, dh, acc), Or.inr (Or.inl rfl)⟩, rfl, rfl, rfl, hg, rfl⟩
        refine ⟨c, h₁.append (.cons hs (.nil _)), ⟨?_, by simp [c, Config.update]⟩, ?_, ?_⟩
        · simpa [c, Config.update] using hc0
        · intro lo hlo
          simp only [c, Config.update] at hlo
          rw [Function.update_of_ne (by decide)] at hlo
          exact hin.1 lo hlo
        · intro hi hhi
          simp only [c, Config.update, Function.update_self, Option.some.injEq] at hhi
          exact hhi ▸ hgt
    · have hg := (evalPartial_neg_inIntervalGuard (x := y.2) hc0 hc1).mpr hy
      let c : Config (Bool × Bool × Bool) Atom 2 := ⟨(dl, dh, false), regs⟩
      have hs : (lastFreshOrderNRA S).Step ⟨(dl, dh, acc), regs⟩ y c :=
        ⟨_, hmem ⟨(dl, dh, acc), Or.inr (Or.inr rfl)⟩, rfl, rfl, rfl, hg, rfl⟩
      exact ⟨c, h₁.append (.cons hs (.nil _)), ⟨hc0, hc1⟩, hin⟩

/-- **The interval automaton recognizes last non-repetition.** Over any linearly ordered atom type
and finite label alphabet, the two-register automaton `lastFreshOrderNRA` recognizes
`lastRepeatedᶜ`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 4, for densely ordered atoms and a
singleton label alphabet. The construction for arbitrary linear orders and finite labels is derived
here. -/
theorem lastFreshOrderNRA_language :
    (lastFreshOrderNRA (Atom := Atom) S).language = (lastRepeated : Language (S × Atom))ᶜ := by
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, hc⟩
    change q₀ = (false, false, true) at hq₀
    subst hq₀
    exact (lastFreshOrderNRA_run_inv hr).2.2 hc
  · intro hw
    rcases mem_compl_lastRepeated_iff.mp hw with rfl | ⟨u, x, rfl, hx⟩
    · exact ⟨_, rfl, _, .nil _, rfl⟩
    · obtain ⟨⟨⟨dl, dh, acc⟩, regs⟩, hr, ⟨hc0, hc1⟩, hin⟩ := lastFreshOrderNRA_exists_run x.2 hx
      have hg := (evalPartial_inIntervalGuard (x := x.2) hc0 hc1).mpr hin
      have hs : (lastFreshOrderNRA S).Step ⟨(dl, dh, acc), regs⟩ x
          ⟨(true, dh, true), Config.update regs (some 0) x.2⟩ :=
        ⟨_, mem_lastFreshOrderNRA_rules.mpr ⟨x.1, (dl, dh, acc), Or.inl rfl⟩, rfl, rfl, rfl, hg,
          rfl⟩
      exact ⟨_, rfl, _, hr.append (.cons hs (.nil _)), rfl⟩

/-- **Last non-repetition is nondeterministically recognizable.** For finite labels and linearly
ordered atoms, the complement of last repetition is recognizable by a nondeterministic register
automaton without guessing.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 4, for densely ordered atoms and a
singleton label alphabet. The generalization to arbitrary linear orders and finite labels is
derived here. -/
theorem isNRARecognizable_compl_lastRepeated_order :
    IsNRARecognizable (orderStructure Atom) (lastRepeated : Language (S × Atom))ᶜ :=
  lastFreshOrderNRA_language (Atom := Atom) (S := S) ▸
    isNRARecognizable_of_finite (by decide) (lastFreshOrderNRA S)

end Automaton

/-! ### Example 2 is not deterministically recognizable over `(ℚ, ≤)` -/

section Rational

/-- A piecewise-linear map that fixes every rational outside `(c - 1/2, c + 1/2)` and sends `c`
to `c + 1/4`. -/
def ratBump (c : ℚ) (x : ℚ) : ℚ :=
  if x ≤ c - 1 / 2 then x
  else if x ≤ c then 3 / 2 * x - c / 2 + 1 / 4
  else if x ≤ c + 1 / 2 then x / 2 + c / 2 + 1 / 4
  else x

theorem ratBump_strictMono (c : ℚ) : StrictMono (ratBump c) := by
  intro x y hxy
  simp only [ratBump]
  split_ifs <;> linarith

theorem ratBump_surjective (c : ℚ) : Function.Surjective (ratBump c) := by
  intro y
  by_cases h₁ : y ≤ c - 1 / 2
  · exact ⟨y, by rw [ratBump, ite_eq_left h₁]⟩
  by_cases h₂ : y ≤ c + 1 / 4
  · refine ⟨2 / 3 * (y + c / 2 - 1 / 4), ?_⟩
    simp only [ratBump]
    split_ifs <;> linarith
  by_cases h₃ : y ≤ c + 1 / 2
  · refine ⟨2 * y - c - 1 / 2, ?_⟩
    simp only [ratBump]
    split_ifs <;> linarith
  · refine ⟨y, ?_⟩
    simp only [ratBump]
    split_ifs <;> linarith

/-- The bump as an order automorphism of `ℚ`. -/
noncomputable def ratBumpIso (c : ℚ) : ℚ ≃o ℚ :=
  StrictMono.orderIsoOfSurjective (ratBump c) (ratBump_strictMono c) (ratBump_surjective c)

theorem ratBump_of_far {c x : ℚ} (h : x ≤ c - 1 / 2 ∨ c + 1 / 2 ≤ x) : ratBump c x = x := by
  simp only [ratBump]
  split_ifs <;> first | rfl | (rcases h with h | h <;> linarith)

theorem ratBump_self (c : ℚ) : ratBump c c = c + 1 / 4 := by
  simp only [ratBump]
  split_ifs <;> linarith

/-- **No deterministic recognizer for last repetition over the rationals.** For a nonempty label
alphabet, `lastRepeated` is not recognized by any deterministic register automaton over `(ℚ, ≤)`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §4 (after Theorem 1), for a singleton label
alphabet. -/
theorem not_isDRARecognizable_lastRepeated_rat {S : Type*} [Nonempty S] :
    ¬IsDRARecognizable (orderStructure ℚ) (lastRepeated : Language (S × ℚ)) := by
  classical
  refine not_isDRARecognizable_lastRepeated_of_forget (Classical.arbitrary S) fun r => ?_
  let f : ℕ → ℚ := fun n => n
  have hf : Function.Injective f := Nat.cast_injective
  refine ⟨(List.range (r + 1)).map f, fun F hF hFw => ?_⟩
  have hcard : F.card < ((List.range (r + 1)).map f).toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.map hf)]
    simp only [List.length_map, List.length_range]
    omega
  obtain ⟨a, ha, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [List.mem_toFinset] at ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
  have hfar : ∀ m : ℕ, m ≠ k → ratBump (k : ℚ) (m : ℚ) = m := by
    intro m hm
    apply ratBump_of_far
    rcases lt_or_gt_of_ne hm with h | h
    · left
      have : (m : ℚ) + 1 ≤ k := by exact_mod_cast h
      linarith
    · right
      have : (k : ℚ) + 1 ≤ m := by exact_mod_cast h
      linarith
  refine ⟨f k, ha, (RelAut.orderAutEquivOrderIso ℚ).symm (ratBumpIso (k : ℚ)), ?_, ?_⟩
  · intro x hx
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp (hFw x hx)
    change ratBump (k : ℚ) (m : ℚ) = m
    exact hfar m fun h => haF (h ▸ hx)
  · intro hmem
    obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hmem
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hy
    change ratBump (k : ℚ) (m : ℚ) = k at hyk
    by_cases hm : m = k
    · subst hm
      rw [ratBump_self] at hyk
      linarith
    · rw [hfar m hm] at hyk
      exact hm (by exact_mod_cast hyk)

/-- **Failure of multi-register collapse over `(ℚ, ≤)`.** For a finite and nonempty label alphabet,
`lastRepeated` and `lastRepeatedᶜ` over `(ℚ, ≤)` are both recognized by nondeterministic register
automata without guessing, yet neither is deterministically recognizable.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §4 (after Theorem 1), for a singleton label
alphabet. -/
theorem theorem1_fails_rat {S : Type*} [Finite S] [Nonempty S] :
    IsNRARecognizable (orderStructure ℚ) (lastRepeated : Language (S × ℚ)) ∧
      IsNRARecognizable (orderStructure ℚ) (lastRepeated : Language (S × ℚ))ᶜ ∧
      ¬IsDRARecognizable (orderStructure ℚ) (lastRepeated : Language (S × ℚ)) ∧
      ¬IsDRARecognizable (orderStructure ℚ) (lastRepeated : Language (S × ℚ))ᶜ :=
  ⟨isNRARecognizable_lastRepeated, isNRARecognizable_compl_lastRepeated_order,
    not_isDRARecognizable_lastRepeated_rat, fun h =>
      not_isDRARecognizable_lastRepeated_rat (by simpa using h.compl)⟩

end Rational

end Cslib.Automata.Register
