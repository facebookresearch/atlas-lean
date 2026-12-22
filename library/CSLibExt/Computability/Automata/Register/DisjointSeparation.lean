/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.RepeatedLetter

import CSLibExt.Computability.Automata.Register.EffectiveSynthesisDecide

/-!
# Disjoint NRA languages without a deterministic separator

Section 9 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) remarks that Theorem 1 does not extend to
disjoint but non-complementary languages: two disjoint languages recognized by register automata
without guessing need not be separated by any language recognized by a deterministic register
automaton. This module proves this over equality atoms with an explicit pair of languages. It does
not address the decision problem of whether a separator exists, which the paper reports as open in
general.

The labels are `red`, `blue` and `query`. A word of the languages is a prefix of red and blue
letters followed by one query letter `(query, a)`. It lies in `lastColorLang red` (resp. `blue`)
when the last occurrence of `a` in the prefix is red (resp. blue), and in neither language when
`a` does not occur in the prefix.

## Main definitions

* `Cslib.Automata.Register.DisjointSeparation.Label`: the labels `red`, `blue`, `query`.
* `Cslib.Automata.Register.DisjointSeparation.LastLabelIs u a c`: the last occurrence of the atom
  `a` in `u` carries label `c`.
* `Cslib.Automata.Register.DisjointSeparation.lastColorLang c`: the language described above.
* `Cslib.Automata.Register.DisjointSeparation.lastColorNRA M c`: a one-register automaton that
  stores the atom of a nondeterministically chosen prefix letter of label `c`, checks that the
  atom does not occur later in the prefix, and accepts on a final query with the stored atom.

## Main results

* `lastColorNRA_language`: the automaton recognizes `lastColorLang c` for `c ≠ query`.
* `disjoint_lastColorLang`: `lastColorLang red` and `lastColorLang blue` are disjoint.
* `not_exists_dra_separator`: over equality atoms, no language recognized by a deterministic
  register automaton contains `lastColorLang red` and is disjoint from `lastColorLang blue`.
* `exists_disjoint_nra_not_dra_separable`: the remark of Section 9, as an existence statement.
* `not_isDRARecognizable_lastColorLang_red`: in particular `lastColorLang red` is not
  deterministically recognizable.

The proof of `not_exists_dra_separator`: a deterministic automaton with `r` registers reading
`r + 1` red atoms followed by `r + 1` other blue atoms reaches a single configuration storing at
most `r` atoms. Some red atom `x` and blue atom `y` are not stored, so swapping them fixes the
configuration. The query `x` must be accepted after the prefix (`x` is last red) and after the
swapped prefix, where `x` is last blue.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 9.
-/

@[expose] public section

namespace Cslib.Automata.Register.DisjointSeparation

open Cslib.Nominal
open Cslib.Automata.Register

/-! ### Labels, words, and the languages -/

/-- The finite labels: two colors for prefix letters and one label for the final query. -/
inductive Label
  /-- A red prefix letter. -/
  | red
  /-- A blue prefix letter. -/
  | blue
  /-- The final query letter. -/
  | query
  deriving DecidableEq

/-- Encode `red`, `blue`, `query` as `0`, `1`, `2` respectively. -/
def Label.toFin : Label → Fin 3
  | .red => 0
  | .blue => 1
  | .query => 2

instance : Finite Label :=
  Finite.of_injective Label.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

theorem Label.eq_red_or_eq_blue {c : Label} (hc : c ≠ .query) : c = .red ∨ c = .blue := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl hc

variable {Atom : Type*}

/-- A word of red and blue letters only. -/
def IsColorWord (u : List (Label × Atom)) : Prop :=
  ∀ p ∈ u, p.1 ≠ .query

/-- The last occurrence of the atom `a` in `u` carries label `c`. -/
def LastLabelIs (u : List (Label × Atom)) (a : Atom) (c : Label) : Prop :=
  ∃ u₁ u₂, u = u₁ ++ (c, a) :: u₂ ∧ a ∉ u₂.map Prod.snd

/-- The words `u (query, a)` with `u` a word of red and blue letters in which the last occurrence of
`a` carries label `c`. For `c = red` and `c = blue` these are the two languages of this module. -/
def lastColorLang (c : Label) : Language (Label × Atom) :=
  {w | ∃ u a, w = u ++ [(.query, a)] ∧ IsColorWord u ∧ LastLabelIs u a c}

instance : DecidablePred (IsColorWord (Atom := Atom)) := fun u =>
  inferInstanceAs (Decidable (∀ p ∈ u, p.1 ≠ .query))

theorem append_query_mem_lastColorLang_iff {u : List (Label × Atom)} {a : Atom} {c : Label} :
    u ++ [(.query, a)] ∈ (lastColorLang c : Language (Label × Atom)) ↔
      IsColorWord u ∧ LastLabelIs u a c := by
  constructor
  · rintro ⟨u', a', h, hu, hl⟩
    obtain ⟨rfl, h'⟩ := List.append_singleton_inj.mp h
    cases h'
    exact ⟨hu, hl⟩
  · exact fun ⟨hu, hl⟩ => ⟨u, a, rfl, hu, hl⟩

theorem IsColorWord.append {u v : List (Label × Atom)} (hu : IsColorWord u) (hv : IsColorWord v) :
    IsColorWord (u ++ v) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hu p hp
  · exact hv p hp

theorem IsColorWord.actWord {G : Type*} [SMul G Atom] {u : List (Label × Atom)}
    (hu : IsColorWord u) (g : G) : IsColorWord (actWord g u) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hu q hq

/-! ### A computable form of the last label -/

section LastLabel

variable [DecidableEq Atom]

/-- The label of the last occurrence of `a` in `u`, if `a` occurs in `u`. -/
def lastLabel (u : List (Label × Atom)) (a : Atom) : Option Label :=
  (u.reverse.find? fun p => p.2 = a).map Prod.fst

theorem lastLabel_eq_some_iff {u : List (Label × Atom)} {a : Atom} {c : Label} :
    lastLabel u a = some c ↔ LastLabelIs u a c := by
  rw [lastLabel, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxa, as, bs, hrev, has⟩ := List.find?_eq_some_iff_append.mp hx
    have hxa : x.2 = a := of_decide_eq_true hxa
    refine ⟨bs.reverse, as.reverse, ?_, ?_⟩
    · have := congrArg List.reverse hrev
      rw [List.reverse_reverse] at this
      rw [this]
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [← hxa]
    · intro hmem
      obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
      have := has y (List.mem_reverse.mp hy)
      simp [hya] at this
  · rintro ⟨u₁, u₂, rfl, ha⟩
    refine ⟨(c, a), List.find?_eq_some_iff_append.mpr ⟨by simp, u₂.reverse, u₁.reverse, ?_, ?_⟩,
      rfl⟩
    · simp
    · intro y hy
      have hy' : y.2 ≠ a := fun h => ha (List.mem_map.mpr ⟨y, List.mem_reverse.mp hy, h⟩)
      simp [hy']

theorem lastLabel_eq_none_iff {u : List (Label × Atom)} {a : Atom} :
    lastLabel u a = none ↔ a ∉ u.map Prod.snd := by
  rw [lastLabel, Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h hmem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
    exact h y (List.mem_reverse.mpr hy) (by simp)
  · intro h y hy hya
    exact h (List.mem_map.mpr ⟨y, List.mem_reverse.mp hy, of_decide_eq_true hya⟩)

theorem lastLabel_append (u v : List (Label × Atom)) (a : Atom) :
    lastLabel (u ++ v) a = (lastLabel v a).or (lastLabel u a) := by
  simp only [lastLabel, List.reverse_append, List.find?_append, Option.map_or]

theorem lastLabel_of_forall {u : List (Label × Atom)} {a : Atom} {c : Label}
    (hu : ∀ p ∈ u, p.1 = c) (ha : a ∈ u.map Prod.snd) : lastLabel u a = some c := by
  cases h : u.reverse.find? (fun p => p.2 = a) with
  | none =>
    have hn : lastLabel u a = none := by
      unfold lastLabel
      rw [h]
      rfl
    exact absurd ha (lastLabel_eq_none_iff.mp hn)
  | some x =>
    rw [lastLabel, h, Option.map_some, hu x (List.mem_reverse.mp (List.mem_of_find?_eq_some h))]

theorem lastLabel_actWord {G : Type*} [Group G] [MulAction G Atom] (g : G)
    (u : List (Label × Atom)) (a : Atom) :
    lastLabel (actWord g u) (g • a) = lastLabel u a := by
  unfold lastLabel actWord
  rw [← List.map_reverse, List.find?_map, Option.map_map]
  have h₁ : ((fun p : Label × Atom => decide (p.2 = g • a)) ∘ actLetter g) =
      fun p => decide (p.2 = a) := by
    funext p
    simp [actLetter]
  have h₂ : (Prod.fst ∘ actLetter g : Label × Atom → Label) = Prod.fst := rfl
  rw [h₁, h₂]

end LastLabel

/-- The last label of an atom is unique. -/
theorem LastLabelIs.unique {u : List (Label × Atom)} {a : Atom} {c c' : Label}
    (h : LastLabelIs u a c) (h' : LastLabelIs u a c') : c = c' := by
  classical
  have := (lastLabel_eq_some_iff.mpr h).symm.trans (lastLabel_eq_some_iff.mpr h')
  exact Option.some.inj this

/-- The two languages are disjoint: an atom has one last label. -/
theorem disjoint_lastColorLang {w : List (Label × Atom)}
    (hr : w ∈ (lastColorLang .red : Language (Label × Atom))) :
    w ∉ (lastColorLang .blue : Language (Label × Atom)) := by
  obtain ⟨u, a, rfl, -, hl⟩ := hr
  intro hb
  obtain ⟨-, hl'⟩ := append_query_mem_lastColorLang_iff.mp hb
  exact absurd (hl.unique hl') (by decide)

theorem LastLabelIs.actWord {G : Type*} [Group G] [MulAction G Atom] {u : List (Label × Atom)}
    {a : Atom} {c : Label} (h : LastLabelIs u a c) (g : G) :
    LastLabelIs (actWord g u) (g • a) c := by
  classical
  rw [← lastLabel_eq_some_iff, lastLabel_actWord, lastLabel_eq_some_iff]
  exact h

/-! ### One-register automata for the two languages -/

/-- The last-colour states are `idle`, `track` and `done`. -/
inductive SepState
  /-- No atom is stored yet. -/
  | idle
  /-- The chosen atom is stored and has not occurred since. -/
  | track
  /-- The final query has been read. -/
  | done
  deriving DecidableEq

/-- Encode `idle`, `track`, `done` as `0`, `1`, `2` respectively. -/
def SepState.toFin : SepState → Fin 3
  | .idle => 0
  | .track => 1
  | .done => 2

instance : Finite SepState :=
  Finite.of_injective SepState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section Automaton

variable {Sig : ℕ → Type*} (M : RelStructure Sig Atom)

/-- For `c = red` or `c = blue`, the automaton for `lastColorLang c`: skip prefix letters, store
the atom of a prefix letter of label `c`, then read prefix letters with other atoms, and accept on
a query with the stored atom. -/
def lastColorNRA (c : Label) : RegisterAutomaton M Label SepState 1 where
  init := {.idle}
  accept := {.done}
  rules :=
    {⟨.idle, .red, .top, none, .idle⟩, ⟨.idle, .blue, .top, none, .idle⟩,
      ⟨.idle, c, .top, some 0, .track⟩, ⟨.track, .red, regNeGuard Sig, none, .track⟩,
      ⟨.track, .blue, regNeGuard Sig, none, .track⟩,
      ⟨.track, .query, regEqGuard Sig, none, .done⟩}
  rules_finite :=
    (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _

variable {M}

theorem mem_lastColorNRA_rules {c : Label} {t : TransitionRule SepState Label Sig 1} :
    t ∈ (lastColorNRA M c).rules ↔
      t = ⟨.idle, .red, .top, none, .idle⟩ ∨ t = ⟨.idle, .blue, .top, none, .idle⟩ ∨
        t = ⟨.idle, c, .top, some 0, .track⟩ ∨ t = ⟨.track, .red, regNeGuard Sig, none, .track⟩ ∨
        t = ⟨.track, .blue, regNeGuard Sig, none, .track⟩ ∨
        t = ⟨.track, .query, regEqGuard Sig, none, .done⟩ := by
  simp [lastColorNRA]

/-- If `A` steps from `d` to `d` on every letter of `u`, then `A` runs from `d` to `d` on `u`. -/
private theorem run_of_forall_step_self {S Q : Type*} {r : ℕ} {A : RegisterAutomaton M S Q r}
    {d : Config Q Atom r} {u : List (S × Atom)} (h : ∀ p ∈ u, A.Step d p d) : A.Run d u d := by
  induction u with
  | nil => exact .nil _
  | cons p u ih =>
    exact .cons (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The idle state reads every word of red and blue letters. -/
theorem lastColorNRA_idle_run (c : Label) {u : List (Label × Atom)} (hu : IsColorWord u) :
    (lastColorNRA M c).Run (Config.init .idle) u (Config.init .idle) := by
  refine run_of_forall_step_self fun p hp => ?_
  rcases Label.eq_red_or_eq_blue (hu p hp) with h | h
  · exact ⟨_, mem_lastColorNRA_rules.mpr (Or.inl rfl), rfl, h.symm, rfl,
      QFFormula.evalPartial_top _ _, rfl⟩
  · exact ⟨_, mem_lastColorNRA_rules.mpr (Or.inr (Or.inl rfl)), rfl, h.symm, rfl,
      QFFormula.evalPartial_top _ _, rfl⟩

/-- The tracking state with stored atom `b` reads every word of red and blue letters avoiding `b`.
-/
theorem lastColorNRA_track_run (c : Label) {b : Atom} {u : List (Label × Atom)}
    (hu : IsColorWord u) (hb : b ∉ u.map Prod.snd) :
    (lastColorNRA M c).Run ⟨.track, fun _ => some b⟩ u ⟨.track, fun _ => some b⟩ := by
  refine run_of_forall_step_self fun p hp => ?_
  have hg := evalPartial_regNeGuard (M := M) (Sig := Sig) |>.mpr
    fun h => hb (List.mem_map.mpr ⟨p, hp, h⟩)
  rcases Label.eq_red_or_eq_blue (hu p hp) with h | h
  · exact ⟨_, mem_lastColorNRA_rules.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl,
      h.symm, rfl, hg, rfl⟩
  · exact ⟨_, mem_lastColorNRA_rules.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      rfl, h.symm, rfl, hg, rfl⟩

/-- For a nonquery colour `c`, after reading a word from the initial state: in `idle` the word
contains only colours and the configuration is initial; in `track` the word contains only colours
and the stored atom last occurred with label `c`; in `done` the word belongs to
`lastColorLang c`. -/
theorem lastColorNRA_run_inv {c : Label} (hc : c ≠ .query) {w : List (Label × Atom)}
    {d : Config SepState Atom 1} (hr : (lastColorNRA M c).Run (Config.init .idle) w d) :
    (d.state = .idle → IsColorWord w ∧ d = Config.init .idle) ∧
      (d.state = .track → ∃ b, d.regs = (fun _ => some b) ∧ IsColorWord w ∧ LastLabelIs w b c) ∧
      (d.state = .done → w ∈ (lastColorLang c : Language (Label × Atom))) := by
  induction w using List.reverseRecOn generalizing d with
  | nil =>
    cases hr
    refine ⟨fun _ => ⟨fun _ h => by simp at h, rfl⟩, fun h => ?_, fun h => ?_⟩ <;> cases h
  | append_singleton w x ih =>
    obtain ⟨d₁, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    cases h₂ with
    | cons hs hnil =>
      cases hnil
      obtain ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩ := hs
      obtain ⟨hidle, htrack, -⟩ := ih h₁
      rcases mem_lastColorNRA_rules.mp ht with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨hw, rfl⟩ := hidle hsrc.symm
        have hcol : IsColorWord (w ++ [x]) :=
          hw.append fun p hp => by
            rw [List.mem_singleton.mp hp, ← hlab]
            simp
        refine ⟨fun _ => ⟨hcol, Config.ext hdst.symm hregs⟩, fun h => ?_, fun h => ?_⟩ <;>
          rw [← hdst] at h <;> cases h
      · obtain ⟨hw, rfl⟩ := hidle hsrc.symm
        have hcol : IsColorWord (w ++ [x]) :=
          hw.append fun p hp => by
            rw [List.mem_singleton.mp hp, ← hlab]
            simp
        refine ⟨fun _ => ⟨hcol, Config.ext hdst.symm hregs⟩, fun h => ?_, fun h => ?_⟩ <;>
          rw [← hdst] at h <;> cases h
      · obtain ⟨hw, rfl⟩ := hidle hsrc.symm
        have hcol : IsColorWord (w ++ [x]) :=
          hw.append fun p hp => by
            rw [List.mem_singleton.mp hp, ← hlab]
            exact hc
        refine ⟨fun h => ?_, fun _ => ⟨x.2, hregs.trans (update_some_zero _ _), hcol, ?_⟩,
          fun h => ?_⟩
        · rw [← hdst] at h
          cases h
        · refine ⟨w, [], ?_, by simp⟩
          rw [show x = (c, x.2) from Prod.ext hlab.symm rfl]
        · rw [← hdst] at h
          cases h
      all_goals
        obtain ⟨b, hb, hw, ⟨u₁, u₂, hu, hbu⟩⟩ := htrack hsrc.symm
        rw [hb] at hg
      · have hxb : x.2 ≠ b := evalPartial_regNeGuard.mp hg
        have hcol : IsColorWord (w ++ [x]) :=
          hw.append fun p hp => by
            rw [List.mem_singleton.mp hp, ← hlab]
            simp
        refine ⟨fun h => ?_, fun _ => ⟨b, hregs.trans hb, hcol, u₁, u₂ ++ [x], ?_, ?_⟩,
          fun h => ?_⟩
        · rw [← hdst] at h
          cases h
        · simp [hu]
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton, not_or]
          exact ⟨hbu, Ne.symm hxb⟩
        · rw [← hdst] at h
          cases h
      · have hxb : x.2 ≠ b := evalPartial_regNeGuard.mp hg
        have hcol : IsColorWord (w ++ [x]) :=
          hw.append fun p hp => by
            rw [List.mem_singleton.mp hp, ← hlab]
            simp
        refine ⟨fun h => ?_, fun _ => ⟨b, hregs.trans hb, hcol, u₁, u₂ ++ [x], ?_, ?_⟩,
          fun h => ?_⟩
        · rw [← hdst] at h
          cases h
        · simp [hu]
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton, not_or]
          exact ⟨hbu, Ne.symm hxb⟩
        · rw [← hdst] at h
          cases h
      · have hxb : x.2 = b := evalPartial_regEqGuard.mp hg
        refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
        · rw [← hdst] at h
          cases h
        · rw [← hdst] at h
          cases h
        · rw [show x = (.query, b) from Prod.ext hlab.symm hxb]
          exact append_query_mem_lastColorLang_iff.mpr ⟨hw, u₁, u₂, hu, hbu⟩

/-- **One register recognizes the last queried colour.** For `c ≠ query` (`red` or `blue`), the
one-register automaton `lastColorNRA M c` recognizes `lastColorLang c`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §9, for existence of nonseparable disjoint NRA
languages. The explicit one-register witnesses are derived here. -/
theorem lastColorNRA_language {c : Label} (hc : c ≠ .query) :
    (lastColorNRA M c).language = (lastColorLang c : Language (Label × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, d, hr, hd⟩
    change q₀ = .idle at hq₀
    subst hq₀
    exact (lastColorNRA_run_inv hc hr).2.2 hd
  · rintro ⟨u, a, rfl, hu, u₁, u₂, rfl, ha⟩
    have hu₁ : IsColorWord u₁ := fun p hp => hu p (List.mem_append_left _ hp)
    have hu₂ : IsColorWord u₂ := fun p hp => hu p (List.mem_append_right _
      (List.mem_cons_of_mem _ hp))
    have hstore : (lastColorNRA M c).Step (Config.init .idle) (c, a) ⟨.track, fun _ => some a⟩ :=
      ⟨_, mem_lastColorNRA_rules.mpr (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl, rfl,
        QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
    have hquery : (lastColorNRA M c).Step ⟨.track, fun _ => some a⟩ (.query, a)
        ⟨.done, fun _ => some a⟩ :=
      ⟨_, mem_lastColorNRA_rules.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl,
        rfl, rfl, evalPartial_regEqGuard.mpr rfl, rfl⟩
    refine ⟨.idle, rfl, ⟨.done, fun _ => some a⟩, ?_, rfl⟩
    have hrun := (lastColorNRA_idle_run (M := M) c hu₁).append
      (.cons hstore ((lastColorNRA_track_run c hu₂ ha).append (.cons hquery (.nil _))))
    simpa only [List.append_assoc, List.cons_append, List.singleton_append] using hrun

/-- Both languages are recognized by one-register automata without guessing. -/
theorem isOneNRARecognizable_lastColorLang {c : Label} (hc : c ≠ .query) :
    IsOneNRARecognizable M (lastColorLang c : Language (Label × Atom)) :=
  ⟨SepState, inferInstance, lastColorNRA M c, lastColorNRA_language hc⟩

theorem isNRARecognizable_lastColorLang {c : Label} (hc : c ≠ .query) :
    IsNRARecognizable M (lastColorLang c : Language (Label × Atom)) :=
  ⟨1, Nat.one_pos, SepState, inferInstance, lastColorNRA M c, lastColorNRA_language hc⟩

end Automaton

/-! ### No deterministic separator -/

/-- **No deterministic separator for the red and blue last-colour languages.** Over equality atoms
on an infinite type, no language recognized by a deterministic register automaton contains
`lastColorLang red` and is disjoint from `lastColorLang blue`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §9, for existence of nonseparable disjoint NRA
languages. The explicit one-register witnesses are derived here. -/
theorem not_exists_dra_separator [Infinite Atom] :
    ¬∃ L : Language (Label × Atom), IsDRARecognizable (eqStructure Atom) L ∧
      (∀ w ∈ (lastColorLang .red : Language (Label × Atom)), w ∈ L) ∧
      (∀ w ∈ (lastColorLang .blue : Language (Label × Atom)), w ∉ L) := by
  classical
  rintro ⟨L, ⟨r, -, Q, _, A, hdet, rfl⟩, hred, hblue⟩
  let e := Infinite.natEmbedding Atom
  let reds : List Atom := (List.range (r + 1)).map e
  let blues : List Atom := (List.range (r + 1)).map fun i => e (i + (r + 1))
  let u₁ : List (Label × Atom) := reds.map fun a => (.red, a)
  let u₂ : List (Label × Atom) := blues.map fun a => (.blue, a)
  let u : List (Label × Atom) := u₁ ++ u₂
  have hsnd₁ : u₁.map Prod.snd = reds := by simp [u₁]
  have hsnd₂ : u₂.map Prod.snd = blues := by simp [u₂]
  have hu : IsColorWord u := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
      simp
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
      simp
  have hnot : ∀ a ∈ reds, a ∉ blues := by
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hb
    have := e.injective hj
    rw [List.mem_range] at hi
    omega
  have hlast_red : ∀ a ∈ reds, LastLabelIs u a .red := by
    intro a ha
    rw [← lastLabel_eq_some_iff, lastLabel_append,
      lastLabel_eq_none_iff.mpr (by rw [hsnd₂]; exact hnot a ha), Option.none_or]
    exact lastLabel_of_forall (c := .red) (by simp [u₁]) (by rw [hsnd₁]; exact ha)
  have hlast_blue : ∀ a ∈ blues, LastLabelIs u a .blue := by
    intro a ha
    rw [← lastLabel_eq_some_iff, lastLabel_append,
      lastLabel_of_forall (c := .blue) (by simp [u₂]) (by rw [hsnd₂]; exact ha)]
    rfl
  have hsplit : ∀ {v : List (Label × Atom)} {a : Atom}, v ++ [(.query, a)] ∈ A.language →
      ∃ c ∈ A.reachable v, ∃ c', A.Run c [(.query, a)] c' ∧ c'.state ∈ A.accept := by
    intro v a hmem
    obtain ⟨q₀, hq₀, c', hr, hacc⟩ := (A.mem_language_iff _).mp hmem
    obtain ⟨c, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    exact ⟨c, ⟨q₀, hq₀, h₁⟩, c', h₂, hacc⟩
  have he0 : e 0 ∈ reds := List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos r), rfl⟩
  obtain ⟨c, hc, -⟩ := hsplit (hred _ (append_query_mem_lastColorLang_iff.mpr
    ⟨hu, hlast_red _ he0⟩))
  have hcard : ∀ l : List Atom, l = reds ∨ l = blues → ∃ x ∈ l, x ∉ c.atoms := by
    rintro l hl
    have hnodup : l.Nodup := by
      rcases hl with rfl | rfl
      · exact List.Nodup.map e.injective List.nodup_range
      · exact List.Nodup.map (fun i j h => by simpa using e.injective h) List.nodup_range
    have hlen : l.length = r + 1 := by rcases hl with rfl | rfl <;> simp [reds, blues]
    have hlt : c.atoms.card < l.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
      exact Nat.lt_succ_of_le c.card_atoms_le
    obtain ⟨x, hx, hxc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, List.mem_toFinset.mp hx, hxc⟩
  obtain ⟨x, hx, hxc⟩ := hcard _ (Or.inl rfl)
  obtain ⟨y, hy, hyc⟩ := hcard _ (Or.inr rfl)
  obtain ⟨c₁, hc₁, c', hrun, hacc⟩ := hsplit (hred _ (append_query_mem_lastColorLang_iff.mpr
    ⟨hu, hlast_red _ hx⟩))
  have hc₁c : c₁ = c := RegisterAutomaton.reachable_subsingleton_of_isDeterministic hdet _ hc₁ hc
  subst hc₁c
  have hxy : x ≠ y := fun h => hnot x hx (h ▸ hy)
  let π : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm (Equiv.swap x y)
  have hπy : π • y = x := Equiv.swap_apply_right x y
  have hfix : π • c₁ = c₁ := by
    refine Config.ext rfl (funext fun i => ?_)
    change π • c₁.regs i = c₁.regs i
    cases hci : c₁.regs i with
    | none => rfl
    | some z =>
      have hz : z ∈ c₁.atoms := EffectiveSynthesis.Config.mem_atoms.mpr ⟨i, hci⟩
      change some (Equiv.swap x y z) = some z
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hxc (by rw [← h]; exact hz))
        (fun h => hyc (by rw [← h]; exact hz))]
  have hreach : c₁ ∈ A.reachable (actWord π u) := by
    rw [RegisterAutomaton.reachable_actWord, ← hfix]
    exact Set.smul_mem_smul_set hc₁
  obtain ⟨q₀, hq₀, hr⟩ := hreach
  have hacc' : actWord π u ++ [(.query, x)] ∈ A.language :=
    (A.mem_language_iff _).mpr ⟨q₀, hq₀, c', hr.append hrun, hacc⟩
  refine hblue _ (append_query_mem_lastColorLang_iff.mpr ⟨hu.actWord π, ?_⟩) hacc'
  have h := (hlast_blue y hy).actWord π
  rwa [hπy] at h

/-- Over infinite equality atoms, the red last-colour language is not deterministically
recognizable: it would itself separate red from blue. -/
theorem not_isDRARecognizable_lastColorLang_red [Infinite Atom] :
    ¬IsDRARecognizable (eqStructure Atom) (lastColorLang .red : Language (Label × Atom)) :=
  fun h => not_exists_dra_separator ⟨_, h, fun _ hw => hw, fun _ hw hw' =>
    disjoint_lastColorLang hw' hw⟩

/-- **Two disjoint one-register languages have no deterministic separator.** Over infinite equality
atoms there are two disjoint languages, each recognized by a one-register automaton without
guessing, such that no language recognized by a deterministic register automaton contains the first
and is disjoint from the second.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §9, for existence of nonseparable disjoint NRA
languages. The explicit one-register witnesses are derived here. -/
theorem exists_disjoint_nra_not_dra_separable [Infinite Atom] :
    ∃ L₁ L₂ : Language (Label × Atom),
      IsOneNRARecognizable (eqStructure Atom) L₁ ∧ IsOneNRARecognizable (eqStructure Atom) L₂ ∧
      (∀ w ∈ L₁, w ∉ L₂) ∧
      ¬∃ L : Language (Label × Atom), IsDRARecognizable (eqStructure Atom) L ∧
        (∀ w ∈ L₁, w ∈ L) ∧ (∀ w ∈ L₂, w ∉ L) :=
  ⟨lastColorLang .red, lastColorLang .blue, isOneNRARecognizable_lastColorLang (by decide),
    isOneNRARecognizable_lastColorLang (by decide), fun _ hw => disjoint_lastColorLang hw,
    not_exists_dra_separator⟩

end Cslib.Automata.Register.DisjointSeparation
