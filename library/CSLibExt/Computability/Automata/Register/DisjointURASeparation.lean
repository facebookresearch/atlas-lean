/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Determinization
public import CSLibExt.Computability.Automata.Register.DisjointSeparation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Disjoint NRA languages over equality atoms with no unambiguous (URA) separator

In `DisjointSeparation`, the explicit colored one-query pair `(lastColorLang .red,
lastColorLang .blue)` witnesses the observation of Klin, Lasota, and Toruńczyk (FoSSaCS 2021,
Section 9) that disjoint 1-register NFA languages over equality atoms need not admit a
**deterministic** register automaton separator. In that one-query witness, however,
`lastColorNRA M .red` is itself **unambiguous** (`1`-URA without guessing), raising the question of
whether every pair of disjoint input-storing register-automaton languages over equality atoms
`(Atom, =)` admits an **unambiguous** input-storing register automaton separator (contrast
Colcombet, STACS 2012, Section 3.3, Conjecture 5 and DCFS 2015, Section 5, Theorem 13 for the
model with arbitrary register reassignment / guessing).

This module establishes both positive and negative results in the standard input-storing
(no-guessing) model over infinite equality atoms `(Atom, =)`:

1. `DisjointSeparation.lastColorNRA_isUnambiguous` and `exists_ura_separator_lastColorLang`:
   the one-query disjoint pair `(lastColorLang .red, lastColorLang .blue)` of `DisjointSeparation`
   **is** separated by a 1-register unambiguous register automaton without guessing over every
   relational structure `M`.
2. `not_exists_ura_separator_twoQuery`, `exists_disjoint_nra_not_ura_separable`,
   `exists_ura_separator_twoQuery_reverse`, and
   `not_isURARecognizable_compl_twoQueryBlueOrdLang`: over infinite `(Atom, =)`, `twoQueryRedOrLang`
   (`1`-NRA without guessing) and `twoQueryBlueOrdLang` (`2`-URA without guessing) are disjoint,
   separable in the reverse direction (`twoQueryBlueOrdLang → twoQueryRedOrLang`), yet admit **no**
   unambiguous input-storing separator in the forward direction (`twoQueryRedOrLang →
   twoQueryBlueOrdLang`) for any `(r, Q)`, and `twoQueryBlueOrdLangᶜ` is not no-guessing
   `URA`-recognizable.

## References

* T. Colcombet, *Forms of Determinism for Automata*, STACS 2012, LIPIcs vol. 14, pp. 1–23.
* T. Colcombet, *Unambiguity in Automata Theory*, DCFS 2015, LNCS vol. 9118, pp. 3–18.
* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-- A data language is URA-recognizable over `M` (without guessing) if it is recognized by some
unambiguous register automaton with a positive number of registers and finitely many control states.
-/
def IsURARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : RegisterAutomaton M S Q r),
    A.IsUnambiguous ∧ A.language = L

/-- Helper packaging an unambiguous register automaton on any finite state type into
`IsURARecognizable`. -/
theorem isURARecognizable_of_finite {Sig : ℕ → Type*} {Atom S Q : Type*} [Finite Q]
    {M : RelStructure Sig Atom} {r : ℕ} (hr : 0 < r) (A : RegisterAutomaton M S Q r)
    (hura : A.IsUnambiguous) : IsURARecognizable M A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨r, hr, Fin n, inferInstance, A.reindex e, ?_, A.language_reindex e⟩
  intro w cs₁ cs₂ h₁ h₂
  have hback : ∀ cs, (A.reindex e).IsAcceptingRunTrace w cs →
      A.IsAcceptingRunTrace w (cs.map fun c => ⟨e.symm c.state, c.regs⟩) := by
    rintro cs ⟨⟨hlen, ⟨_, ⟨q₀, hq₀, rfl⟩, h0⟩, hsteps⟩, hpos, hacc⟩
    obtain ⟨qf, hqf, hEqf⟩ := hacc
    refine ⟨⟨by simp [hlen], ⟨q₀, hq₀, ?_⟩, fun i hi => ?_⟩, by simp [hpos], ?_⟩
    · simp [h0, Config.init]
    · obtain ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hg, hregs⟩ := hsteps i hi
      refine ⟨t, ht, ?_, hlab, ?_, ?_, by simpa using hregs⟩
      · simpa using congrArg e.symm hsrc
      · simpa using congrArg e.symm hdst
      · simpa using hg
    · simp only [List.length_map, List.getElem_map]
      rw [← hEqf, Equiv.symm_apply_apply]
      exact hqf
  have hmap : cs₁.map (fun c => (⟨e.symm c.state, c.regs⟩ : Config Q Atom r)) =
      cs₂.map (fun c => ⟨e.symm c.state, c.regs⟩) :=
    hura w _ _ (hback cs₁ h₁) (hback cs₂ h₂)
  refine List.ext_getElem (by
    have := congrArg List.length hmap; simpa using this) fun i hi₁ hi₂ => ?_
  have hEq : (⟨e.symm cs₁[i].state, cs₁[i].regs⟩ : Config Q Atom r) =
      ⟨e.symm cs₂[i].state, cs₂[i].regs⟩ := by
    have := congrArg (fun l => l[i]?) hmap
    simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
  exact Config.ext (e.symm.injective (congrArg Config.state hEq))
    (congrArg (Config.regs (Q := Q)) hEq)

section

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}
  {A : RegisterAutomaton M S Q r}

private theorem run_last_step {c d : Config Q Atom r} {u : List (S × Atom)} {p : S × Atom}
    (hr : A.Run c (u ++ [p]) d) : ∃ m, A.Run c u m ∧ A.Step m p d := by
  obtain ⟨m, hm, hs⟩ := RegisterAutomaton.run_append_iff.mp hr
  cases hs with
  | cons h hn => cases hn; exact ⟨m, hm, h⟩

private theorem mem_language_singletons (B : RegisterAutomaton M S Q r) (q₀ qf : Q)
    (hi : B.init = {q₀}) (hf : B.accept = {qf}) (w : List (S × Atom)) :
    w ∈ B.language ↔ ∃ d, B.Run (Config.init q₀) w d ∧ d.state = qf := by
  simp [RegisterAutomaton.mem_language_iff, hi, hf]

-- A loop guarded by inequality cannot be mistaken for a store into register i.
private theorem prev_of_loop [inst : DecidableEq Atom] {x : Atom} {i : Fin r}
    {c d stored : Config Q Atom r} (hs : c.state = d.state) (hr : d.regs = c.regs)
    (hne : x ≠ (c.regs i).getD x) : c = if d.regs i = some x then stored else d := by
  split
  · rename_i h
    rw [← hr, h] at hne
    exact absurd rfl hne
  · exact Config.ext hs hr.symm

-- A unique accepting configuration determines the whole trace if each reachable
-- predecessor can be recovered from the next configuration and the input atom.
private theorem isUnambiguous_of_predecessor (q₀ qf : Q)
    (hinit : A.init = {q₀}) (haccept : A.accept = {qf})
    (prev : Atom → Config Q Atom r → Config Q Atom r)
    (hprev : ∀ {u c p d}, A.Run (Config.init q₀) u c → A.Step c p d → c = prev p.2 d)
    (hfinal : ∀ {w c d}, A.Run (Config.init q₀) w c → A.Run (Config.init q₀) w d →
      c.state = qf → d.state = qf → c = d) : A.IsUnambiguous := by
  rintro w cs₁ cs₂ ⟨⟨hlen₁, ⟨q₁, hq₁, h0₁⟩, hs₁⟩, _, ha₁⟩
    ⟨⟨hlen₂, ⟨q₂, hq₂, h0₂⟩, hs₂⟩, _, ha₂⟩
  simp only [hinit, Set.mem_singleton_iff] at hq₁ hq₂
  subst q₁; subst q₂
  have prefixRun (cs : List (Config Q Atom r)) (hlen : cs.length = w.length + 1)
      (h0 : cs[0]'(by omega) = Config.init q₀)
      (hs : ∀ i (hi : i < w.length), A.Step (cs[i]'(by omega)) w[i] (cs[i + 1]'(by omega)))
      (k : ℕ) (hk : k ≤ w.length) : A.Run (Config.init q₀) (w.take k) (cs[k]'(by omega)) := by
    induction k with
    | zero => rw [List.take_zero, h0]; exact .nil _
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem hk]
      exact (ih (by omega)).append (.cons (hs k hk) (.nil _))
  have hr₁ := prefixRun cs₁ hlen₁ h0₁ hs₁
  have hr₂ := prefixRun cs₂ hlen₂ h0₂ hs₂
  have heq (i : ℕ) (hi : i ≤ w.length) : cs₁[i]'(by omega) = cs₂[i]'(by omega) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      refine hfinal (hr₁ _ le_rfl) (hr₂ _ le_rfl) ?_ ?_
      · simpa [haccept, hlen₁] using ha₁
      · simpa [haccept, hlen₂] using ha₂
    | of_succ i hi ih =>
      rw [hprev (hr₁ i (by omega)) (hs₁ i hi), hprev (hr₂ i (by omega)) (hs₂ i hi), ih]
  exact List.ext_getElem (hlen₁.trans hlen₂.symm) fun i _ _ => heq i (by omega)

end

/-! ### Part 1: One-query disjoint pair `(lastColorLang .red, lastColorLang .blue)` is 1-URA
separable -/

namespace DisjointSeparation

-- A match in the tracking state means the last step stored the atom, not a loop.
private def lastColorPrev {Atom : Type*} [inst : DecidableEq Atom] (x : Atom)
    (d : Config SepState Atom 1) : Config SepState Atom 1 :=
  match d.state with
  | .idle => Config.init .idle
  | .track => if d.regs 0 = some x then Config.init .idle else d
  | .done => ⟨.track, d.regs⟩

private theorem lastColor_done {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
    {c : Label} (hc : c ≠ .query) {u : List (Label × Atom)} {p : Label × Atom}
    {d : Config SepState Atom 1} (hr : (lastColorNRA M c).Run (Config.init .idle) (u ++ [p]) d)
    (hd : d.state = .done) : d = ⟨.done, fun _ => some p.2⟩ := by
  obtain ⟨m, hm, t, ht, hsrc, _, hdst, hg, hregs⟩ := run_last_step hr
  rcases mem_lastColorNRA_rules.mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hdst.trans hd
  obtain ⟨b, hb, -, -⟩ := (lastColorNRA_run_inv hc hm).2.1 hsrc.symm
  rw [hb] at hg hregs
  rw [show p.2 = b from evalPartial_regEqGuard.mp hg]
  exact Config.ext hd hregs

/-- **Unambiguity of `lastColorNRA`.** For a label `c` other than `.query`, the one-register
automaton `lastColorNRA M c` is unambiguous: every data word has at most one accepting run
trace. -/
theorem lastColorNRA_isUnambiguous {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    {c : Label} (hc : c ≠ .query) : (lastColorNRA M c).IsUnambiguous := by
  classical
  refine isUnambiguous_of_predecessor .idle .done rfl rfl lastColorPrev ?_ ?_
  · rintro u m p d hr ⟨t, ht, hsrc, _, hdst, hg, hregs⟩
    have hidle := (lastColorNRA_run_inv hc hr).1
    rcases mem_lastColorNRA_rules.mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold lastColorPrev <;> rw [← hdst]
    · exact (hidle hsrc.symm).2
    · exact (hidle hsrc.symm).2
    · simpa [hregs, Config.update] using (hidle hsrc.symm).2
    · exact prev_of_loop (hsrc.symm.trans hdst) hregs hg.2
    · exact prev_of_loop (hsrc.symm.trans hdst) hregs hg.2
    · exact Config.ext hsrc.symm hregs.symm
  · intro w d₁ d₂ hr₁ hr₂ hd₁ hd₂
    rcases List.eq_nil_or_concat w with rfl | ⟨u, p, hw⟩
    · cases hr₁; cases hr₂; rfl
    · rw [List.concat_eq_append] at hw
      subst w
      exact (lastColor_done hc hr₁ hd₁).trans (lastColor_done hc hr₂ hd₂).symm

/-- **An unambiguous separator for the red and blue last-colour languages.** Over any relational
structure `M`, some language that is URA-recognizable over `M` (`IsURARecognizable`) contains
`lastColorLang .red` and is disjoint from `lastColorLang .blue`. -/
theorem exists_ura_separator_lastColorLang {Sig : ℕ → Type*} {Atom : Type*}
    (M : RelStructure Sig Atom) :
    ∃ L : Language (Label × Atom), IsURARecognizable M L ∧
      (∀ w ∈ (lastColorLang .red : Language (Label × Atom)), w ∈ L) ∧
      (∀ w ∈ (lastColorLang .blue : Language (Label × Atom)), w ∉ L) := by
  refine ⟨lastColorLang .red, ?_, fun _ hw => hw, fun _ hw hw' => disjoint_lastColorLang hw' hw⟩
  have hura := isURARecognizable_of_finite Nat.one_pos (lastColorNRA M .red)
    (lastColorNRA_isUnambiguous M (by decide))
  rwa [lastColorNRA_language (by decide)] at hura

end DisjointSeparation

/-! ### Part 2: Two disjoint NRAs over equality atoms with NO URA separator -/

namespace DisjointURANonSeparation

/-- Four-element label alphabet for the two-query separation counterexample. -/
inductive TQLabel
  | red
  | blue
  | q1
  | q2
  deriving DecidableEq

/-- Encode `TQLabel` into `Fin 4`. -/
def TQLabel.toFin : TQLabel → Fin 4
  | .red => 0
  | .blue => 1
  | .q1 => 2
  | .q2 => 3

instance : Finite TQLabel :=
  Finite.of_injective TQLabel.toFin fun x y h => by
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- A prefix word using only `.red` and `.blue` labels. -/
def IsRBWord {Atom : Type*} (u : List (TQLabel × Atom)) : Prop :=
  ∀ p ∈ u, p.1 = .red ∨ p.1 = .blue

theorem IsRBWord.append {Atom : Type*} {u v : List (TQLabel × Atom)}
    (hu : IsRBWord u) (hv : IsRBWord v) : IsRBWord (u ++ v) := fun p hp => by
  rcases List.mem_append.mp hp with h | h
  · exact hu p h
  · exact hv p h

private theorem IsRBWord.snoc {Atom : Type*} {u : List (TQLabel × Atom)} {x : TQLabel × Atom}
    (hu : IsRBWord u) (hx : x.1 = .red ∨ x.1 = .blue) : IsRBWord (u ++ [x]) :=
  hu.append fun _ hp => List.mem_singleton.mp hp ▸ hx

private theorem idle_snoc {Atom Q : Type*} {r : ℕ} {idle : Q} {c d : Config Q Atom r}
    {u : List (TQLabel × Atom)} {x : TQLabel × Atom} (h : IsRBWord u ∧ c = Config.init idle)
    (hx : x.1 = .red ∨ x.1 = .blue) (hs : idle = d.state) (hr : d.regs = c.regs) :
    IsRBWord (u ++ [x]) ∧ d = Config.init idle := by
  obtain ⟨hu, rfl⟩ := h
  exact ⟨hu.snoc hx, Config.ext hs.symm hr⟩

/-- The last occurrence of `a` in `u` carries label `c`. -/
def RBLastIs {Atom : Type*} (u : List (TQLabel × Atom)) (a : Atom) (c : TQLabel) : Prop :=
  ∃ u₁ u₂, u = u₁ ++ (c, a) :: u₂ ∧ a ∉ u₂.map Prod.snd

theorem RBLastIs.unique {Atom : Type*} {u : List (TQLabel × Atom)} {a : Atom} {c₁ c₂ : TQLabel}
    (h₁ : RBLastIs u a c₁) (h₂ : RBLastIs u a c₂) : c₁ = c₂ := by
  classical
  obtain ⟨u₁, v₁, hu₁, ha₁⟩ := h₁
  obtain ⟨u₂, v₂, hu₂, ha₂⟩ := h₂
  have hfind : ∀ (as bs : List (TQLabel × Atom)) (c : TQLabel),
      a ∉ as.map Prod.snd →
      (as.reverse ++ (c, a) :: bs.reverse).find? (fun p => decide (p.2 = a)) = some (c, a) := by
    intro as bs c ha
    have hnone : as.reverse.find? (fun p => decide (p.2 = a)) = none :=
      List.find?_eq_none.mpr fun p hp hpa =>
        ha (List.mem_map.mpr ⟨p, List.mem_reverse.mp hp, of_decide_eq_true hpa⟩)
    simp [List.find?_append, hnone]
  have hrev := congrArg (fun l => l.reverse.find? (fun p => decide (p.2 = a))) (hu₁.symm.trans hu₂)
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hrev
  rw [hfind v₁ u₁ c₁ ha₁, hfind v₂ u₂ c₂ ha₂] at hrev
  exact (Prod.mk.inj (Option.some.inj hrev)).1

/-- **First language:** the words `u ++ [(.q1, a), (.q2, b)]` with `IsRBWord u` in which the
last occurrence of `a` in `u` has label `.red` or the last occurrence of `b` in `u` has label
`.red`. -/
def twoQueryRedOrLang {Atom : Type*} : Language (TQLabel × Atom) :=
  {w | ∃ u a b, w = u ++ [(.q1, a), (.q2, b)] ∧ IsRBWord u ∧
    (RBLastIs u a .red ∨ RBLastIs u b .red)}

/-- **Second language:** the words
`u₁ ++ [(.blue, a)] ++ u₂ ++ [(.blue, b)] ++ u₃ ++ [(.q1, a), (.q2, b)]` in which `u₁`, `u₂`
and `u₃` are `.red`/`.blue` words, $a \ne b$, `a` occurs in neither `u₂` nor `u₃`, and `b`
does not occur in `u₃`. -/
def twoQueryBlueOrdLang {Atom : Type*} : Language (TQLabel × Atom) :=
  {w | ∃ u₁ u₂ u₃ a b,
    w = u₁ ++ [(.blue, a)] ++ u₂ ++ [(.blue, b)] ++ u₃ ++ [(.q1, a), (.q2, b)] ∧
    IsRBWord u₁ ∧ IsRBWord u₂ ∧ IsRBWord u₃ ∧ a ≠ b ∧
    a ∉ u₂.map Prod.snd ∧ a ∉ u₃.map Prod.snd ∧ b ∉ u₃.map Prod.snd}

private theorem suffix_two_inj {Atom : Type*} {u v : List (TQLabel × Atom)}
    {p₁ p₂ q₁ q₂ : TQLabel × Atom}
    (h : u ++ [p₁, p₂] = v ++ [q₁, q₂]) : u = v ∧ p₁ = q₁ ∧ p₂ = q₂ := by
  have h1 : (u ++ [p₁]) ++ [p₂] = (v ++ [q₁]) ++ [q₂] := by simpa [List.append_assoc] using h
  obtain ⟨hup, rfl⟩ := List.append_singleton_inj.mp h1
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hup
  exact ⟨rfl, rfl, rfl⟩

/-- `twoQueryRedOrLang` and `twoQueryBlueOrdLang` are disjoint over every atom domain. -/
theorem disjoint_twoQueryLang {Atom : Type*} {w : List (TQLabel × Atom)}
    (hred : w ∈ (twoQueryRedOrLang : Language (TQLabel × Atom))) :
    w ∉ (twoQueryBlueOrdLang : Language (TQLabel × Atom)) := by
  obtain ⟨u, a, b, rfl, -, hor⟩ := hred
  rintro ⟨u₁, u₂, u₃, a', b', hEq, -, -, -, hne, ha₂, ha₃, hb₃⟩
  have hEq' : u ++ [(.q1, a), (.q2, b)] =
      (u₁ ++ [(.blue, a')] ++ u₂ ++ [(.blue, b')] ++ u₃) ++ [(.q1, a'), (.q2, b')] := by
    simpa [List.append_assoc] using hEq
  obtain ⟨rfl, hq1, hq2⟩ := suffix_two_inj hEq'
  cases hq1; cases hq2
  have hblue_a : RBLastIs (u₁ ++ [(.blue, a)] ++ u₂ ++ [(.blue, b)] ++ u₃) a .blue := by
    refine ⟨u₁, u₂ ++ [(.blue, b)] ++ u₃, by simp [List.append_assoc], ?_⟩
    simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons, List.map_nil,
      List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ha₂, hne⟩, ha₃⟩
  have hblue_b : RBLastIs (u₁ ++ [(.blue, a)] ++ u₂ ++ [(.blue, b)] ++ u₃) b .blue :=
    ⟨u₁ ++ [(.blue, a)] ++ u₂, u₃, by simp [List.append_assoc], hb₃⟩
  rcases hor with hra | hrb
  · exact absurd (hra.unique hblue_a) (by decide)
  · exact absurd (hrb.unique hblue_b) (by decide)

/-! #### 1-register NRA for `twoQueryRedOrLang` -/

/-- Control states of `twoQueryRedOrNRA`. -/
inductive RedOrState
  | idle
  | trackA
  | gotQ1A
  | trackB
  | skipQ1B
  | done
  deriving DecidableEq

/-- Encode `RedOrState` into `Fin 6`. -/
def RedOrState.toFin : RedOrState → Fin 6
  | .idle => 0
  | .trackA => 1
  | .gotQ1A => 2
  | .trackB => 3
  | .skipQ1B => 4
  | .done => 5

instance : Finite RedOrState :=
  Finite.of_injective RedOrState.toFin fun x y h => by
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- One-register automaton without guessing with initial state `.idle` and accepting state
`.done`. In `.idle` it reads `.red` and `.blue` letters, and on a `.red` letter it may instead
store the letter's atom and move to `.trackA` or `.trackB`. In `.trackA` and `.trackB` it reads
`.red` and `.blue` letters whose atom differs from the stored one. From `.trackA` a `.q1` letter
carrying the stored atom leads to `.gotQ1A`, from which any `.q2` letter leads to `.done`; from
`.trackB` any `.q1` letter leads to `.skipQ1B`, from which a `.q2` letter carrying the stored
atom leads to `.done`. -/
def twoQueryRedOrNRA {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) :
    RegisterAutomaton M TQLabel RedOrState 1 where
  init := {.idle}
  accept := {.done}
  rules :=
    {⟨.idle, .red, .top, none, .idle⟩,
     ⟨.idle, .blue, .top, none, .idle⟩,
     ⟨.idle, .red, .top, some 0, .trackA⟩,
     ⟨.trackA, .red, regNeGuard Sig, none, .trackA⟩,
     ⟨.trackA, .blue, regNeGuard Sig, none, .trackA⟩,
     ⟨.trackA, .q1, regEqGuard Sig, none, .gotQ1A⟩,
     ⟨.gotQ1A, .q2, .top, none, .done⟩,
     ⟨.idle, .red, .top, some 0, .trackB⟩,
     ⟨.trackB, .red, regNeGuard Sig, none, .trackB⟩,
     ⟨.trackB, .blue, regNeGuard Sig, none, .trackB⟩,
     ⟨.trackB, .q1, .top, none, .skipQ1B⟩,
     ⟨.skipQ1B, .q2, regEqGuard Sig, none, .done⟩}
  rules_finite := by
    repeat' apply Set.Finite.insert
    exact Set.finite_singleton _

private theorem redOr_idle_run {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    {u : List (TQLabel × Atom)} (hu : IsRBWord u) :
    (twoQueryRedOrNRA M).Run (Config.init .idle) u (Config.init .idle) := by
  induction u with
  | nil => exact .nil _
  | cons p u ih =>
    have hp := hu p List.mem_cons_self
    have hu' : IsRBWord u := fun q hq => hu q (List.mem_cons_of_mem _ hq)
    refine .cons ?_ (ih hu')
    rcases hp with h | h
    · exact ⟨⟨.idle, .red, .top, none, .idle⟩, by simp [twoQueryRedOrNRA], rfl, h.symm, rfl,
        QFFormula.evalPartial_top _ _, rfl⟩
    · exact ⟨⟨.idle, .blue, .top, none, .idle⟩, by simp [twoQueryRedOrNRA], rfl, h.symm, rfl,
        QFFormula.evalPartial_top _ _, rfl⟩

private theorem redOr_track_run {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    (q : RedOrState) (hq : q = .trackA ∨ q = .trackB) {x : Atom} {u : List (TQLabel × Atom)}
    (hu : IsRBWord u) (hx : x ∉ u.map Prod.snd) :
    (twoQueryRedOrNRA M).Run ⟨q, fun _ => some x⟩ u ⟨q, fun _ => some x⟩ := by
  induction u with
  | nil => exact .nil _
  | cons p u ih =>
    have hp := hu p List.mem_cons_self
    have hu' : IsRBWord u := fun p' hp' => hu p' (List.mem_cons_of_mem _ hp')
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have hg := (evalPartial_regNeGuard (M := M) (Sig := Sig)).mpr (Ne.symm hx.1)
    refine .cons ?_ (ih hu' hx.2)
    rcases hq with rfl | rfl <;> rcases hp with h | h
    · exact ⟨⟨.trackA, .red, regNeGuard Sig, none, .trackA⟩, by simp [twoQueryRedOrNRA],
        rfl, h.symm, rfl, hg, rfl⟩
    · exact ⟨⟨.trackA, .blue, regNeGuard Sig, none, .trackA⟩, by simp [twoQueryRedOrNRA],
        rfl, h.symm, rfl, hg, rfl⟩
    · exact ⟨⟨.trackB, .red, regNeGuard Sig, none, .trackB⟩, by simp [twoQueryRedOrNRA],
        rfl, h.symm, rfl, hg, rfl⟩
    · exact ⟨⟨.trackB, .blue, regNeGuard Sig, none, .trackB⟩, by simp [twoQueryRedOrNRA],
        rfl, h.symm, rfl, hg, rfl⟩

private theorem redOr_store {Atom : Type*} {u : List (TQLabel × Atom)} {x : TQLabel × Atom}
    {r s : Fin 1 → Option Atom} (hu : IsRBWord u) (hx : x.1 = .red)
    (hs : s = Config.update r (some 0) x.2) :
    ∃ a, s = (fun _ => some a) ∧ IsRBWord (u ++ [x]) ∧ RBLastIs (u ++ [x]) a .red :=
  ⟨x.2, hs.trans (update_some_zero _ _), hu.snoc (Or.inl hx),
    u, [], congrArg (u ++ [·]) (Prod.ext hx rfl), by simp⟩

-- Both tracking branches retain the last red occurrence across either colour.
private theorem redOr_track_snoc {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
    {u : List (TQLabel × Atom)} {x : TQLabel × Atom} {r s : Fin 1 → Option Atom}
    (h : ∃ a, r = (fun _ => some a) ∧ IsRBWord u ∧ RBLastIs u a .red)
    (hx : x.1 = .red ∨ x.1 = .blue) (hg : QFFormula.evalPartial M r x.2 (regNeGuard Sig))
    (hs : s = r) :
    ∃ a, s = (fun _ => some a) ∧ IsRBWord (u ++ [x]) ∧ RBLastIs (u ++ [x]) a .red := by
  obtain ⟨a, rfl, hu, u₁, u₂, huEq, hnot⟩ := h
  have hne : a ≠ x.2 := (evalPartial_regNeGuard.mp hg).symm
  exact ⟨a, hs, hu.snoc hx, u₁, u₂ ++ [x], by rw [huEq]; simp [List.append_assoc],
    by simp [hnot, hne]⟩

theorem twoQueryRedOrNRA_language {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) :
    (twoQueryRedOrNRA M).language = twoQueryRedOrLang := by
  ext w
  rw [mem_language_singletons (twoQueryRedOrNRA M) .idle .done rfl rfl]
  constructor
  · rintro ⟨d, hr, hdone⟩
    -- Inductive invariant along `w`
    have hinv : ∀ {v : List (TQLabel × Atom)} {c : Config RedOrState Atom 1},
        (twoQueryRedOrNRA M).Run (Config.init .idle) v c →
        match c.state with
        | .idle => IsRBWord v ∧ c = Config.init .idle
        | .trackA => ∃ a, c.regs = (fun _ => some a) ∧ IsRBWord v ∧ RBLastIs v a .red
        | .gotQ1A => ∃ u a, v = u ++ [(.q1, a)] ∧ IsRBWord u ∧ RBLastIs u a .red
        | .trackB => ∃ b, c.regs = (fun _ => some b) ∧ IsRBWord v ∧ RBLastIs v b .red
        | .skipQ1B => ∃ u a b, c.regs = (fun _ => some b) ∧
            v = u ++ [(.q1, a)] ∧ IsRBWord u ∧ RBLastIs u b .red
        | .done => v ∈ (twoQueryRedOrLang : Language (TQLabel × Atom)) := by
      intro v
      induction v using List.reverseRecOn with
      | nil =>
        intro c hrc
        cases hrc
        exact ⟨fun _ h => by simp at h, rfl⟩
      | append_singleton u x ih =>
        intro c hrc
        obtain ⟨c₁, h₁, t, ht, hsrc, hlab, hdst, hg, hregs⟩ := run_last_step hrc
        have hih := ih h₁
        simp only [twoQueryRedOrNRA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [← hsrc] at hih <;> rw [← hdst]
        · exact idle_snoc hih (Or.inl hlab.symm) hdst hregs
        · exact idle_snoc hih (Or.inr hlab.symm) hdst hregs
        · exact redOr_store hih.1 hlab.symm hregs
        · exact redOr_track_snoc hih (Or.inl hlab.symm) hg hregs
        · exact redOr_track_snoc hih (Or.inr hlab.symm) hg hregs
        · obtain ⟨a, ha, hu, hlast⟩ := hih
          rw [ha] at hg
          have hEq : x.2 = a := (evalPartial_regEqGuard (M := M)).mp hg
          exact ⟨u, a, congrArg (u ++ [·]) (Prod.ext hlab.symm hEq), hu, hlast⟩
        · obtain ⟨u₀, a, huEq, hu₀, hlast⟩ := hih
          exact ⟨u₀, a, x.2,
            by rw [huEq, show x = (.q2, x.2) from Prod.ext hlab.symm rfl]; simp,
            hu₀, Or.inl hlast⟩
        · exact redOr_store hih.1 hlab.symm hregs
        · exact redOr_track_snoc hih (Or.inl hlab.symm) hg hregs
        · exact redOr_track_snoc hih (Or.inr hlab.symm) hg hregs
        · obtain ⟨b, hb, hu, hlast⟩ := hih
          rw [hb] at hregs
          exact ⟨u, x.2, b, hregs,
            congrArg (u ++ [·]) (Prod.ext hlab.symm rfl), hu, hlast⟩
        · obtain ⟨u₀, a, b, hb, huEq, hu₀, hlast⟩ := hih
          rw [hb] at hg
          have hEq : x.2 = b := (evalPartial_regEqGuard (M := M)).mp hg
          exact ⟨u₀, a, b,
            by rw [huEq, show x = (.q2, b) from Prod.ext hlab.symm hEq]; simp,
            hu₀, Or.inr hlast⟩
    have hres := hinv hr
    rwa [hdone] at hres
  · rintro ⟨u, a, b, rfl, hu, hor⟩
    rcases hor with ⟨u₁, u₂, rfl, ha₂⟩ | ⟨u₁, u₂, rfl, hb₂⟩
    · have hu₁ : IsRBWord u₁ := fun p hp => hu p (by simp [hp])
      have hu₂ : IsRBWord u₂ := fun p hp => hu p (by simp [hp])
      refine ⟨⟨.done, fun _ => some a⟩, ?_, rfl⟩
      have h1 := redOr_idle_run M hu₁
      have h2 : (twoQueryRedOrNRA M).Step (Config.init .idle) (.red, a)
          ⟨.trackA, fun _ => some a⟩ :=
        ⟨⟨.idle, .red, .top, some 0, .trackA⟩, by simp [twoQueryRedOrNRA], rfl, rfl, rfl,
          QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
      have h3 := redOr_track_run M .trackA (Or.inl rfl) hu₂ ha₂
      have h4 : (twoQueryRedOrNRA M).Step ⟨.trackA, fun _ => some a⟩ (.q1, a)
          ⟨.gotQ1A, fun _ => some a⟩ :=
        ⟨⟨.trackA, .q1, regEqGuard Sig, none, .gotQ1A⟩, by simp [twoQueryRedOrNRA],
          rfl, rfl, rfl, (evalPartial_regEqGuard (M := M)).mpr rfl, rfl⟩
      have h5 : (twoQueryRedOrNRA M).Step ⟨.gotQ1A, fun _ => some a⟩ (.q2, b)
          ⟨.done, fun _ => some a⟩ :=
        ⟨⟨.gotQ1A, .q2, .top, none, .done⟩, by simp [twoQueryRedOrNRA],
          rfl, rfl, rfl, QFFormula.evalPartial_top _ _, rfl⟩
      simpa [List.append_assoc] using
        h1.append (.cons h2 (h3.append (.cons h4 (.cons h5 (.nil _)))))
    · have hu₁ : IsRBWord u₁ := fun p hp => hu p (by simp [hp])
      have hu₂ : IsRBWord u₂ := fun p hp => hu p (by simp [hp])
      refine ⟨⟨.done, fun _ => some b⟩, ?_, rfl⟩
      have h1 := redOr_idle_run M hu₁
      have h2 : (twoQueryRedOrNRA M).Step (Config.init .idle) (.red, b)
          ⟨.trackB, fun _ => some b⟩ :=
        ⟨⟨.idle, .red, .top, some 0, .trackB⟩, by simp [twoQueryRedOrNRA], rfl, rfl, rfl,
          QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
      have h3 := redOr_track_run M .trackB (Or.inr rfl) hu₂ hb₂
      have h4 : (twoQueryRedOrNRA M).Step ⟨.trackB, fun _ => some b⟩ (.q1, a)
          ⟨.skipQ1B, fun _ => some b⟩ :=
        ⟨⟨.trackB, .q1, .top, none, .skipQ1B⟩, by simp [twoQueryRedOrNRA],
          rfl, rfl, rfl, QFFormula.evalPartial_top _ _, rfl⟩
      have h5 : (twoQueryRedOrNRA M).Step ⟨.skipQ1B, fun _ => some b⟩ (.q2, b)
          ⟨.done, fun _ => some b⟩ :=
        ⟨⟨.skipQ1B, .q2, regEqGuard Sig, none, .done⟩, by simp [twoQueryRedOrNRA],
          rfl, rfl, rfl, (evalPartial_regEqGuard (M := M)).mpr rfl, rfl⟩
      simpa [List.append_assoc] using
        h1.append (.cons h2 (h3.append (.cons h4 (.cons h5 (.nil _)))))

theorem isOneNRARecognizable_twoQueryRedOrLang {Sig : ℕ → Type*} {Atom : Type*}
    (M : RelStructure Sig Atom) : IsOneNRARecognizable M twoQueryRedOrLang :=
  ⟨RedOrState, inferInstance, twoQueryRedOrNRA M, twoQueryRedOrNRA_language M⟩

/-! #### 2-register NRA for `twoQueryBlueOrdLang` -/

/-- Control states of `twoQueryBlueOrdNRA`. -/
inductive BlueOrdState
  | idle
  | waitB
  | trackBoth
  | gotQ1
  | done
  deriving DecidableEq

/-- Encode `BlueOrdState` into `Fin 5`. -/
def BlueOrdState.toFin : BlueOrdState → Fin 5
  | .idle => 0
  | .waitB => 1
  | .trackBoth => 2
  | .gotQ1 => 3
  | .done => 4

instance : Finite BlueOrdState :=
  Finite.of_injective BlueOrdState.toFin fun x y h => by
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- Guard on two registers: the current input atom equals the atom in register `i`. -/
def eqReg2 (Sig : ℕ → Type*) (i : Fin 2) : QFFormula Sig 2 := .eq none (some i)

/-- Guard on two registers: the negation of `eqReg2 Sig i`, so the current input atom differs
from the atom in register `i`. -/
def neReg2 (Sig : ℕ → Type*) (i : Fin 2) : QFFormula Sig 2 := .neg (eqReg2 Sig i)

/-- Guard on two registers: the conjunction of `neReg2 Sig 0` and `neReg2 Sig 1`, so the
current input atom differs from the atoms in both registers. -/
def neBoth2 (Sig : ℕ → Type*) : QFFormula Sig 2 := .and (neReg2 Sig 0) (neReg2 Sig 1)

/-- Valuation on 2 registers placing `some a` in slot `0` and `b` in slot `1`. -/
def regPair {Atom : Type*} (a : Atom) (b : Option Atom) : Fin 2 → Option Atom
  | 0 => some a
  | 1 => b

private theorem evalPartial_eqReg2_0 {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
    {a x : Atom} {b : Option Atom} :
    QFFormula.evalPartial M (regPair a b) x (eqReg2 Sig 0) ↔ x = a := by
  simp [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar,
    QFFormula.usedRegs, eqReg2, regPair]

private theorem evalPartial_neReg2_0 {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
    {a x : Atom} {b : Option Atom} :
    QFFormula.evalPartial M (regPair a b) x (neReg2 Sig 0) ↔ x ≠ a := by
  simp [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar,
    QFFormula.usedRegs, neReg2, eqReg2, regPair]

private theorem evalPartial_eqReg2_1 {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
    {a b x : Atom} :
    QFFormula.evalPartial M (regPair a (some b)) x (eqReg2 Sig 1) ↔ x = b := by
  simp [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar,
    QFFormula.usedRegs, eqReg2, regPair]

private theorem evalPartial_neBoth2 {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
    {a b x : Atom} :
    QFFormula.evalPartial M (regPair a (some b)) x (neBoth2 Sig) ↔ x ≠ a ∧ x ≠ b := by
  constructor
  · rintro ⟨_, htot⟩
    simpa [QFFormula.evalTotal, QFFormula.evalVar, neBoth2, neReg2, eqReg2, regPair] using htot
  · rintro ⟨hna, hnb⟩
    refine ⟨?_, ?_⟩
    · intro idx _
      match idx with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · simpa [QFFormula.evalTotal, QFFormula.evalVar, neBoth2, neReg2, eqReg2, regPair] using
        ⟨hna, hnb⟩

/-- Two-register automaton without guessing with initial state `.idle` and accepting state
`.done`. In `.idle` it reads `.red` and `.blue` letters, and on a `.blue` letter it may instead
store the letter's atom in register $0$ and move to `.waitB`. In `.waitB` it reads `.red` and
`.blue` letters whose atom differs from register $0$, and on such a `.blue` letter it may
instead store the atom in register $1$ and move to `.trackBoth`. In `.trackBoth` it reads `.red`
and `.blue` letters whose atom differs from both registers; a `.q1` letter carrying the atom of
register $0$ leads to `.gotQ1`, from which a `.q2` letter carrying the atom of register $1$
leads to `.done`. -/
def twoQueryBlueOrdNRA {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) :
    RegisterAutomaton M TQLabel BlueOrdState 2 where
  init := {.idle}
  accept := {.done}
  rules :=
    {⟨.idle, .red, .top, none, .idle⟩,
     ⟨.idle, .blue, .top, none, .idle⟩,
     ⟨.idle, .blue, .top, some 0, .waitB⟩,
     ⟨.waitB, .red, neReg2 Sig 0, none, .waitB⟩,
     ⟨.waitB, .blue, neReg2 Sig 0, none, .waitB⟩,
     ⟨.waitB, .blue, neReg2 Sig 0, some 1, .trackBoth⟩,
     ⟨.trackBoth, .red, neBoth2 Sig, none, .trackBoth⟩,
     ⟨.trackBoth, .blue, neBoth2 Sig, none, .trackBoth⟩,
     ⟨.trackBoth, .q1, eqReg2 Sig 0, none, .gotQ1⟩,
     ⟨.gotQ1, .q2, eqReg2 Sig 1, none, .done⟩}
  rules_finite := by
    repeat' apply Set.Finite.insert
    exact Set.finite_singleton _

private theorem update_regPair_zero {Atom : Type*} (x : Atom) :
    Config.update (fun _ : Fin 2 => (none : Option Atom)) (some 0) x = regPair x none := by
  funext i
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem update_regPair_one {Atom : Type*} (a b : Atom) :
    Config.update (regPair a none) (some 1) b = regPair a (some b) := by
  funext i
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

-- Keep the two query atoms in the final case: the language proof needs membership,
-- while unambiguity needs to recover the final registers from the suffix.
private theorem blueOrd_run_inv {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
    {v : List (TQLabel × Atom)} {c : Config BlueOrdState Atom 2}
    (hr : (twoQueryBlueOrdNRA M).Run (Config.init .idle) v c) :
    match c.state with
    | .idle => IsRBWord v ∧ c = Config.init .idle
    | .waitB => ∃ u₁ u₂ a, c.regs = regPair a none ∧
        v = u₁ ++ [(.blue, a)] ++ u₂ ∧ IsRBWord u₁ ∧ IsRBWord u₂ ∧ a ∉ u₂.map Prod.snd
    | .trackBoth => ∃ u₁ u₂ u₃ a b, c.regs = regPair a (some b) ∧
        v = u₁ ++ [(.blue, a)] ++ u₂ ++ [(.blue, b)] ++ u₃ ∧
        IsRBWord u₁ ∧ IsRBWord u₂ ∧ IsRBWord u₃ ∧ a ≠ b ∧
        a ∉ u₂.map Prod.snd ∧ a ∉ u₃.map Prod.snd ∧ b ∉ u₃.map Prod.snd
    | .gotQ1 => ∃ u₁ u₂ u₃ a b, c.regs = regPair a (some b) ∧
        v = u₁ ++ [(.blue, a)] ++ u₂ ++ [(.blue, b)] ++ u₃ ++ [(.q1, a)] ∧
        IsRBWord u₁ ∧ IsRBWord u₂ ∧ IsRBWord u₃ ∧ a ≠ b ∧
        a ∉ u₂.map Prod.snd ∧ a ∉ u₃.map Prod.snd ∧ b ∉ u₃.map Prod.snd
    | .done => v ∈ (twoQueryBlueOrdLang : Language (TQLabel × Atom)) ∧
        ∃ u a b, v = u ++ [(.q1, a), (.q2, b)] ∧ c.regs = regPair a (some b) := by
  induction v using List.reverseRecOn generalizing c with
  | nil => cases hr; exact ⟨fun _ h => by simp at h, rfl⟩
  | append_singleton u x ih =>
    obtain ⟨c₁, h₁, t, ht, hsrc, hlab, hdst, hg, hregs⟩ := run_last_step hr
    have hih := ih h₁
    simp only [twoQueryBlueOrdNRA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← hsrc] at hih <;> rw [← hdst]
    · exact idle_snoc hih (Or.inl hlab.symm) hdst hregs
    · exact idle_snoc hih (Or.inr hlab.symm) hdst hregs
    · obtain ⟨hu, rfl⟩ := hih
      exact ⟨u, [], x.2, hregs.trans (update_regPair_zero x.2),
        by rw [show x = (.blue, x.2) from Prod.ext hlab.symm rfl]; simp,
        hu, fun _ h => by simp at h, by simp⟩
    · obtain ⟨u₁, u₂, a, hreg, huEq, hu₁, hu₂, ha₂⟩ := hih
      rw [hreg] at hg hregs
      have hne : x.2 ≠ a := evalPartial_neReg2_0.mp hg
      exact ⟨u₁, u₂ ++ [x], a, hregs,
        by rw [huEq]; simp [List.append_assoc], hu₁,
        hu₂.snoc (Or.inl hlab.symm),
        by simp [ha₂, Ne.symm hne]⟩
    · obtain ⟨u₁, u₂, a, hreg, huEq, hu₁, hu₂, ha₂⟩ := hih
      rw [hreg] at hg hregs
      have hne : x.2 ≠ a := evalPartial_neReg2_0.mp hg
      exact ⟨u₁, u₂ ++ [x], a, hregs,
        by rw [huEq]; simp [List.append_assoc], hu₁,
        hu₂.snoc (Or.inr hlab.symm),
        by simp [ha₂, Ne.symm hne]⟩
    · obtain ⟨u₁, u₂, a, hreg, huEq, hu₁, hu₂, ha₂⟩ := hih
      rw [hreg] at hg hregs
      have hne : x.2 ≠ a := evalPartial_neReg2_0.mp hg
      exact ⟨u₁, u₂, [], a, x.2, hregs.trans (update_regPair_one a x.2),
        by rw [huEq, show x = (.blue, x.2) from Prod.ext hlab.symm rfl]; simp,
        hu₁, hu₂, fun _ h => by simp at h, hne.symm, ha₂, by simp, by simp⟩
    · obtain ⟨u₁, u₂, u₃, a, b, hreg, huEq, hu₁, hu₂, hu₃, hab, ha₂, ha₃, hb₃⟩ := hih
      rw [hreg] at hg hregs
      obtain ⟨hna, hnb⟩ := evalPartial_neBoth2.mp hg
      exact ⟨u₁, u₂, u₃ ++ [x], a, b, hregs,
        by rw [huEq]; simp [List.append_assoc], hu₁, hu₂,
        hu₃.snoc (Or.inl hlab.symm),
        hab, ha₂, by simp [ha₃, Ne.symm hna], by simp [hb₃, Ne.symm hnb]⟩
    · obtain ⟨u₁, u₂, u₃, a, b, hreg, huEq, hu₁, hu₂, hu₃, hab, ha₂, ha₃, hb₃⟩ := hih
      rw [hreg] at hg hregs
      obtain ⟨hna, hnb⟩ := evalPartial_neBoth2.mp hg
      exact ⟨u₁, u₂, u₃ ++ [x], a, b, hregs,
        by rw [huEq]; simp [List.append_assoc], hu₁, hu₂,
        hu₃.snoc (Or.inr hlab.symm),
        hab, ha₂, by simp [ha₃, Ne.symm hna], by simp [hb₃, Ne.symm hnb]⟩
    · obtain ⟨u₁, u₂, u₃, a, b, hreg, huEq, hu₁, hu₂, hu₃, hab, ha₂, ha₃, hb₃⟩ := hih
      rw [hreg] at hg hregs
      have hEq : x.2 = a := evalPartial_eqReg2_0.mp hg
      exact ⟨u₁, u₂, u₃, a, b, hregs,
        by rw [huEq, show x = (.q1, a) from Prod.ext hlab.symm hEq],
        hu₁, hu₂, hu₃, hab, ha₂, ha₃, hb₃⟩
    · obtain ⟨u₁, u₂, u₃, a, b, hreg, huEq, hu₁, hu₂, hu₃, hab, ha₂, ha₃, hb₃⟩ := hih
      rw [hreg] at hg hregs
      have hEq : x.2 = b := evalPartial_eqReg2_1.mp hg
      have hw : u ++ [x] = u₁ ++ [(.blue, a)] ++ u₂ ++ [(.blue, b)] ++ u₃ ++
          [(.q1, a), (.q2, b)] := by
        rw [huEq, show x = (.q2, b) from Prod.ext hlab.symm hEq]; simp
      exact ⟨⟨u₁, u₂, u₃, a, b, hw, hu₁, hu₂, hu₃, hab, ha₂, ha₃, hb₃⟩,
        _, a, b, hw, hregs⟩

theorem twoQueryBlueOrdNRA_language {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) :
    (twoQueryBlueOrdNRA M).language = twoQueryBlueOrdLang := by
  ext w
  rw [mem_language_singletons (twoQueryBlueOrdNRA M) .idle .done rfl rfl]
  constructor
  · rintro ⟨d, hr, hdone⟩
    have hinv := blueOrd_run_inv hr
    rw [hdone] at hinv
    exact hinv.1
  · rintro ⟨u₁, u₂, u₃, a, b, rfl, hu₁, hu₂, hu₃, hab, ha₂, ha₃, hb₃⟩
    have hrun_idle : ∀ {u : List (TQLabel × Atom)}, IsRBWord u →
        (twoQueryBlueOrdNRA M).Run (Config.init .idle) u (Config.init .idle) := by
      intro u hu
      induction u with
      | nil => exact .nil _
      | cons p u ih =>
        refine .cons ?_ (ih fun q hq => hu q (List.mem_cons_of_mem _ hq))
        rcases hu p List.mem_cons_self with h | h
        · exact ⟨⟨.idle, .red, .top, none, .idle⟩, by simp [twoQueryBlueOrdNRA],
            rfl, h.symm, rfl, QFFormula.evalPartial_top _ _, rfl⟩
        · exact ⟨⟨.idle, .blue, .top, none, .idle⟩, by simp [twoQueryBlueOrdNRA],
            rfl, h.symm, rfl, QFFormula.evalPartial_top _ _, rfl⟩
    have hrun_waitB : ∀ {u : List (TQLabel × Atom)}, IsRBWord u → a ∉ u.map Prod.snd →
        (twoQueryBlueOrdNRA M).Run ⟨.waitB, regPair a none⟩ u ⟨.waitB, regPair a none⟩ := by
      intro u hu ha
      induction u with
      | nil => exact .nil _
      | cons p u ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at ha
        have hg := (evalPartial_neReg2_0 (M := M) (Sig := Sig) (b := none)).mpr (Ne.symm ha.1)
        refine .cons ?_ (ih (fun q hq => hu q (List.mem_cons_of_mem _ hq)) ha.2)
        rcases hu p List.mem_cons_self with h | h
        · exact ⟨⟨.waitB, .red, neReg2 Sig 0, none, .waitB⟩, by simp [twoQueryBlueOrdNRA],
            rfl, h.symm, rfl, hg, rfl⟩
        · exact ⟨⟨.waitB, .blue, neReg2 Sig 0, none, .waitB⟩, by simp [twoQueryBlueOrdNRA],
            rfl, h.symm, rfl, hg, rfl⟩
    have hrun_both : ∀ {u : List (TQLabel × Atom)}, IsRBWord u →
        a ∉ u.map Prod.snd → b ∉ u.map Prod.snd →
        (twoQueryBlueOrdNRA M).Run ⟨.trackBoth, regPair a (some b)⟩ u
          ⟨.trackBoth, regPair a (some b)⟩ := by
      intro u hu ha hb
      induction u with
      | nil => exact .nil _
      | cons p u ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at ha hb
        have hg := (evalPartial_neBoth2 (M := M) (Sig := Sig)).mpr ⟨Ne.symm ha.1, Ne.symm hb.1⟩
        refine .cons ?_ (ih (fun q hq => hu q (List.mem_cons_of_mem _ hq)) ha.2 hb.2)
        rcases hu p List.mem_cons_self with h | h
        · exact ⟨⟨.trackBoth, .red, neBoth2 Sig, none, .trackBoth⟩,
            by simp [twoQueryBlueOrdNRA], rfl, h.symm, rfl, hg, rfl⟩
        · exact ⟨⟨.trackBoth, .blue, neBoth2 Sig, none, .trackBoth⟩,
            by simp [twoQueryBlueOrdNRA], rfl, h.symm, rfl, hg, rfl⟩
    refine ⟨⟨.done, regPair a (some b)⟩, ?_, rfl⟩
    have sA : (twoQueryBlueOrdNRA M).Step (Config.init .idle) (.blue, a)
        ⟨.waitB, regPair a none⟩ :=
      ⟨⟨.idle, .blue, .top, some 0, .waitB⟩, by simp [twoQueryBlueOrdNRA],
        rfl, rfl, rfl, QFFormula.evalPartial_top _ _, (update_regPair_zero a).symm⟩
    have sB : (twoQueryBlueOrdNRA M).Step ⟨.waitB, regPair a none⟩ (.blue, b)
        ⟨.trackBoth, regPair a (some b)⟩ :=
      ⟨⟨.waitB, .blue, neReg2 Sig 0, some 1, .trackBoth⟩, by simp [twoQueryBlueOrdNRA],
        rfl, rfl, rfl, evalPartial_neReg2_0.mpr hab.symm, (update_regPair_one a b).symm⟩
    have sQ1 : (twoQueryBlueOrdNRA M).Step ⟨.trackBoth, regPair a (some b)⟩ (.q1, a)
        ⟨.gotQ1, regPair a (some b)⟩ :=
      ⟨⟨.trackBoth, .q1, eqReg2 Sig 0, none, .gotQ1⟩, by simp [twoQueryBlueOrdNRA],
        rfl, rfl, rfl, evalPartial_eqReg2_0.mpr rfl, rfl⟩
    have sQ2 : (twoQueryBlueOrdNRA M).Step ⟨.gotQ1, regPair a (some b)⟩ (.q2, b)
        ⟨.done, regPair a (some b)⟩ :=
      ⟨⟨.gotQ1, .q2, eqReg2 Sig 1, none, .done⟩, by simp [twoQueryBlueOrdNRA],
        rfl, rfl, rfl, evalPartial_eqReg2_1.mpr rfl, rfl⟩
    simpa [List.append_assoc] using
      (hrun_idle hu₁).append (.cons sA ((hrun_waitB hu₂ ha₂).append
        (.cons sB ((hrun_both hu₃ ha₃ hb₃).append (.cons sQ1 (.cons sQ2 (.nil _)))))))

theorem isNRARecognizable_twoQueryBlueOrdLang {Sig : ℕ → Type*} {Atom : Type*}
    (M : RelStructure Sig Atom) : IsNRARecognizable M twoQueryBlueOrdLang := by
  have h := isNRARecognizable_of_finite (by decide : 0 < 2) (twoQueryBlueOrdNRA M)
  rwa [twoQueryBlueOrdNRA_language M] at h

-- At either storage state the input atom tells a store from a self-loop.
-- Undoing the second store clears only register 1.
private def blueOrdPrev {Atom : Type*} [inst : DecidableEq Atom] (x : Atom)
    (d : Config BlueOrdState Atom 2) : Config BlueOrdState Atom 2 :=
  match d.state with
  | .idle => Config.init .idle
  | .waitB => if d.regs 0 = some x then Config.init .idle else d
  | .trackBoth => if d.regs 1 = some x then ⟨.waitB, Function.update d.regs 1 none⟩ else d
  | .gotQ1 => ⟨.trackBoth, d.regs⟩
  | .done => ⟨.gotQ1, d.regs⟩

/-- **Unambiguity of `twoQueryBlueOrdNRA`.** Over every relational structure `M`, the
two-register automaton `twoQueryBlueOrdNRA M` is unambiguous: every data word has at most one
accepting run trace. -/
theorem twoQueryBlueOrdNRA_isUnambiguous {Sig : ℕ → Type*} {Atom : Type*}
    (M : RelStructure Sig Atom) : (twoQueryBlueOrdNRA M).IsUnambiguous := by
  classical
  refine isUnambiguous_of_predecessor .idle .done rfl rfl blueOrdPrev ?_ ?_
  · rintro u m p d hr ⟨t, ht, hsrc, _, hdst, hg, hregs⟩
    have hm := blueOrd_run_inv hr
    simp only [twoQueryBlueOrdNRA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← hsrc] at hm <;> unfold blueOrdPrev <;> rw [← hdst]
    · exact hm.2
    · exact hm.2
    · simpa [hregs, Config.update] using hm.2
    · exact prev_of_loop (hsrc.symm.trans hdst) hregs hg.2
    · exact prev_of_loop (hsrc.symm.trans hdst) hregs hg.2
    · obtain ⟨_, _, a, ha, _⟩ := hm
      simp only [hregs, Config.update, Function.update_self, ↓reduceIte]
      refine Config.ext hsrc.symm ?_
      rw [ha]
      funext i
      match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · exact prev_of_loop (hsrc.symm.trans hdst) hregs hg.2.2
    · exact prev_of_loop (hsrc.symm.trans hdst) hregs hg.2.2
    · exact Config.ext hsrc.symm hregs.symm
    · exact Config.ext hsrc.symm hregs.symm
  · intro w c d hc hd hc' hd'
    have h₁ := blueOrd_run_inv hc
    have h₂ := blueOrd_run_inv hd
    rw [hc'] at h₁
    rw [hd'] at h₂
    obtain ⟨_, u, a, b, hw, hregs⟩ := h₁
    obtain ⟨_, v, a', b', hw', hregs'⟩ := h₂
    obtain ⟨_, ha, hb⟩ := suffix_two_inj (hw.symm.trans hw')
    cases ha; cases hb
    exact Config.ext (hc'.trans hd'.symm) (hregs.trans hregs'.symm)

/-- Over every relational structure `M`, `twoQueryBlueOrdLang` is URA-recognizable over `M`
(`IsURARecognizable`). -/
theorem isURARecognizable_twoQueryBlueOrdLang {Sig : ℕ → Type*} {Atom : Type*}
    (M : RelStructure Sig Atom) : IsURARecognizable M twoQueryBlueOrdLang := by
  have h := isURARecognizable_of_finite (by decide : 0 < 2) (twoQueryBlueOrdNRA M)
    (twoQueryBlueOrdNRA_isUnambiguous M)
  rwa [twoQueryBlueOrdNRA_language M] at h

/-- **The reverse orientation has an unambiguous separator.** Over every relational structure
`M`, some language that is URA-recognizable over `M` (`IsURARecognizable`) contains
`twoQueryBlueOrdLang` and is disjoint from `twoQueryRedOrLang`. -/
theorem exists_ura_separator_twoQuery_reverse {Sig : ℕ → Type*} {Atom : Type*}
    (M : RelStructure Sig Atom) :
    ∃ L : Language (TQLabel × Atom),
      IsURARecognizable M L ∧
      (∀ w ∈ (twoQueryBlueOrdLang : Language (TQLabel × Atom)), w ∈ L) ∧
      (∀ w ∈ (twoQueryRedOrLang : Language (TQLabel × Atom)), w ∉ L) :=
  ⟨twoQueryBlueOrdLang, isURARecognizable_twoQueryBlueOrdLang M,
    fun _ hw => hw, fun _ hw hw' => disjoint_twoQueryLang hw hw'⟩

/-! #### Non-separability by any unambiguous register automaton without guessing -/

/-- Along any no-guessing run, every atom stored in the reached configuration occurred in the input
word. -/
private theorem atoms_subset_wordAtoms_of_reachable {Sig : ℕ → Type*} {Atom S Q : Type*}
    [DecidableEq Atom] {M : RelStructure Sig Atom} {r : ℕ}
    (A : RegisterAutomaton M S Q r) {w : List (S × Atom)} {c : Config Q Atom r}
    (hc : c ∈ A.reachable w) : c.atoms ⊆ wordAtoms w := by
  obtain ⟨q₀, -, hrun⟩ := hc
  have hgen : ∀ {c₀ c₁ : Config Q Atom r} {v : List (S × Atom)},
      A.Run c₀ v c₁ → c₁.atoms ⊆ c₀.atoms ∪ wordAtoms v := by
    intro c₀ c₁ v hr
    induction hr with
    | nil _ => exact Finset.subset_union_left
    | @cons c₀ cm c₁ p v hs _ ih =>
      obtain ⟨t, -, -, -, -, -, hregs⟩ := hs
      intro a ha
      rcases Finset.mem_union.mp (ih ha) with hcm | hv
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hcm
        rw [hregs] at hi
        cases hst : t.store with
        | none =>
          rw [hst] at hi
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
        | some j =>
          rw [hst] at hi
          by_cases hij : i = j
          · subst hij
            simp only [Config.update, Function.update_self, Option.mem_toFinset] at hi
            have hEq : p.2 = a := Option.some.inj (Option.mem_def.mp hi)
            subst hEq
            exact Finset.mem_union_right _ (by simp [wordAtoms])
          · simp only [Config.update, Function.update_of_ne hij] at hi
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
      · exact Finset.mem_union_right _ (by
          simp only [wordAtoms, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hv ⊢
          exact Or.inr hv)
  have h0 : (Config.init q₀ : Config Q Atom r).atoms = ∅ := by
    ext a; simp [Config.atoms, Config.init]
  simpa [h0] using hgen hrun

/-- Given a finite set `F` and two pairs of distinct elements `(a₁, a₂)` and `(b₁, b₂)` all outside
`F`, some permutation `π` fixes `F` pointwise and satisfies `π a₁ = b₁` and `π a₂ = b₂`. -/
private theorem exists_perm_fixing_map_pair {Atom : Type*}
    (F : Finset Atom) {a₁ a₂ b₁ b₂ : Atom}
    (ha₁ : a₁ ∉ F) (ha₂ : a₂ ∉ F) (hb₁ : b₁ ∉ F) (hb₂ : b₂ ∉ F)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ π : Equiv.Perm Atom, (∀ x ∈ F, π x = x) ∧ π a₁ = b₁ ∧ π a₂ = b₂ := by
  classical
  let π₁ : Equiv.Perm Atom := Equiv.swap a₁ b₁
  have hπ₁_fix : ∀ x ∈ F, π₁ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha₁ (h ▸ hx)) (fun h => hb₁ (h ▸ hx))
  have hπ₁_a₁ : π₁ a₁ = b₁ := Equiv.swap_apply_left a₁ b₁
  let a₂' := π₁ a₂
  have ha₂'_ne_b₁ : a₂' ≠ b₁ := by
    intro h
    have : π₁ a₂ = π₁ a₁ := h.trans hπ₁_a₁.symm
    exact ha (π₁.injective this).symm
  have ha₂'_not_F : a₂' ∉ F := by
    intro h
    have : π₁ (π₁ a₂) = π₁ a₂ := hπ₁_fix _ h
    rw [Equiv.swap_apply_self] at this
    exact ha₂ (this ▸ h)
  let π₂ : Equiv.Perm Atom := Equiv.swap a₂' b₂
  refine ⟨π₂ * π₁, fun x hx => ?_, ?_, ?_⟩
  · change π₂ (π₁ x) = x
    rw [hπ₁_fix x hx]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha₂'_not_F (h ▸ hx)) (fun h => hb₂ (h ▸ hx))
  · change π₂ (π₁ a₁) = b₁
    rw [hπ₁_a₁]
    exact Equiv.swap_apply_of_ne_of_ne ha₂'_ne_b₁.symm hb
  · change π₂ a₂' = b₂
    exact Equiv.swap_apply_left a₂' b₂

/-- Applying a permutation fixing `c.atoms` pointwise preserves membership in `U.configLang c`. -/
private theorem mem_configLang_of_perm_fix {Atom Q : Type*} [DecidableEq Atom] {r : ℕ}
    (U : RegisterAutomaton (eqStructure Atom) TQLabel Q r) (c : Config Q Atom r)
    (π : Equiv.Perm Atom) (hfix : ∀ x ∈ c.atoms, π x = x)
    {v : List (TQLabel × Atom)} (hv : v ∈ U.configLang c) :
    actWord π v ∈ U.configLang c := by
  have hsup := U.configLang_supported c (g := π) (fun {x} hx => hfix x (Finset.mem_coe.mp hx))
  have hmem : (⟨v⟩ : DataWord TQLabel Atom) ∈ DataWord.ofLang (U.configLang c) := hv
  have hsmul : π • (⟨v⟩ : DataWord TQLabel Atom) ∈ π • DataWord.ofLang (U.configLang c) :=
    Set.mem_smul_set.mpr ⟨⟨v⟩, hmem, rfl⟩
  rw [hsup] at hsmul
  exact hsmul

-- Split a suffix of the index list at a chosen occurrence, for either colour block.
private theorem split_finRange_drop {n : ℕ} (i : ℕ) (k : Fin n) (h : i ≤ k.val) :
    (List.finRange n).drop i = ((List.finRange n).drop i).take (k.val - i) ++ [k] ++
      (List.finRange n).drop (k.val + 1) := by
  have hk : k.val < (List.finRange n).length := by simp
  have heq := List.take_append_drop (k.val - i) ((List.finRange n).drop i)
  rw [List.drop_drop, Nat.add_sub_of_le h, List.drop_eq_getElem_cons hk,
    show (List.finRange n)[k.val]'hk = k from List.getElem_finRange hk] at heq
  simpa using heq.symm

private theorem notMem_finRange_drop {n i : ℕ} {k : Fin n} (h : k.val < i) :
    k ∉ (List.finRange n).drop i := by
  intro hk
  obtain ⟨j, _, hj⟩ := List.mem_iff_getElem.mp hk
  rw [List.getElem_drop, List.getElem_finRange] at hj
  have := congrArg Fin.val hj
  dsimp at this
  omega

-- In either orientation, each configuration can store at most r of the indexed atoms.
private theorem card_stored_pairs_le {Atom Q : Type*} [inst : DecidableEq Atom] {N r : ℕ}
    {x : Fin N → Atom} (hx : Function.Injective x) (c : Fin N → Config Q Atom r)
    (pair : Fin N → Fin N → Fin N × Fin N) :
    (Finset.univ.biUnion fun i =>
      (Finset.univ.filter fun j => x j ∈ (c i).atoms).image (pair i)).card ≤ N * r := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : Fin N, r := Finset.sum_le_sum fun i _ => by
      refine Finset.card_image_le.trans (le_trans ?_ (c i).card_atoms_le)
      exact Finset.card_le_card_of_injOn x (fun _ h => (Finset.mem_filter.mp h).2) hx.injOn
    _ = N * r := by simp

/-- **No unambiguous register automaton without guessing separates `twoQueryRedOrLang` from
`twoQueryBlueOrdLang` over infinite equality atoms.** -/
theorem not_exists_ura_separator_twoQuery {Atom : Type*} [Infinite Atom] :
    ¬ ∃ L : Language (TQLabel × Atom), IsURARecognizable (eqStructure Atom) L ∧
      (∀ w ∈ (twoQueryRedOrLang : Language (TQLabel × Atom)), w ∈ L) ∧
      (∀ w ∈ (twoQueryBlueOrdLang : Language (TQLabel × Atom)), w ∉ L) := by
  classical
  rintro ⟨_, ⟨r, _, Q, _, U, hURA, rfl⟩, hRed, hBlue⟩
  let N := 2 * r + 2
  obtain ⟨S_all, hScard⟩ := Infinite.exists_subset_card_eq Atom (2 * N + 1)
  let emb : Fin (2 * N + 1) ≃ S_all := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let x : Fin N → Atom := fun i => (emb ⟨i.1, by omega⟩).1
  let y : Fin N → Atom := fun k => (emb ⟨N + k.1, by omega⟩).1
  let z : Atom := (emb ⟨2 * N, by omega⟩).1
  have hinj_emb : Function.Injective (fun t : Fin (2 * N + 1) => (emb t).1) :=
    Subtype.val_injective.comp emb.injective
  have hx_inj : Function.Injective x := fun i j h =>
    Fin.ext (by simpa using congrArg Fin.val (hinj_emb h))
  have hy_inj : Function.Injective y := fun i j h =>
    Fin.ext (by have := congrArg Fin.val (hinj_emb h); dsimp at this; omega)
  have hx_ne_y : ∀ i k, x i ≠ y k := fun i k h => by
    have := congrArg Fin.val (hinj_emb h); dsimp at this; omega
  have hx_ne_z : ∀ i, x i ≠ z := fun i h => by
    have := congrArg Fin.val (hinj_emb h); dsimp at this; omega
  have hy_ne_z : ∀ k, y k ≠ z := fun k h => by
    have := congrArg Fin.val (hinj_emb h); dsimp at this; omega
  -- Construct `u = uRed ++ uBlue`
  let uRed : List (TQLabel × Atom) := (List.finRange N).map fun i => (.red, x i)
  let uBlue : List (TQLabel × Atom) := (List.finRange N).map fun k => (.blue, y k)
  let u : List (TQLabel × Atom) := uRed ++ uBlue
  have huRB : IsRBWord u := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h; exact Or.inl rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h; exact Or.inr rfl
  have hz_not_u : z ∉ wordAtoms u := by
    intro hz
    obtain ⟨p, hp, hzp⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h; exact hx_ne_z i hzp
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h; exact hy_ne_z k hzp
  -- Each `x i` has `RBLastIs u (x i) .red`.
  have hx_last : ∀ i : Fin N, RBLastIs u (x i) .red := by
    intro i
    have hsplit : List.finRange N =
        (List.finRange N).take i.1 ++ i :: (List.finRange N).drop (i.1 + 1) := by
      simpa using split_finRange_drop 0 i (Nat.zero_le _)
    refine ⟨((List.finRange N).take i.1).map (fun j => (.red, x j)),
      ((List.finRange N).drop (i.1 + 1)).map (fun j => (.red, x j)) ++ uBlue, ?_, ?_⟩
    · dsimp [u, uRed]
      conv_lhs => rw [hsplit]
      simp [List.map_append, List.append_assoc]
    · simp only [List.map_append, List.mem_append, List.map_map, not_or]
      constructor
      · exact (List.mem_map_of_injective hx_inj).not.mpr (notMem_finRange_drop (Nat.lt_succ_self _))
      · intro hmem
        obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hmem
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
        exact hx_ne_y i k (by simpa using hEq.symm)
  -- Whenever `k₁ < k₂`, `u ++ [(.q1, y k₁), (.q2, y k₂)] ∈ twoQueryBlueOrdLang`.
  have hy_blueOrd : ∀ {k₁ k₂ : Fin N}, k₁ < k₂ →
      u ++ [(.q1, y k₁), (.q2, y k₂)] ∈ (twoQueryBlueOrdLang : Language (TQLabel × Atom)) := by
    intro k₁ k₂ hlt
    have hk₁_lt : k₁.1 < k₂.1 := hlt
    let L := List.finRange N
    let seg1 := L.take k₁.1
    let seg2 := (L.drop (k₁.1 + 1)).take (k₂.1 - (k₁.1 + 1))
    let seg3 := L.drop (k₂.1 + 1)
    have hL_split : L = seg1 ++ [k₁] ++ seg2 ++ [k₂] ++ seg3 := by
      have hfirst : L = seg1 ++ [k₁] ++ L.drop (k₁.1 + 1) := by
        simpa [seg1, L] using split_finRange_drop 0 k₁ (Nat.zero_le _)
      have hsecond : L.drop (k₁.1 + 1) = seg2 ++ [k₂] ++ seg3 :=
        split_finRange_drop _ k₂ hk₁_lt
      rw [hsecond] at hfirst
      simpa only [List.append_assoc] using hfirst
    let fB : Fin N → TQLabel × Atom := fun k => (.blue, y k)
    refine ⟨uRed ++ seg1.map fB, seg2.map fB, seg3.map fB, y k₁, y k₂, ?_, ?_, ?_, ?_,
      fun h => (ne_of_lt hlt) (hy_inj h), ?_, ?_, ?_⟩
    · dsimp [u, uBlue, fB]
      conv_lhs => rw [show List.finRange N = L from rfl, hL_split]
      simp [List.map_append, List.append_assoc]
    · exact IsRBWord.append
        (fun p hp => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp; exact Or.inl rfl)
        (fun p hp => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp; exact Or.inr rfl)
    · intro p hp; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp; exact Or.inr rfl
    · intro p hp; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp; exact Or.inr rfl
    · rw [List.map_map]
      exact (List.mem_map_of_injective hy_inj).not.mpr fun h =>
        notMem_finRange_drop (Nat.lt_succ_self _) (List.mem_of_mem_take h)
    · rw [List.map_map]
      exact (List.mem_map_of_injective hy_inj).not.mpr (notMem_finRange_drop (by omega))
    · rw [List.map_map]
      exact (List.mem_map_of_injective hy_inj).not.mpr (notMem_finRange_drop (Nat.lt_succ_self _))
  -- Pick two ordered indices `k₁ < k₂` in `Fin N` with `y k₁, y k₂ ∉ F` when `F.card ≤ r`.
  have hexists_two_blue_outside : ∀ F : Finset Atom, F.card ≤ r →
      ∃ k₁ k₂ : Fin N, k₁ < k₂ ∧ y k₁ ∉ F ∧ y k₂ ∉ F := by
    intro F hF
    let good : Finset (Fin N) := Finset.univ.filter fun k => y k ∉ F
    let bad : Finset (Fin N) := Finset.univ.filter fun k => y k ∈ F
    have hbad_le : bad.card ≤ r := by
      refine le_trans ?_ hF
      exact Finset.card_le_card_of_injOn y (fun _ h => (Finset.mem_filter.mp h).2) hy_inj.injOn
    have hsum : bad.card + good.card = N := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (fun k => y k ∈ F)
      simpa [good, bad] using this
    have hgood : 2 ≤ good.card := by dsimp [N] at hsum; omega
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < good.card)
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact ⟨k₁, k₂, hlt, (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2⟩
    · exact absurd rfl hne
    · exact ⟨k₂, k₁, hgt, (Finset.mem_filter.mp hk₂).2, (Finset.mem_filter.mp hk₁).2⟩
  -- Step A: Configurations `c i ∈ U.reachable u` from `u ++ [(.q1, z), (.q2, x i)]`.
  have hex_c : ∀ i : Fin N, ∃ c ∈ U.reachable u,
      [(TQLabel.q1, z), (TQLabel.q2, x i)] ∈ U.configLang c := by
    intro i
    have hw_red : u ++ [(TQLabel.q1, z), (TQLabel.q2, x i)] ∈ (twoQueryRedOrLang : Language _) :=
      ⟨u, z, x i, rfl, huRB, Or.inr (hx_last i)⟩
    have hw_U : [(TQLabel.q1, z), (TQLabel.q2, x i)] ∈ U.language.leftQuotient u := hRed _ hw_red
    rw [U.leftQuotient_language u] at hw_U
    obtain ⟨c₀, hc₀, hmem₀⟩ := Set.mem_iUnion₂.mp hw_U
    exact ⟨c₀, hc₀, hmem₀⟩
  choose c hc_reach hc_lang using hex_c
  have hz_not_c : ∀ i, z ∉ (c i).atoms := fun i hz =>
    hz_not_u (atoms_subset_wordAtoms_of_reachable U (hc_reach i) hz)
  have hx_mem_c : ∀ i : Fin N, x i ∈ (c i).atoms := by
    intro i
    by_contra hxi
    obtain ⟨k₁, k₂, hlt, hy₁, hy₂⟩ := hexists_two_blue_outside (c i).atoms (c i).card_atoms_le
    obtain ⟨π, hπfix, hπz, hπx⟩ := exists_perm_fixing_map_pair (c i).atoms
      (hz_not_c i) hxi hy₁ hy₂ (hx_ne_z i).symm (fun h => (ne_of_lt hlt) (hy_inj h))
    have hact := mem_configLang_of_perm_fix U (c i) π hπfix (hc_lang i)
    have hact_eq : actWord π [(TQLabel.q1, z), (TQLabel.q2, x i)] =
        [(TQLabel.q1, y k₁), (TQLabel.q2, y k₂)] := by
      simp [actWord, actLetter, hπz, hπx]
    rw [hact_eq] at hact
    have hmemU : u ++ [(TQLabel.q1, y k₁), (TQLabel.q2, y k₂)] ∈ U.language := by
      change [(TQLabel.q1, y k₁), (TQLabel.q2, y k₂)] ∈ U.language.leftQuotient u
      rw [U.leftQuotient_language u]
      exact Set.mem_iUnion₂.mpr ⟨c i, hc_reach i, hact⟩
    exact hBlue _ (hy_blueOrd hlt) hmemU
  -- Step B: Configurations `d j ∈ U.reachable u` from `u ++ [(.q1, x j), (.q2, z)]`.
  have hex_d : ∀ j : Fin N, ∃ d ∈ U.reachable u,
      [(TQLabel.q1, x j), (TQLabel.q2, z)] ∈ U.configLang d := by
    intro j
    have hw_red : u ++ [(TQLabel.q1, x j), (TQLabel.q2, z)] ∈ (twoQueryRedOrLang : Language _) :=
      ⟨u, x j, z, rfl, huRB, Or.inl (hx_last j)⟩
    have hw_U : [(TQLabel.q1, x j), (TQLabel.q2, z)] ∈ U.language.leftQuotient u := hRed _ hw_red
    rw [U.leftQuotient_language u] at hw_U
    obtain ⟨d₀, hd₀, hmem₀⟩ := Set.mem_iUnion₂.mp hw_U
    exact ⟨d₀, hd₀, hmem₀⟩
  choose d hd_reach hd_lang using hex_d
  have hz_not_d : ∀ j, z ∉ (d j).atoms := fun j hz =>
    hz_not_u (atoms_subset_wordAtoms_of_reachable U (hd_reach j) hz)
  have hx_mem_d : ∀ j : Fin N, x j ∈ (d j).atoms := by
    intro j
    by_contra hxj
    obtain ⟨k₁, k₂, hlt, hy₁, hy₂⟩ := hexists_two_blue_outside (d j).atoms (d j).card_atoms_le
    obtain ⟨π, hπfix, hπx, hπz⟩ := exists_perm_fixing_map_pair (d j).atoms
      hxj (hz_not_d j) hy₁ hy₂ (hx_ne_z j) (fun h => (ne_of_lt hlt) (hy_inj h))
    have hact := mem_configLang_of_perm_fix U (d j) π hπfix (hd_lang j)
    have hact_eq : actWord π [(TQLabel.q1, x j), (TQLabel.q2, z)] =
        [(TQLabel.q1, y k₁), (TQLabel.q2, y k₂)] := by
      simp [actWord, actLetter, hπx, hπz]
    rw [hact_eq] at hact
    have hmemU : u ++ [(TQLabel.q1, y k₁), (TQLabel.q2, y k₂)] ∈ U.language := by
      change [(TQLabel.q1, y k₁), (TQLabel.q2, y k₂)] ∈ U.language.leftQuotient u
      rw [U.leftQuotient_language u]
      exact Set.mem_iUnion₂.mpr ⟨d j, hd_reach j, hact⟩
    exact hBlue _ (hy_blueOrd hlt) hmemU
  -- Step C: Pair counting on `Fin N × Fin N` (`N = 2 * r + 2`).
  let bad₁ : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun i =>
      (Finset.univ.filter fun j => x j ∈ (c i).atoms).image fun j => (i, j)
  let bad₂ : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun j =>
      (Finset.univ.filter fun i => x i ∈ (d j).atoms).image fun i => (i, j)
  have hbad₁_card : bad₁.card ≤ N * r := card_stored_pairs_le hx_inj c Prod.mk
  have hbad₂_card : bad₂.card ≤ N * r := card_stored_pairs_le hx_inj d (fun j i => (i, j))
  have hlt_univ : (bad₁ ∪ bad₂).card < (Finset.univ : Finset (Fin N × Fin N)).card := by
    calc (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le _ _
      _ ≤ N * r + N * r := Nat.add_le_add hbad₁_card hbad₂_card
      _ < N * N := by dsimp [N]; nlinarith
      _ = (Finset.univ : Finset (Fin N × Fin N)).card := by simp
  obtain ⟨⟨i, j⟩, -, hij_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  have hxj_not_ci : x j ∉ (c i).atoms := fun h =>
    hij_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, rfl⟩⟩))
  have hxi_not_dj : x i ∉ (d j).atoms := fun h =>
    hij_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩⟩))
  have hij_ne : i ≠ j := fun h => hxj_not_ci (h ▸ hx_mem_c i)
  -- Step D: Collide `c i` and `d j` on `[(.q1, x j), (.q2, x i)]`!
  let π₁ : Equiv.Perm Atom := Equiv.swap z (x j)
  have hπ₁_fix : ∀ a ∈ (c i).atoms, π₁ a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hz_not_c i (h ▸ ha)) (fun h => hxj_not_ci (h ▸ ha))
  have hmem₁ := mem_configLang_of_perm_fix U (c i) π₁ hπ₁_fix (hc_lang i)
  have hπ₁_xi : π₁ (x i) = x i :=
    Equiv.swap_apply_of_ne_of_ne (hx_ne_z i) (fun h => hij_ne (hx_inj h))
  have hact₁ : actWord π₁ [(TQLabel.q1, z), (TQLabel.q2, x i)] =
      [(TQLabel.q1, x j), (TQLabel.q2, x i)] := by
    simp [actWord, actLetter, π₁, Equiv.swap_apply_left, hπ₁_xi]
  rw [hact₁] at hmem₁
  let π₂ : Equiv.Perm Atom := Equiv.swap z (x i)
  have hπ₂_fix : ∀ a ∈ (d j).atoms, π₂ a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hz_not_d j (h ▸ ha)) (fun h => hxi_not_dj (h ▸ ha))
  have hmem₂ := mem_configLang_of_perm_fix U (d j) π₂ hπ₂_fix (hd_lang j)
  have hπ₂_xj : π₂ (x j) = x j :=
    Equiv.swap_apply_of_ne_of_ne (hx_ne_z j) (fun h => hij_ne (hx_inj h.symm))
  have hact₂ : actWord π₂ [(TQLabel.q1, x j), (TQLabel.q2, z)] =
      [(TQLabel.q1, x j), (TQLabel.q2, x i)] := by
    simp [actWord, actLetter, π₂, Equiv.swap_apply_left, hπ₂_xj]
  rw [hact₂] at hmem₂
  have hc_ne_d : c i ≠ d j := fun hEq => hxj_not_ci (hEq ▸ hx_mem_d j)
  exact Set.disjoint_left.mp
    (configLang_disjoint_of_isUnambiguous hURA (hc_reach i) (hd_reach j) hc_ne_d) hmem₁ hmem₂

/-- **The complement of `twoQueryBlueOrdLang` is not URA-recognizable.** Over equality atoms on
an infinite type `Atom`, the complement of `twoQueryBlueOrdLang` is not URA-recognizable over
`eqStructure Atom` (`IsURARecognizable`). -/
theorem not_isURARecognizable_compl_twoQueryBlueOrdLang {Atom : Type*} [Infinite Atom] :
    ¬ IsURARecognizable (eqStructure Atom)
        (twoQueryBlueOrdLang : Language (TQLabel × Atom))ᶜ := fun hcompl =>
  not_exists_ura_separator_twoQuery
    ⟨twoQueryBlueOrdLangᶜ, hcompl,
      fun _ hw => disjoint_twoQueryLang hw,
      fun _ hw hnot => hnot hw⟩

end DisjointURANonSeparation

/-- **Disjoint no-guessing NRA languages with no unambiguous separator.** Over equality atoms on
an infinite type `Atom`, there are languages `L₁` and `L₂` of words over
`DisjointURANonSeparation.TQLabel × Atom` such that `L₁` is recognized by a one-register
automaton without guessing (`IsOneNRARecognizable`), `L₂` is recognized by a register automaton
without guessing (`IsNRARecognizable`), no word of `L₁` lies in `L₂`, and no language that is
URA-recognizable over `eqStructure Atom` (`IsURARecognizable`: recognized by an unambiguous
register automaton without guessing with a positive number of registers and finitely many
control states) contains `L₁` and is disjoint from `L₂`. -/
theorem exists_disjoint_nra_not_ura_separable {Atom : Type*} [Infinite Atom] :
    ∃ L₁ L₂ : Language (DisjointURANonSeparation.TQLabel × Atom),
      IsOneNRARecognizable (eqStructure Atom) L₁ ∧
      IsNRARecognizable (eqStructure Atom) L₂ ∧
      (∀ w ∈ L₁, w ∉ L₂) ∧
      ¬ ∃ L : Language (DisjointURANonSeparation.TQLabel × Atom),
        IsURARecognizable (eqStructure Atom) L ∧
        (∀ w ∈ L₁, w ∈ L) ∧ (∀ w ∈ L₂, w ∉ L) :=
  ⟨DisjointURANonSeparation.twoQueryRedOrLang,
   DisjointURANonSeparation.twoQueryBlueOrdLang,
   DisjointURANonSeparation.isOneNRARecognizable_twoQueryRedOrLang _,
   DisjointURANonSeparation.isNRARecognizable_twoQueryBlueOrdLang _,
   fun _ hw => DisjointURANonSeparation.disjoint_twoQueryLang hw,
   DisjointURANonSeparation.not_exists_ura_separator_twoQuery⟩

end Cslib.Automata.Register
