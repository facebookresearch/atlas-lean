/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.TermEvaluationTime

import CSLibExt.Computability.Automata.Tree.Determinization

/-!
# Membership in the language of a deterministic tree automaton in linear time

This file proves that one program of the random-access machine `Cslib.Decidability.ramExecN`
decides, for every deterministic bottom-up finite tree automaton, given by the lists of its final
states and rules, and every ground term, whether the automaton accepts the term, in a number of
steps linear in the length of the input.

The program first stores the rules in a trie, which is indexed by the symbol of a rule and then by
its child states. Then it evaluates the term bottom-up with a stack of states: at an occurrence of a
symbol it follows the path of the symbol and the states of the children in the trie. Both parts take
a constant number of steps for each symbol and each child state.

## Main result

* `BottomUpTreeAutomaton.exists_ramAnswersWithin_mem_language_of_deterministic`: membership for
  deterministic automata is decided in linear time.

## References

* Hubert Comon, Max Dauchet, Rémi Gilleron, Florent Jacquemard, Denis Lugiez, Christof Löding,
  Sophie Tison and Marc Tommasi, *Tree Automata Techniques and Applications* (2008),
  Theorem 1.7.3 (uniform membership), <https://inria.hal.science/hal-03367725> (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

open Unification.FirstOrderTerms (Symbol)
open Cslib.Decidability
open Cslib.Decidability.RAMCmd

universe v

namespace DeterministicMembershipTime

/-! ## The table of rules as a trie

The rules are stored in a trie. Its root cells, from register `F` on, belong to the `k` symbols.
Every other cell belongs to a block of `w` registers; the blocks start at `E = F + k`, and the
cell number `c` of a block belongs to the path of the cell that points to the block, followed by
`c`. A child state `q` is written as `q + 1` on a path. The cell at the end of the path of a rule
holds its target `q` as `q + 1`. -/

section Trie

variable (F k w : ℕ)

/-- With `nb` blocks, where block `b` belongs to the path `π b`, register `a` is the cell of the
symbol number `f` and the path `ss`. -/
private def Cell (nb : ℕ) (π : ℕ → ℕ × List ℕ) (a f : ℕ) (ss : List ℕ) : Prop :=
  (f < k ∧ ss = [] ∧ a = F + f) ∨
    ∃ b < nb, ∃ c < w, f = (π b).1 ∧ ss = (π b).2 ++ [c] ∧ a = F + k + b * w + c

variable {F k w}

private theorem block_lt {b nb c : ℕ} (hb : b < nb) (hc : c < w) : b * w + c < nb * w := by
  have : (b + 1) * w ≤ nb * w := Nat.mul_le_mul_right _ hb
  rw [Nat.succ_mul] at this
  omega

private theorem Cell.bounds {nb : ℕ} {π : ℕ → ℕ × List ℕ} {a f : ℕ} {ss : List ℕ}
    (h : Cell F k w nb π a f ss) : F ≤ a ∧ a < F + k + nb * w := by
  rcases h with ⟨hf, _, rfl⟩ | ⟨b, hb, c, hc, _, _, rfl⟩
  · omega
  · have := block_lt hb hc
    omega

private theorem Cell.path_eq {nb : ℕ} {π : ℕ → ℕ × List ℕ} {a f f' : ℕ} {ss ss' : List ℕ}
    (h : Cell F k w nb π a f ss) (h' : Cell F k w nb π a f' ss') : f = f' ∧ ss = ss' := by
  rcases h with ⟨hf, rfl, rfl⟩ | ⟨b, hb, c, hc, rfl, rfl, rfl⟩ <;>
    rcases h' with ⟨hf', rfl, h⟩ | ⟨b', hb', c', hc', rfl, rfl, h⟩
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · have hbb : b = b' := by
      rcases Nat.lt_trichotomy b b' with h' | h' | h'
      · have := block_lt h' hc
        omega
      · exact h'
      · have := block_lt h' hc'
        omega
    subst hbb
    obtain rfl : c = c' := by omega
    exact ⟨rfl, rfl⟩

private theorem Cell.addr_eq {nb : ℕ} {π : ℕ → ℕ × List ℕ} {a a' f : ℕ} {ss : List ℕ}
    (hinj : ∀ b < nb, ∀ b' < nb, π b = π b' → b = b')
    (h : Cell F k w nb π a f ss) (h' : Cell F k w nb π a' f ss) : a = a' := by
  rcases h with ⟨hf, rfl, rfl⟩ | ⟨b, hb, c, hc, rfl, rfl, rfl⟩ <;>
    rcases h' with ⟨hf', h, rfl⟩ | ⟨b', hb', c', hc', hfst, h, rfl⟩
  · rfl
  · simp at h
  · simp at h
  · obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    obtain rfl := hinj b hb b' hb' (Prod.ext hfst h₁)
    obtain rfl : c = c' := by simpa using h₂
    rfl

variable (F k w)

/-- The trie in the registers `M` for the first `J` rules, where rule `j` has the symbol `sy j`,
the path `pa j` and the target `tg j`, and `ar f` is the arity of the symbol `f`. -/
private structure Trie (ar sy tg : ℕ → ℕ) (pa : ℕ → List ℕ) (M : ℕ → ℕ) (J nb : ℕ)
    (π : ℕ → ℕ × List ℕ) : Prop where
  inj : ∀ b < nb, ∀ b' < nb, π b = π b' → b = b'
  ptr : ∀ b < nb, (π b).2.length < ar (π b).1 ∧
    ∃ a, Cell F k w nb π a (π b).1 (π b).2 ∧ M a = F + k + b * w
  inner : ∀ a f ss, Cell F k w nb π a f ss → ss.length < ar f →
    M a = 0 ∨ ∃ b < nb, π b = (f, ss) ∧ M a = F + k + b * w
  leaf : ∀ a f ss, Cell F k w nb π a f ss → ss.length = ar f →
    (M a = 0 ∧ ∀ j < J, sy j = f → pa j ≠ ss) ∨ ∃ j < J, sy j = f ∧ pa j = ss ∧ M a = tg j + 1
  stored : ∀ j < J, ∀ i < ar (sy j), ∃ a, Cell F k w nb π a (sy j) ((pa j).take i) ∧ M a ≠ 0
  zero : ∀ x, F + k + nb * w ≤ x → M x = 0

variable {F k w} {ar sy tg : ℕ → ℕ} {pa : ℕ → List ℕ} {M M' : ℕ → ℕ} {J nb : ℕ}
  {π : ℕ → ℕ × List ℕ}

/-- Only the registers from `F` on matter. -/
private theorem Trie.congr (T : Trie F k w ar sy tg pa M J nb π) (h : ∀ x, F ≤ x → M' x = M x) :
    Trie F k w ar sy tg pa M' J nb π := by
  refine ⟨T.inj, fun b hb ↦ ?_, fun a f ss ha hlen ↦ ?_, fun a f ss ha hlen ↦ ?_,
    fun j hj i hi ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hlen, a, ha, hMa⟩ := T.ptr b hb
    exact ⟨hlen, a, ha, (h a ha.bounds.1).trans hMa⟩
  · rw [h a ha.bounds.1]
    exact T.inner a f ss ha hlen
  · rw [h a ha.bounds.1]
    exact T.leaf a f ss ha hlen
  · obtain ⟨a, ha, h₀⟩ := T.stored j hj i hi
    exact ⟨a, ha, by rwa [h a ha.bounds.1]⟩
  · rw [h x (by omega), T.zero x hx]

/-- Following the pointer in an inner cell leads to the cell of the longer path. -/
private theorem Trie.child (T : Trie F k w ar sy tg pa M J nb π) {a f c : ℕ} {ss : List ℕ}
    (h : Cell F k w nb π a f ss) (hss : ss.length < ar f) (ha : M a ≠ 0) (hc : c < w) :
    Cell F k w nb π (M a + c) f (ss ++ [c]) := by
  rcases T.inner a f ss h hss with h₀ | ⟨b, hb, hπ, hM⟩
  · exact absurd h₀ ha
  · exact Or.inr ⟨b, hb, c, hc, by rw [hπ], by rw [hπ], by rw [hM]⟩

private theorem cell_succ {f₀ : ℕ} {ss₀ : List ℕ} {a f : ℕ} {ss : List ℕ} :
    Cell F k w (nb + 1) (Function.update π nb (f₀, ss₀)) a f ss ↔
      Cell F k w nb π a f ss ∨ ∃ c < w, f = f₀ ∧ ss = ss₀ ++ [c] ∧ a = F + k + nb * w + c := by
  constructor
  · rintro (h | ⟨b, hb, c, hc, hf, hs, ha⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
      · rw [Function.update_of_ne hb.ne] at hf hs
        exact Or.inl (Or.inr ⟨b, hb, c, hc, hf, hs, ha⟩)
      · rw [Function.update_self] at hf hs
        exact Or.inr ⟨c, hc, hf, hs, ha⟩
  · rintro ((h | ⟨b, hb, c, hc, hf, hs, ha⟩) | ⟨c, hc, hf, hs, ha⟩)
    · exact Or.inl h
    · refine Or.inr ⟨b, by omega, c, hc, ?_, ?_, ha⟩ <;> rwa [Function.update_of_ne hb.ne]
    · refine Or.inr ⟨nb, by omega, c, hc, ?_, ?_, ha⟩ <;> rwa [Function.update_self]

/-- A new block can be attached to an inner cell that holds `0`. -/
private theorem Trie.attach (T : Trie F k w ar sy tg pa M J nb π) (hF : 0 < F)
    {v f : ℕ} {ss : List ℕ}
    (h : Cell F k w nb π v f ss) (hss : ss.length < ar f) (hv : M v = 0)
    (hv' : M' v = F + k + nb * w) (hM : ∀ x, F ≤ x → x ≠ v → M' x = M x) :
    Trie F k w ar sy tg pa M' J (nb + 1) (Function.update π nb (f, ss)) := by
  have hcell := h.bounds
  have hne : ∀ a, M a ≠ 0 → a ≠ v := fun a ha hav ↦ ha (hav ▸ hv)
  have hsame : ∀ a f' ss', Cell F k w nb π a f' ss' → M a ≠ 0 → M' a = M a :=
    fun a f' ss' ha h₀ ↦ hM a ha.bounds.1 (hne a h₀)
  have hnew : ∀ b < nb, π b ≠ (f, ss) := fun b hb hπ ↦ by
    obtain ⟨_, a, ha, hMa⟩ := T.ptr b hb
    rw [hπ] at ha
    exact hne a (by omega) (ha.addr_eq T.inj h)
  have hfresh : ∀ c < w, M' (F + k + nb * w + c) = 0 := fun c _ ↦ by
    rw [hM _ (by omega) (by omega), T.zero _ (by omega)]
  refine ⟨fun b hb b' hb' hπ ↦ ?_, fun b hb ↦ ?_, fun a f' ss' ha hlen ↦ ?_,
    fun a f' ss' ha hlen ↦ ?_, fun j hj i hi ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
    · rw [Function.update_of_ne hb.ne, Function.update_of_ne hb'.ne] at hπ
      exact T.inj b hb b' hb' hπ
    · rw [Function.update_of_ne hb.ne, Function.update_self] at hπ
      exact absurd hπ (hnew b hb)
    · rw [Function.update_of_ne hb'.ne, Function.update_self] at hπ
      exact absurd hπ.symm (hnew b' hb')
    · rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [Function.update_of_ne hb.ne]
      obtain ⟨hlen, a, ha, hMa⟩ := T.ptr b hb
      exact ⟨hlen, a, cell_succ.mpr (Or.inl ha), (hsame a _ _ ha (by omega)).trans hMa⟩
    · rw [Function.update_self]
      exact ⟨hss, v, cell_succ.mpr (Or.inl h), hv'⟩
  · rcases cell_succ.mp ha with ha | ⟨c, hc, _, _, rfl⟩
    · rcases eq_or_ne a v with rfl | hav
      · obtain ⟨rfl, rfl⟩ := ha.path_eq h
        exact Or.inr ⟨nb, by omega, by rw [Function.update_self], hv'⟩
      · rw [hM a ha.bounds.1 hav]
        rcases T.inner a f' ss' ha hlen with h₀ | ⟨b, hb, hπ, hMa⟩
        · exact Or.inl h₀
        · exact Or.inr ⟨b, by omega, by rwa [Function.update_of_ne hb.ne], hMa⟩
    · exact Or.inl (hfresh c hc)
  · rcases cell_succ.mp ha with ha | ⟨c, hc, rfl, rfl, rfl⟩
    · rcases eq_or_ne a v with rfl | hav
      · obtain ⟨rfl, rfl⟩ := ha.path_eq h
        omega
      · rw [hM a ha.bounds.1 hav]
        exact T.leaf a f' ss' ha hlen
    · refine Or.inl ⟨hfresh c hc, fun j hj hsy hpath ↦ ?_⟩
      obtain ⟨a, ha, h₀⟩ := T.stored j hj ss.length (hsy ▸ hss)
      rw [hpath, List.take_left, hsy] at ha
      exact hne a h₀ (ha.addr_eq T.inj h)
  · obtain ⟨a, ha, h₀⟩ := T.stored j hj i hi
    exact ⟨a, cell_succ.mpr (Or.inl ha), by rwa [hsame a _ _ ha h₀]⟩
  · rw [Nat.succ_mul] at hx
    rw [hM x (by omega) (by omega), T.zero x (by omega)]

/-- Writing the target into the last cell of the path of the next rule stores this rule. -/
private theorem Trie.store (T : Trie F k w ar sy tg pa M J nb π)
    (hpa : (pa J).length = ar (sy J)) {v : ℕ} (h : Cell F k w nb π v (sy J) (pa J))
    (hpre : ∀ i < ar (sy J), ∃ a, Cell F k w nb π a (sy J) ((pa J).take i) ∧ M a ≠ 0)
    (hv : M' v = tg J + 1) (hM : ∀ x, F ≤ x → x ≠ v → M' x = M x) :
    Trie F k w ar sy tg pa M' (J + 1) nb π := by
  have hcell := h.bounds
  have hsame : ∀ a f ss, Cell F k w nb π a f ss → ss.length < ar f → M' a = M a :=
    fun a f ss ha hlen ↦ hM a ha.bounds.1 fun hav ↦ by
      obtain ⟨rfl, rfl⟩ := (hav ▸ ha).path_eq h
      omega
  refine ⟨T.inj, fun b hb ↦ ?_, fun a f ss ha hlen ↦ ?_, fun a f ss ha hlen ↦ ?_,
    fun j hj i hi ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hlen, a, ha, hMa⟩ := T.ptr b hb
    exact ⟨hlen, a, ha, (hsame a _ _ ha hlen).trans hMa⟩
  · rw [hsame a f ss ha hlen]
    exact T.inner a f ss ha hlen
  · rcases eq_or_ne a v with rfl | hav
    · obtain ⟨rfl, rfl⟩ := ha.path_eq h
      exact Or.inr ⟨J, by omega, rfl, rfl, hv⟩
    · rw [hM a ha.bounds.1 hav]
      rcases T.leaf a f ss ha hlen with ⟨h₀, hno⟩ | ⟨j, hj, h'⟩
      · refine Or.inl ⟨h₀, fun j hj hsy hpath ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hno j hj hsy hpath
        · rw [← hsy, ← hpath] at ha
          exact hav (ha.addr_eq T.inj h)
      · exact Or.inr ⟨j, by omega, h'⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨a, ha, h₀⟩ := T.stored j hj i hi
      refine ⟨a, ha, ?_⟩
      rwa [hsame a _ _ ha (by rw [List.length_take]; omega)]
    · obtain ⟨a, ha, h₀⟩ := hpre i hi
      refine ⟨a, ha, ?_⟩
      rwa [hsame a _ _ ha (by rw [List.length_take]; omega)]
  · rw [hM x (by omega) (by omega), T.zero x hx]

end Trie

/-! ## The program

Registers: `0` start of the input; `1` a pointer into the input; `2` a counter; `3` the first free
register of the stack; `4` the length `w` of a block; `5` the first free block; `6` the first root
cell `F`; `7` the current cell; `8` the number of child states left; `9` a pointer to the next child
state; `10`, `13`, `14` temporary values; `11` a register that always points to a cell holding `0`;
`15` the answer. The stack holds `q + 1` for a term that reaches the state `q`, and `0` for a term
that reaches no state. -/

/-- Reads the next rule and goes to the root cell of its symbol. -/
private def initInsert : RAMCmd := block
  [set (.dir 7) (.dir 6) [(true, .ind 1)], set (.dir 9) (.dir 1) [(true, .imm 1)],
    set (.dir 8) (.ind 9) [], set (.dir 10) (.dir 9) [(true, .imm 1)], set (.dir 10) (.ind 10) [],
    set (.dir 9) (.dir 9) [(true, .imm 2)]]

/-- Attaches a new block to the current cell if it holds `0`, and goes to the cell for the next
child state in the block. -/
private def insertChild : RAMCmd := block
  [ifz (.ind 7) (block [set (.ind 7) (.dir 5) [], set (.dir 5) (.dir 5) [(true, .dir 4)]]) skip,
    set (.dir 7) (.ind 7) [(true, .ind 9), (true, .imm 1)],
    set (.dir 9) (.dir 9) [(true, .imm 1)], set (.dir 8) (.dir 8) [(false, .imm 1)]]

/-- Writes the target into the current cell and goes to the next rule. -/
private def finishInsert : RAMCmd := block
  [set (.ind 7) (.dir 10) [(true, .imm 1)], set (.dir 1) (.dir 9) [],
    set (.dir 2) (.dir 2) [(false, .imm 1)]]

/-- Stores one rule in the trie. -/
private def insertRule : RAMCmd := seq initInsert (seq (.loop (.dir 8) insertChild) finishInsert)

/-- Reads the last unread occurrence of a symbol, and goes to the root cell of the symbol. -/
private def initNode : RAMCmd := block
  [set (.dir 9) (.dir 1) [(false, .imm 1)], set (.dir 8) (.ind 9) [],
    set (.dir 1) (.dir 1) [(false, .imm 2)], set (.dir 7) (.dir 6) [(true, .ind 1)],
    set (.dir 2) (.dir 2) [(false, .imm 2)]]

/-- Takes the value of the next child from the stack and follows the pointer in the current cell;
if this cell holds `0`, goes to the cell that always holds `0`. -/
private def followChild : RAMCmd := block
  [set (.dir 3) (.dir 3) [(false, .imm 1)],
    ifz (.ind 7) (set (.dir 7) (.dir 11) []) (set (.dir 7) (.ind 7) [(true, .ind 3)]),
    set (.dir 8) (.dir 8) [(false, .imm 1)]]

/-- Puts the value in the current cell on the stack. -/
private def finishNode : RAMCmd := block
  [set (.ind 3) (.ind 7) [], set (.dir 3) (.dir 3) [(true, .imm 1)]]

/-- Treats one occurrence of a symbol. -/
private def evalNode : RAMCmd := seq initNode (seq (.loop (.dir 8) followChild) finishNode)

/-- Reads the sizes, goes to the first rule and sets up the empty trie after the input and the
stack. -/
private def initRules : RAMCmd := block
  [set (.dir 4) (.dir 0) [(true, .imm 1)], set (.dir 4) (.ind 4) [(true, .imm 1)],
    set (.dir 6) (.dir 0) [(true, .dir 0), (true, .dir 0), (false, .imm 33)],
    set (.dir 5) (.dir 6) [(true, .ind 0)], set (.dir 1) (.dir 0) [(true, .imm 2)],
    set (.dir 2) (.ind 1) [], set (.dir 1) (.dir 1) [(true, .dir 2), (true, .imm 1)],
    set (.dir 2) (.ind 1) [], set (.dir 1) (.dir 1) [(true, .imm 1)]]

/-- Goes from the start of the term to its end, and sets up an empty stack after the input. -/
private def initTerm : RAMCmd := block
  [set (.dir 3) (.dir 0) [(true, .dir 0), (false, .imm 17)],
    set (.dir 2) (.dir 3) [(false, .dir 1)], set (.dir 1) (.dir 3) [],
    set (.dir 11) (.dir 6) [(false, .imm 1)]]

/-- Changes the answer to `1` if the term reaches the next final state, and goes to the next. -/
private def checkFinal : RAMCmd := block
  [set (.dir 10) (.ind 1) [(true, .imm 1)], set (.dir 14) (.dir 10) [(false, .dir 13)],
    set (.dir 10) (.dir 13) [(false, .dir 10)], set (.dir 14) (.dir 14) [(true, .dir 10)],
    ifz (.dir 14) (set (.dir 15) (.imm 1) []) skip, set (.dir 1) (.dir 1) [(true, .imm 1)],
    set (.dir 2) (.dir 2) [(false, .imm 1)]]

/-- The program without the first part that moves the input. -/
private def decideMembership : RAMCmd :=
  seq initRules (seq (.loop (.dir 2) insertRule) (seq initTerm (seq (.loop (.dir 2) evalNode)
    (seq initFinals (.loop (.dir 2) checkFinal)))))

private theorem eval_insertChild {s : ℕ → ℕ} {v fr b c y : ℕ} (h₇ : s 7 = v) (h₅ : s 5 = fr)
    (h₄ : s 4 = b) (h₉ : s 9 = c) (hy : s c = y) (hv : 16 < v) (hc : 16 < c) (hcv : c ≠ v) :
    insertChild.eval s 7 = (if s v = 0 then fr else s v) + y + 1 ∧ insertChild.eval s 9 = c + 1 ∧
      insertChild.eval s 8 = s 8 - 1 ∧ insertChild.eval s 5 = (if s v = 0 then fr + b else fr) ∧
      ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 →
        insertChild.eval s x = if s v = 0 ∧ x = v then fr else s x := by
  have hne : ∀ d ≤ 16, ¬ v = d := by omega
  have hne' : ∀ d ≤ 16, ¬ d = v := by omega
  have hne₁ : ∀ d ≤ 16, ¬ c = d := by omega
  have hw : ∀ x, insertChild.eval s x = if x = 8 then s 8 - 1 else if x = 9 then c + 1 else
      if x = 7 then (if s v = 0 then fr else s v) + y + 1 else
        if x = 5 then (if s v = 0 then fr + b else fr) else
          if s v = 0 ∧ x = v then fr else s x := by
    intro x
    by_cases h₀ : s v = 0
    · simp [insertChild, block, eval, dest, res, bump, Function.update_apply, h₇, h₅, h₄, h₉, hy,
        hne, hne', hne₁, hcv, h₀]
    · simp [insertChild, block, eval, dest, res, bump, Function.update_apply, h₇, h₉, hy, h₀]
      split_ifs <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
  iterate 4 simp [hw]
  simp [hw, h₁, h₂, h₃, h₄]

/-- The loop that follows the path of a rule in the trie and attaches the missing blocks. -/
private theorem spec_insertChildren {F k w : ℕ} {ar sy tg : ℕ → ℕ} {pa : ℕ → List ℕ}
    {ch : ℕ → ℕ} {J nb n c₀ : ℕ} {π : ℕ → ℕ × List ℕ} {s : ℕ → ℕ}
    (T : Trie F k w ar sy tg pa s J nb π) (hF : c₀ + n ≤ F) (hc₀ : 16 < c₀)
    (hsy : sy J < k) (har : ar (sy J) = n) (hpa : pa J = (List.range n).map fun i ↦ ch i + 1)
    (hch : ∀ i < n, s (c₀ + i) = ch i) (hchw : ∀ i < n, ch i + 1 < w) (h₄ : s 4 = w)
    (h₅ : s 5 = F + k + nb * w) (h₇ : s 7 = F + sy J) (h₈ : s 8 = n) (h₉ : s 9 = c₀) :
    Spec (.loop (.dir 8) insertChild) s ((insertChild.size + 3) * n + 2) fun t ↦
      ∃ nb' π', Trie F k w ar sy tg pa t J nb' π' ∧ Cell F k w nb' π' (t 7) (sy J) (pa J) ∧
        (∀ i < n, ∃ a, Cell F k w nb' π' a (sy J) ((pa J).take i) ∧ t a ≠ 0) ∧
          t 9 = c₀ + n ∧ t 5 = F + k + nb' * w ∧
            ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x < F → t x = s x := by
  have hlen : (pa J).length = n := by simp [hpa]
  refine (Spec.loop (fun l t ↦ ∃ i ≤ n, l = n - i ∧ t 9 = c₀ + i ∧ t 8 = n - i ∧ t 4 = w ∧
    ∃ nb' π', Trie F k w ar sy tg pa t J nb' π' ∧
      Cell F k w nb' π' (t 7) (sy J) ((pa J).take i) ∧
        (∀ i' < i, ∃ a, Cell F k w nb' π' a (sy J) ((pa J).take i') ∧ t a ≠ 0) ∧
          t 5 = F + k + nb' * w ∧ ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x < F → t x = s x) ?_
    ⟨0, Nat.zero_le _, rfl, h₉, h₈, h₄, nb, π, T, Or.inl ⟨hsy, by simp, h₇⟩,
      fun i' hi' ↦ absurd hi' (Nat.not_lt_zero _), h₅, fun _ _ _ _ _ _ ↦ rfl⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, t₉, t₈, t₄, nb', π', T', hcell, hpre, t₅, ht⟩ hne
    have hne : t 8 ≠ 0 := hne
    have hin : i < n := by omega
    have hbound := hcell.bounds
    have hy : t (c₀ + i) = ch i := by
      rw [ht _ (by omega) (by omega) (by omega) (by omega) (by omega), hch i hin]
    have hss : ((pa J).take i).length < ar (sy J) := by
      rw [List.length_take, hlen, har]
      omega
    have htake : (pa J).take (i + 1) = (pa J).take i ++ [ch i + 1] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      simp [hpa]
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₇, e₉, e₈, e₅, e⟩ := eval_insertChild (s := t) rfl t₅ t₄ t₉ hy (by omega) (by omega)
      (by omega)
    generalize insertChild.eval t = t' at *
    refine ⟨n - (i + 1), by omega, i + 1, by omega, rfl, by omega, by omega, ?_, ?_⟩
    · rw [e 4 (by simp) (by simp) (by simp) (by simp), ite_eq_right (by omega), t₄]
    by_cases hv : t (t 7) = 0
    · rw [ite_eq_left hv] at e₇ e₅
      have hv' : t' (t 7) = F + k + nb' * w := by
        rw [e _ (by omega) (by omega) (by omega) (by omega), ite_eq_left ⟨hv, rfl⟩]
      have hsame : ∀ x, F ≤ x → x ≠ t 7 → t' x = t x := fun x hx hxv ↦ by
        rw [e x (by omega) (by omega) (by omega) (by omega), ite_eq_right fun h ↦ hxv h.2]
      have T'' := T'.attach (by omega) hcell hss hv hv' hsame
      have hcell' := cell_succ (f₀ := sy J) (ss₀ := (pa J).take i) |>.mpr (Or.inl hcell)
      refine ⟨nb' + 1, _, T'', ?_, fun i' hi' ↦ ?_, ?_, fun x h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
      · rw [htake, e₇, ← hv', add_assoc]
        exact T''.child hcell' hss (by omega) (hchw i hin)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · obtain ⟨a, ha, h₀⟩ := hpre i' hi'
          exact ⟨a, cell_succ.mpr (Or.inl ha), by
            rwa [hsame a ha.bounds.1 fun h ↦ h₀ (h ▸ hv)]⟩
        · exact ⟨t 7, hcell', by omega⟩
      · rw [e₅, Nat.succ_mul]
        omega
      · rw [e x h₁ h₂ h₃ h₄, ite_eq_right (by omega)]
        exact ht x h₁ h₂ h₃ h₄ h₅
    · rw [ite_eq_right hv] at e₇ e₅
      have hsame : ∀ x, F ≤ x → t' x = t x := fun x hx ↦ by
        rw [e x (by omega) (by omega) (by omega) (by omega), ite_eq_right fun h ↦ hv h.1]
      refine ⟨nb', π', T'.congr hsame, ?_, fun i' hi' ↦ ?_, e₅, fun x h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
      · rw [htake, e₇, add_assoc]
        exact T'.child hcell hss hv (hchw i hin)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · obtain ⟨a, ha, h₀⟩ := hpre i' hi'
          exact ⟨a, ha, by rwa [hsame a ha.bounds.1]⟩
        · exact ⟨t 7, hcell, by rwa [hsame _ (by omega)]⟩
      · rw [e x h₁ h₂ h₃ h₄, ite_eq_right fun h ↦ hv h.1]
        exact ht x h₁ h₂ h₃ h₄ h₅
  · rintro t ⟨_, _, ⟨i, hi, _, t₉, t₈, t₄, nb', π', T', hcell, hpre, t₅, ht⟩, hz⟩
    have hz : t 8 = 0 := hz
    obtain rfl : i = n := by omega
    rw [List.take_of_length_le (by omega)] at hcell
    exact ⟨nb', π', T', hcell, hpre, t₉, t₅, ht⟩

private theorem eval_initInsert {s : ℕ → ℕ} {a : ℕ} (h : s 1 = a) (ha : 16 < a) :
    initInsert.eval s 7 = s 6 + s a ∧ initInsert.eval s 8 = s (a + 1) ∧
      initInsert.eval s 10 = s (a + 2) ∧ initInsert.eval s 9 = a + 3 ∧
      ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → initInsert.eval s x = s x := by
  have hne : ∀ c ≤ 16, ¬ a = c := by omega
  have hv : ∀ x, initInsert.eval s x = if x = 9 then a + 3 else if x = 10 then s (a + 1 + 1) else
      if x = 8 then s (a + 1) else if x = 7 then s 6 + s a else s x := by
    intro x
    simp [initInsert, block, eval, dest, res, bump, Function.update_apply, h, hne]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
  iterate 4 simp [hv]
  simp [hv, h₁, h₂, h₃, h₄]

private theorem eval_finishInsert {s : ℕ → ℕ} (h : 16 < s 7) :
    finishInsert.eval s 1 = s 9 ∧ finishInsert.eval s 2 = s 2 - 1 ∧
      ∀ x, x ≠ 1 → x ≠ 2 → finishInsert.eval s x = if x = s 7 then s 10 + 1 else s x := by
  have hne : ∀ c ≤ 16, ¬ c = s 7 := by omega
  have hv : ∀ x, finishInsert.eval s x = if x = 2 then s 2 - 1 else if x = 1 then s 9 else
      if x = s 7 then s 10 + 1 else s x := by
    intro x
    simp [finishInsert, block, eval, dest, res, bump, Function.update_apply, hne]
  refine ⟨?_, ?_, fun x h₁ h₂ ↦ ?_⟩
  · simp [hv]
  · simp [hv]
  · simp [hv, h₁, h₂]

/-- The loop that stores all rules in the trie. -/
private theorem spec_insertRules {F k w N : ℕ} {ar sy tg n ad : ℕ → ℕ} {pa : ℕ → List ℕ}
    {ch : ℕ → ℕ → ℕ} {s : ℕ → ℕ} (hnext : ∀ j < N, ad (j + 1) = ad j + n j + 3)
    (hstart : ∀ j ≤ N, 16 < ad j ∧ ad j ≤ ad N) (hstop : ad N ≤ F) (hsy : ∀ j < N, sy j < k)
    (har : ∀ j < N, ar (sy j) = n j)
    (hpa : ∀ j < N, pa j = (List.range (n j)).map fun i ↦ ch j i + 1)
    (hs₀ : ∀ j < N, s (ad j) = sy j) (hs₁ : ∀ j < N, s (ad j + 1) = n j)
    (hs₂ : ∀ j < N, s (ad j + 2) = tg j) (hs₃ : ∀ j < N, ∀ i < n j, s (ad j + 3 + i) = ch j i)
    (hw : ∀ j < N, ∀ i < n j, ch j i + 1 < w) (h₁ : s 1 = ad 0)
    (h₂ : s 2 = N) (h₄ : s 4 = w) (h₅ : s 5 = F + k) (h₆ : s 6 = F)
    (hzero : ∀ x, F ≤ x → s x = 0) :
    Spec (.loop (.dir 2) insertRule) s (21 * (ad N - ad 0) + 2) fun t ↦
      t 1 = ad N ∧ (∃ nb π, Trie F k w ar sy tg pa t N nb π) ∧
        (∀ x, x ≠ 1 → x ≠ 2 → x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x < F → t x = s x) := by
  have hF : 16 < F := (hstart N le_rfl).1.trans_le hstop
  refine (Spec.loop_of_credit (fun l t ↦ ∃ i ≤ N, l = ad N - ad i ∧ t 1 = ad i ∧ t 2 = N - i ∧
    t 4 = w ∧ t 6 = F ∧ ∃ nb π, Trie F k w ar sy tg pa t i nb π ∧ t 5 = F + k + nb * w ∧
      ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x < F → t x = s x) ?_
    ⟨0, Nat.zero_le _, rfl, h₁, h₂, h₄, h₆, 0, fun _ ↦ (0, []), ?_, by omega,
      fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, t₁, t₂, t₄, t₆, nb, π, T, t₅, ht⟩ hne
    have hne : t 2 ≠ 0 := hne
    have hiN : i < N := by omega
    have had := hstart i hi
    have hnx := hnext i hiN
    have hle := hstart (i + 1) (by omega)
    have hread : ∀ x, 16 < x → x < F → t x = s x := fun x hx hx' ↦
      ht x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx'
    refine ⟨initInsert.size + ((insertChild.size + 3) * n i + 2 + finishInsert.size), ?_⟩
    refine (Spec.of_loopFree rfl (Q := fun t' ↦ t' = initInsert.eval t) rfl).seq ?_
    rintro _ rfl
    obtain ⟨e₇, e₈, e₁₀, e₉, e⟩ := eval_initInsert t₁ had.1
    generalize initInsert.eval t = t' at *
    have hread' : ∀ x, 16 < x → t' x = t x := fun x hx ↦
      e x (by omega) (by omega) (by omega) (by omega)
    refine (spec_insertChildren (T.congr fun x hx ↦ hread' x (by omega)) (n := n i)
      (c₀ := ad i + 3) (ch := ch i) (by omega) (by omega) (hsy i hiN) (har i hiN) (hpa i hiN)
      (fun l hl ↦ ?_) (hw i hiN) ?_ ?_ ?_ ?_ e₉).seq ?_
    · rw [hread' _ (by omega), hread _ (by omega) (by omega), hs₃ i hiN l hl]
    · rw [e 4 (by simp) (by simp) (by simp) (by simp), t₄]
    · rw [e 5 (by simp) (by simp) (by simp) (by simp), t₅]
    · rw [e₇, t₆, hread _ (by omega) (by omega), hs₀ i hiN]
    · rw [e₈, hread _ (by omega) (by omega), hs₁ i hiN]
    rintro u ⟨nb', π', T', hcell, hpre, u₉, u₅, hu⟩
    have hbound := hcell.bounds
    obtain ⟨f₁, f₂, f⟩ := eval_finishInsert (s := u) (by omega)
    refine Spec.of_loopFree rfl ?_
    have u₁₀ : u 10 = tg i := by
      rw [hu 10 (by simp) (by simp) (by simp) (by simp) (by omega), e₁₀,
        hread _ (by omega) (by omega), hs₂ i hiN]
    have hlow : ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x < F →
        finishInsert.eval u x = t x := fun x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ↦ by
      rw [f x h₁ h₂, ite_eq_right (by omega), hu x h₃ h₄ h₅ h₆ h₈, e x h₄ h₅ h₆ h₇]
    have hsize : initInsert.size = 16 := rfl
    have hsize' : insertChild.size = 18 := rfl
    have hsize'' : finishInsert.size = 8 := rfl
    refine ⟨ad N - ad (i + 1), by rw [hsize, hsize', hsize'']; omega, i + 1, by omega, rfl,
      by omega, ?_, ?_, ?_, nb', π', T'.store ?_ hcell ?_ ?_ ?_, ?_, ?_⟩
    · rw [f₂, hu 2 (by simp) (by simp) (by simp) (by simp) (by omega),
        e 2 (by simp) (by simp) (by simp) (by simp), t₂]
      omega
    · rw [hlow 4 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega),
        t₄]
    · rw [hlow 6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega),
        t₆]
    · rw [har i hiN, hpa i hiN, List.length_map, List.length_range]
    · rwa [har i hiN]
    · rw [f _ (by omega) (by omega), ite_eq_left rfl, u₁₀]
    · intro x hx hxv
      rw [f x (by omega) (by omega), ite_eq_right hxv]
    · rw [f 5 (by simp) (by simp), ite_eq_right (by omega), u₅]
    · intro x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      rw [hlow x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, ht x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
  · have hroot : ∀ a f ss, Cell F k w 0 (fun _ ↦ (0, [])) a f ss → s a = 0 := fun a f ss ha ↦
      hzero a ha.bounds.1
    exact ⟨fun b hb ↦ absurd hb (Nat.not_lt_zero _), fun b hb ↦ absurd hb (Nat.not_lt_zero _),
      fun a f ss ha _ ↦ Or.inl (hroot a f ss ha),
      fun a f ss ha _ ↦ Or.inl ⟨hroot a f ss ha, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun x hx ↦ hzero x (by omega)⟩
  · rintro t ⟨_, _, ⟨i, hi, _, t₁, t₂, _, _, nb, π, T, _, ht⟩, hz⟩
    have hz : t 2 = 0 := hz
    obtain rfl : i = N := by omega
    exact ⟨t₁, ⟨nb, π, T⟩, ht⟩

private theorem eval_followChild {s : ℕ → ℕ} {v p : ℕ} (h₇ : s 7 = v) (h₃ : s 3 = p + 1)
    (hv : 16 < v) (hp : 16 < p) :
    followChild.eval s 7 = (if s v = 0 then s 11 else s v + s p) ∧ followChild.eval s 3 = p ∧
      followChild.eval s 8 = s 8 - 1 ∧
      ∀ x, x ≠ 3 → x ≠ 7 → x ≠ 8 → followChild.eval s x = s x := by
  have hne : ∀ c ≤ 16, ¬ v = c := by omega
  have hne' : ∀ c ≤ 16, ¬ p = c := by omega
  have hw : ∀ x, followChild.eval s x = if x = 8 then s 8 - 1 else
      if x = 7 then (if s v = 0 then s 11 else s v + s p) else if x = 3 then p else s x := by
    intro x
    by_cases h₀ : s v = 0 <;>
      simp [followChild, block, eval, dest, res, bump, Function.update_apply, h₇, h₃, hne, hne', h₀]
  refine ⟨?_, ?_, ?_, fun x h₁ h₂ h₃ ↦ ?_⟩
  iterate 3 simp [hw]
  simp [hw, h₁, h₂, h₃]

/-- The loop that follows the path of the values of the children in the trie. -/
private theorem spec_followChildren {F k w N nb n c p Z : ℕ} {ar sy tg : ℕ → ℕ}
    {pa : ℕ → List ℕ} {π : ℕ → ℕ × List ℕ} {s : ℕ → ℕ} (T : Trie F k w ar sy tg pa s N nb π)
    (hF : 16 < F) (hpa : ∀ j < N, (pa j).length = ar (sy j)) (hc : c < k) (har : ar c = n)
    (hZ : 16 < Z) (hZ₀ : s Z = 0) (h₁₁ : s 11 = Z) (h₇ : s 7 = F + c) (h₈ : s 8 = n)
    (h₃ : s 3 = p) (hp : 16 + n < p) (hval : ∀ i < n, s (p - 1 - i) < w) :
    Spec (.loop (.dir 8) followChild) s ((followChild.size + 3) * n + 2) fun t ↦
      16 < t 7 ∧ t 3 = p - n ∧ (∀ x, x ≠ 3 → x ≠ 7 → x ≠ 8 → t x = s x) ∧
        ((s (t 7) = 0 ∧ ∀ j < N, sy j = c → pa j ≠ (List.range n).map fun i ↦ s (p - 1 - i)) ∨
          ∃ j < N, sy j = c ∧ pa j = ((List.range n).map fun i ↦ s (p - 1 - i)) ∧
            s (t 7) = tg j + 1) := by
  obtain ⟨S, hS⟩ : ∃ S, S = (List.range n).map fun i ↦ s (p - 1 - i) := ⟨_, rfl⟩
  have hlen : S.length = n := by simp [hS]
  rw [← hS]
  refine (Spec.loop (fun l t ↦ ∃ i ≤ n, l = n - i ∧ t 8 = n - i ∧ t 3 = p - i ∧ 16 < t 7 ∧
    (∀ x, x ≠ 3 → x ≠ 7 → x ≠ 8 → t x = s x) ∧ (Cell F k w nb π (t 7) c (S.take i) ∨
      t 7 = Z ∧ ∀ j < N, sy j = c → (pa j).take i ≠ S.take i)) ?_
    ⟨0, Nat.zero_le _, rfl, h₈, h₃, by omega, fun _ _ _ _ ↦ rfl,
      Or.inl (Or.inl ⟨hc, by simp, h₇⟩)⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, t₈, t₃, t₇, ht, hcell⟩ hne
    have hne : t 8 ≠ 0 := hne
    have hin : i < n := by omega
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₇, e₃, e₈, e⟩ := eval_followChild (s := t) (v := t 7) (p := p - 1 - i) rfl (by omega)
      t₇ (by omega)
    generalize followChild.eval t = t' at *
    rw [ht _ (by omega) (by omega) (by omega), ht 11 (by simp) (by simp) (by simp), h₁₁,
      ht (p - 1 - i) (by omega) (by omega) (by omega)] at e₇
    have htake : S.take (i + 1) = S.take i ++ [s (p - 1 - i)] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      simp [hS]
    have hshort : (S.take i).length < ar c := by
      rw [List.length_take, hlen, har]
      omega
    have hmono : (∀ j < N, sy j = c → (pa j).take i ≠ S.take i) →
        ∀ j < N, sy j = c → (pa j).take (i + 1) ≠ S.take (i + 1) := fun h j hj hsy heq ↦ by
      refine h j hj hsy ?_
      have := congrArg (List.take i) heq
      simpa [List.take_take] using this
    refine ⟨n - (i + 1), by omega, i + 1, by omega, rfl, by omega, by omega, ?_,
      fun x h₁ h₂ h₃ ↦ (e x h₁ h₂ h₃).trans (ht x h₁ h₂ h₃), ?_⟩
    · rw [e₇]
      split_ifs with h₀
      · exact hZ
      · rcases hcell with hcell | ⟨h, _⟩
        · have := (T.child hcell hshort h₀ (hval i hin)).bounds
          omega
        · exact absurd (h ▸ hZ₀) h₀
    · by_cases h₀ : s (t 7) = 0
      · rw [ite_eq_left h₀] at e₇
        refine Or.inr ⟨e₇, hmono ?_⟩
        rcases hcell with hcell | ⟨_, h⟩
        · intro j hj hsy heq
          obtain ⟨a, ha, hne⟩ := T.stored j hj i (by rw [hsy, har]; exact hin)
          rw [heq, hsy] at ha
          exact hne (ha.addr_eq T.inj hcell ▸ h₀)
        · exact h
      · rw [ite_eq_right h₀] at e₇
        rcases hcell with hcell | ⟨h, _⟩
        · exact Or.inl (by
            rw [e₇, htake]
            exact T.child hcell hshort h₀ (hval i hin))
        · exact absurd (h ▸ hZ₀) h₀
  · rintro t ⟨_, _, ⟨i, hi, _, t₈, t₃, t₇, ht, hcell⟩, hz⟩
    have hz : t 8 = 0 := hz
    obtain rfl : i = n := by omega
    refine ⟨t₇, t₃, ht, ?_⟩
    rw [List.take_of_length_le hlen.le] at hcell
    rcases hcell with hcell | ⟨h, hno⟩
    · exact T.leaf _ _ _ hcell (hlen.trans har.symm)
    · refine Or.inl ⟨h ▸ hZ₀, fun j hj hsy heq ↦ hno j hj hsy ?_⟩
      rw [List.take_of_length_le (by rw [hpa j hj, hsy, har]), heq]

private theorem eval_initNode {s : ℕ → ℕ} {a : ℕ} (h : s 1 = a + 2) (ha : 16 < a) :
    initNode.eval s 1 = a ∧ initNode.eval s 2 = s 2 - 2 ∧ initNode.eval s 8 = s (a + 1) ∧
      initNode.eval s 7 = s 6 + s a ∧
      ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 7 → x ≠ 8 → x ≠ 9 → initNode.eval s x = s x := by
  have hne : ∀ c ≤ 16, ¬ a = c := by omega
  have hv : ∀ x, initNode.eval s x = if x = 2 then s 2 - 2 else if x = 7 then s 6 + s a else
      if x = 1 then a else if x = 8 then s (a + 1) else if x = 9 then a + 1 else s x := by
    intro x
    simp [initNode, block, eval, dest, res, bump, Function.update_apply, h, hne]
  refine ⟨?_, ?_, ?_, ?_, fun x h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
  iterate 4 simp [hv]
  simp [hv, h₁, h₂, h₃, h₄, h₅]

private theorem eval_finishNode {s : ℕ → ℕ} {p : ℕ} (h : s 3 = p) (hp : 16 < p) :
    finishNode.eval s 3 = p + 1 ∧
      ∀ x, x ≠ 3 → finishNode.eval s x = if x = p then s (s 7) else s x := by
  have hne : ∀ c ≤ 16, ¬ c = p := by omega
  have hv : ∀ x, finishNode.eval s x = if x = 3 then p + 1 else if x = p then s (s 7) else
      s x := by
    intro x
    simp [finishNode, block, eval, dest, res, bump, Function.update_apply, h, hne]
  exact ⟨by simp [hv], fun x hx ↦ by simp [hv, hx]⟩

section Node

open BottomUpTreeAutomaton

variable {L : FirstOrder.Language.{0, v}} {k m : ℕ}

/-- The arity of the symbol with a given number. -/
private def arityOf (e : Symbol L ≃ Fin k) (c : ℕ) : ℕ :=
  if h : c < k then (e.symm ⟨c, h⟩).1 else 0

/-- The path of rule `j` in the trie: its child states, each increased by `1`. -/
private def pathOf (e : Symbol L ≃ Fin k) (rules : List (TransitionRule L (Fin m))) (j : ℕ) :
    List ℕ :=
  (List.range (ruleWord e rules j 1)).map fun i ↦ ruleWord e rules j (3 + i) + 1

private theorem arityOf_apply (e : Symbol L ≃ Fin k) {n : ℕ} (f : L.Functions n) :
    arityOf e (e ⟨n, f⟩) = n := by
  simp [arityOf]

private theorem arityOf_ruleWord (e : Symbol L ≃ Fin k) (rules : List (TransitionRule L (Fin m)))
    {j : ℕ} (hj : j < rules.length) :
    arityOf e (ruleWord e rules j 0) = ruleWord e rules j 1 := by
  rw [ruleWord_zero e rules hj, arityOf_apply, ruleWord_one e rules hj]

variable [Finite (Symbol L)]

/-- The state of the loop over the words of the term. The words from address `a` on are read, and
the stack, which starts at register `D`, holds for each term in `l` the number `q + 1` if the
automaton `A` reaches the state `q` on this term, and `0` if it reaches no state. The registers
from `F - 1` on hold the trie `M`. -/
private structure StackInv (A : BottomUpTreeAutomaton L (Fin m)) (u M : ℕ → ℕ) (T₀ D F : ℕ)
    (s : ℕ → ℕ) (a : ℕ) (l : List (L.Term Empty)) : Prop where
  input : s 0 = u 0
  unread : s 1 = a
  count : s 2 = a - T₀
  top : s 3 = D + l.length
  root : s 6 = F
  dead : s 11 = F - 1
  room : l.length + a ≤ D
  frame : ∀ x, 16 < x → x < D → s x = u x
  trie : ∀ x, F - 1 ≤ x → s x = M x
  values : ∀ i (hi : i < l.length), s (D + l.length - 1 - i) ≤ m ∧
    ∀ q : Fin m, q ∈ A.rootStates l[i] ↔ s (D + l.length - 1 - i) = q + 1

/-- One round of the loop over the words of the term. -/
private theorem spec_evalNode (e : Symbol L ≃ Fin k) (finals : List (Fin m))
    (rules : List (TransitionRule L (Fin m))) (hdet : (ofRules finals rules).Deterministic)
    {u M : ℕ → ℕ} {T₀ D F nb : ℕ} {π : ℕ → ℕ × List ℕ}
    (T : Trie F k (m + 1) (arityOf e) (ruleWord e rules · 0) (ruleWord e rules · 2)
      (pathOf e rules) M rules.length nb π) (hM : M (F - 1) = 0)
    (hT₀ : 16 < T₀) (hF : D + (D - T₀) < F) {s : ℕ → ℕ} {a n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term Empty) (l : List (L.Term Empty)) (ha : T₀ ≤ a)
    (hf : u a = e ⟨n, f⟩) (hn : u (a + 1) = n)
    (I : StackInv (ofRules finals rules) u M T₀ D F s (a + 2) (List.ofFn ts ++ l)) :
    Spec evalNode s (21 + 17 * n) fun t ↦
      StackInv (ofRules finals rules) u M T₀ D F t a (.func f ts :: l) := by
  have hlen : (List.ofFn ts ++ l).length = n + l.length := by simp
  have hroom := I.room
  have htop := I.top
  rw [hlen] at hroom htop
  obtain ⟨e₁, e₂, e₈, e₇, e'⟩ := eval_initNode I.unread (by omega)
  have hsize : initNode.size = 14 := rfl
  have hsize' : finishNode.size = 5 := rfl
  have hsize'' : followChild.size = 14 := rfl
  refine Spec.mono (b := initNode.size + ((followChild.size + 3) * n + 2 + finishNode.size)) ?_
    (by rw [hsize, hsize', hsize'']; omega) fun _ h ↦ h
  refine (Spec.of_loopFree rfl (Q := fun t ↦ t = initNode.eval s) rfl).seq ?_
  rintro _ rfl
  generalize initNode.eval s = t at *
  have ht : ∀ x, 16 < x → t x = s x := fun x hx ↦ e' x (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hvalues : ∀ i (hi : i < n), t (D + (n + l.length) - 1 - i) ≤ m ∧
      ∀ q : Fin m, q ∈ (ofRules finals rules).rootStates (ts ⟨i, hi⟩) ↔
        t (D + (n + l.length) - 1 - i) = q + 1 := fun i hi ↦ by
    have := I.values i (by omega)
    rw [show D + (List.ofFn ts ++ l).length - 1 - i = D + (n + l.length) - 1 - i by omega] at this
    rw [ht _ (by omega)]
    simpa [hi] using this
  refine (spec_followChildren (T.congr (M' := t) fun x hx ↦ ?_) (n := n) (c := e ⟨n, f⟩)
    (p := D + (n + l.length)) (Z := F - 1) (by omega) (fun j hj ↦ ?_) (Fin.isLt _)
    (arityOf_apply e f) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) (fun i hi ↦ ?_)).seq ?_
  · rw [ht x (by omega), I.trie x (by omega)]
  · rw [arityOf_ruleWord e rules hj, pathOf, List.length_map, List.length_range]
  · rw [ht _ (by omega), I.trie _ le_rfl, hM]
  · rw [e' 11 (by simp) (by simp) (by simp) (by simp) (by simp), I.dead]
  · rw [e₇, I.root, I.frame _ (by omega) (by omega), hf]
  · rw [e₈, I.frame _ (by omega) (by omega), hn]
  · rw [e' 3 (by simp) (by simp) (by simp) (by simp) (by simp), htop]
  · have := (hvalues i hi).1
    omega
  rintro w ⟨w₇, w₃, hw, hres⟩
  replace w₃ : w 3 = D + l.length := by
    clear hres
    omega
  obtain ⟨f₃, f'⟩ := eval_finishNode w₃ (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = t (w 7) := ⟨_, rfl⟩
  rw [← hy] at hres
  have hw₇ : w (w 7) = y := by rw [hw _ (by omega) (by omega) (by omega), hy]
  rw [hw₇] at f'
  refine Spec.of_loopFree rfl ?_
  generalize finishNode.eval w = w' at *
  -- A rule stored under the values of the children applies.
  have hrule : ∀ j (hj : j < rules.length) (q : Fin m),
      ((ruleWord e rules j 0 = e ⟨n, f⟩ ∧ pathOf e rules j =
        (List.range n).map fun i ↦ t (D + (n + l.length) - 1 - i)) ∧ ruleWord e rules j 2 = q) ↔
          ∃ qs, rules[j] = ⟨n, f, qs, q⟩ ∧
            ∀ i, qs i ∈ (ofRules finals rules).rootStates (ts i) := by
    intro j hj q
    refine Iff.trans ?_ (TransitionRule.eq_mk_iff e rules[j] f (fun i q ↦ ∀ hi : i < n,
      q ∈ (ofRules finals rules).rootStates (ts ⟨i, hi⟩)) q |>.trans
        (exists_congr fun qs ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
          ⟨fun h ↦ h i.isLt, fun h _ ↦ h⟩))
    refine and_congr ?_ (by rw [ruleWord_two e rules hj, Fin.val_inj])
    by_cases hsy : ruleWord e rules j 0 = e ⟨n, f⟩
    · have har := arityOf_ruleWord e rules hj
      rw [hsy, arityOf_apply] at har
      refine and_congr (by rw [ruleWord_zero e rules hj, Fin.val_inj]) ?_
      rw [pathOf, ← har, List.map_inj_left]
      simp only [List.mem_range]
      have har' : n = rules[j].arity := har.trans (ruleWord_one e rules hj)
      constructor
      · intro h i hi hi'
        rw [(hvalues i hi').2, ← h i hi', ruleWord_add_three e rules hj hi]
      · intro h i hi
        have := ((hvalues i hi).2 _).mp (h i (by omega) hi)
        rw [this, ruleWord_add_three e rules hj (by omega)]
    · refine ⟨fun h ↦ absurd h.1 hsy, fun h ↦ absurd ?_ hsy⟩
      rw [ruleWord_zero e rules hj, h.1]
  have hnew : y ≤ m ∧ ∀ q : Fin m,
      q ∈ (ofRules finals rules).rootStates (.func f ts) ↔ y = q + 1 := by
    have hmem : ∀ q : Fin m, q ∈ (ofRules finals rules).rootStates (.func f ts) ↔
        ∃ j < rules.length, (ruleWord e rules j 0 = e ⟨n, f⟩ ∧ pathOf e rules j =
          (List.range n).map fun i ↦ t (D + (n + l.length) - 1 - i)) ∧
            ruleWord e rules j 2 = q := by
      intro q
      rw [mem_rootStates_func]
      constructor
      · rintro ⟨qs, hr, hqs⟩
        obtain ⟨j, hj, hr⟩ := List.getElem_of_mem (show (⟨n, f, qs, q⟩ : TransitionRule L (Fin m)) ∈
          rules from hr)
        exact ⟨j, hj, (hrule j hj q).mpr ⟨qs, hr, hqs⟩⟩
      · rintro ⟨j, hj, h⟩
        obtain ⟨qs, hr, hqs⟩ := (hrule j hj q).mp h
        exact ⟨qs, show _ ∈ rules from hr ▸ List.getElem_mem hj, hqs⟩
    rcases hres with ⟨rfl, hno⟩ | ⟨j, hj, hsy, hpath, rfl⟩
    · refine ⟨Nat.zero_le _, fun q ↦ ⟨fun h ↦ ?_, fun h ↦ by omega⟩⟩
      obtain ⟨j, hj, ⟨hsy, hpath⟩, _⟩ := (hmem q).mp h
      exact absurd hpath (hno j hj hsy)
    · have htg := ruleWord_two e rules hj
      have hlt := rules[j].target.isLt
      have hstep : rules[j].target ∈ (ofRules finals rules).rootStates (.func f ts) :=
        (hmem _).mpr ⟨j, hj, ⟨hsy, hpath⟩, htg⟩
      refine ⟨by omega, fun q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · obtain ⟨j', hj', h'⟩ := (hmem q).mp h
        obtain ⟨qs, hr, hqs⟩ := (hrule j' hj' q).mp h'
        obtain ⟨qs', hr', hqs'⟩ := (hrule j hj rules[j].target).mp ⟨⟨hsy, hpath⟩, htg⟩
        obtain rfl : qs = qs' := funext fun i ↦ Fin.ext (by
          have h₁ := ((hvalues i i.isLt).2 _).mp (hqs i)
          have h₂ := ((hvalues i i.isLt).2 _).mp (hqs' i)
          omega)
        have h₃ : (⟨n, f, qs, q⟩ : TransitionRule L (Fin m)) ∈ rules := hr ▸ List.getElem_mem hj'
        have h₄ : (⟨n, f, qs, rules[j].target⟩ : TransitionRule L (Fin m)) ∈ rules := by
          rw [← hr']
          exact List.getElem_mem hj
        have hq : q = rules[j].target := hdet f qs h₃ h₄
        rw [hq, htg]
      · exact (hmem q).mpr ⟨j, hj, ⟨hsy, hpath⟩, by omega⟩
  clear hres hrule
  have hw' : ∀ x, x ≠ 3 → x ≠ 7 → x ≠ 8 → x ≠ D + l.length → w' x = t x := fun x h₁ h₂ h₃ h₄ ↦ by
    rw [f' x h₁, ite_eq_right h₄, hw x h₁ h₂ h₃]
  have hw'' : ∀ x, 16 < x → x ≠ D + l.length → w' x = s x := fun x h₁ h₂ ↦ by
    rw [hw' x (by omega) (by omega) (by omega) h₂, ht x h₁]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hw' 0 (by simp) (by simp) (by simp) (by omega),
      e' 0 (by simp) (by simp) (by simp) (by simp) (by simp), I.input]
  · rw [hw' 1 (by simp) (by simp) (by simp) (by omega), e₁]
  · rw [hw' 2 (by simp) (by simp) (by simp) (by omega), e₂, I.count]
    omega
  · rw [f₃, List.length_cons, add_assoc]
  · rw [hw' 6 (by simp) (by simp) (by simp) (by omega),
      e' 6 (by simp) (by simp) (by simp) (by simp) (by simp), I.root]
  · rw [hw' 11 (by simp) (by simp) (by simp) (by omega),
      e' 11 (by simp) (by simp) (by simp) (by simp) (by simp), I.dead]
  · rw [List.length_cons]
    omega
  · rw [hw'' x hx (by omega), I.frame x hx hx']
  · rw [hw'' x (by omega) (by omega), I.trie x hx]
  · rcases i with _ | i
    · rw [show D + (FirstOrder.Language.Term.func f ts :: l).length - 1 - 0 =
          D + l.length by simp, f' _ (by omega), ite_eq_left rfl]
      exact hnew
    · have hi : i < l.length := by simpa using hi
      rw [show D + (FirstOrder.Language.Term.func f ts :: l).length - 1 - (i + 1) =
        D + l.length - 1 - i by rw [List.length_cons]; omega, hw'' _ (by omega) (by omega)]
      have := I.values (n + i) (by omega)
      rw [show D + (List.ofFn ts ++ l).length - 1 - (n + i) = D + l.length - 1 - i by omega] at this
      simpa using this

end Node

private theorem eval_checkFinal (s : ℕ → ℕ) :
    checkFinal.eval s 1 = s 1 + 1 ∧ checkFinal.eval s 2 = s 2 - 1 ∧
      checkFinal.eval s 13 = s 13 ∧
      checkFinal.eval s 15 = (if s 13 = s (s 1) + 1 then 1 else s 15) ∧
      ∀ x, 16 < x → checkFinal.eval s x = s x := by
  obtain ⟨y, hy⟩ : ∃ y, s (s 1) = y := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, s 13 = r := ⟨_, rfl⟩
  have hv : ∀ x, checkFinal.eval s x = if x = 2 then s 2 - 1 else if x = 1 then s 1 + 1 else
      if r = y + 1 ∧ x = 15 then 1 else if x = 14 then y + 1 - r + (r - (y + 1)) else
        if x = 10 then r - (y + 1) else s x := by
    intro x
    by_cases h₀ : r = y + 1
    · simp [checkFinal, block, eval, dest, res, bump, Function.update_apply, hy, hr, h₀]
      split_ifs <;> omega
    · have h₁ : ¬ (y + 1 - r = 0 ∧ r - (y + 1) = 0) := by omega
      simp [checkFinal, block, eval, dest, res, bump, Function.update_apply, hy, hr, h₀, h₁]
      split_ifs <;> omega
  rw [hy, hr]
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp [hv]
  · simp [hv]
  · simp [hv, hr]
  · simp [hv]
  · have : ∀ b ≤ 16, ¬ x = b := by omega
    simp [hv, this]

/-- The last loop checks whether the value of the term belongs to some listed final state. -/
private theorem spec_checkFinals {s : ℕ → ℕ} {F M r : ℕ} {fs : ℕ → ℕ} (hF : 16 < F)
    (hfs : ∀ i < M, s (F + i) = fs i) (h₁ : s 1 = F) (h₂ : s 2 = M) (h₁₃ : s 13 = r)
    (h₁₅ : s 15 = 0) :
    Spec (.loop (.dir 2) checkFinal) s ((checkFinal.size + 3) * M + 2) fun t ↦
      (∃ i < M, r = fs i + 1) ∧ t 15 = 1 ∨ ¬ (∃ i < M, r = fs i + 1) ∧ t 15 = 0 := by
  refine (Spec.loop (fun k t ↦ ∃ i ≤ M, k = M - i ∧ t 1 = F + i ∧ t 2 = M - i ∧ t 13 = r ∧
    (∀ x, 16 < x → t x = s x) ∧ ((∃ j < i, r = fs j + 1) ∧ t 15 = 1 ∨
        ¬ (∃ j < i, r = fs j + 1) ∧ t 15 = 0)) ?_
    ⟨0, Nat.zero_le _, rfl, h₁, h₂, h₁₃, fun _ _ ↦ rfl,
      Or.inr ⟨fun ⟨j, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _), h₁₅⟩⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, t₁, t₂, t₁₃, ht, hans⟩ hne
    have hne : t 2 ≠ 0 := hne
    have hi' : i < M := by
      clear hans
      omega
    have ht₁ : 16 < t 1 := by
      clear hans
      omega
    have hval : t (t 1) = fs i := by rw [ht _ ht₁, t₁, hfs i hi']
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₁, e₂, e₁₃, e₁₅, e⟩ := eval_checkFinal t
    generalize checkFinal.eval t = t' at *
    rw [hval, t₁₃] at e₁₅
    have harith : M - (i + 1) < M - i ∧ i + 1 ≤ M ∧ t' 1 = F + (i + 1) ∧ t' 2 = M - (i + 1) := by
      clear hans e₁₅
      omega
    refine ⟨M - (i + 1), harith.1, i + 1, harith.2.1, rfl, harith.2.2.1, harith.2.2.2,
      e₁₃.trans t₁₃, fun x hx ↦ (e x hx).trans (ht x hx), ?_⟩
    by_cases h₀ : r = fs i + 1
    · rw [ite_eq_left h₀] at e₁₅
      exact Or.inl ⟨⟨i, Nat.lt_succ_self i, h₀⟩, e₁₅⟩
    · rw [ite_eq_right h₀] at e₁₅
      have hiff : (∃ j < i + 1, r = fs j + 1) ↔ ∃ j < i, r = fs j + 1 :=
        ⟨fun ⟨j, hj, h⟩ ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact ⟨j, hj, h⟩
          · exact absurd h h₀, fun ⟨j, hj, h⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, h⟩⟩
      rw [hiff, e₁₅]
      exact hans
  · rintro t ⟨_, _, ⟨i, hi, _, _, t₂, _, _, hans⟩, hz⟩
    have hz : t 2 = 0 := hz
    obtain rfl : i = M := by
      clear hans
      omega
    exact hans

private theorem eval_initRules {s : ℕ → ℕ} {B M N k m : ℕ} (h₀ : s 0 = B) (hB : 16 < B)
    (hk : s B = k) (hm : s (B + 1) = m) (hM : s (B + 2) = M) (hN : s (B + 3 + M) = N) :
    initRules.eval s 0 = B ∧ initRules.eval s 1 = B + 4 + M ∧ initRules.eval s 2 = N ∧
      initRules.eval s 4 = m + 1 ∧ initRules.eval s 5 = B + B + B - 33 + k ∧
        initRules.eval s 6 = B + B + B - 33 ∧ ∀ x, 16 < x → initRules.eval s x = s x := by
  have hne : ∀ b ≤ 16, ¬ B = b := by omega
  have hN' : s (B + 2 + M + 1) = N := by rw [← hN]; congr 1; omega
  have hne' : ∀ b ≤ 16, ¬ B + 2 + M + 1 = b := by omega
  have hv : ∀ x, initRules.eval s x = if x = 1 then B + 4 + M else if x = 2 then N else
      if x = 5 then B + B + B - 33 + k else if x = 6 then B + B + B - 33 else
        if x = 4 then m + 1 else s x := by
    intro x
    simp [initRules, block, eval, dest, res, bump, Function.update_apply, h₀, hne, hk, hm, hM, hN',
      hne']
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp [hv, h₀]
  iterate 5 simp [hv]
  have : ∀ b ≤ 16, ¬ x = b := by omega
  simp [hv, this]

private theorem eval_initTerm (s : ℕ → ℕ) :
    initTerm.eval s 1 = s 0 + s 0 - 17 ∧ initTerm.eval s 2 = s 0 + s 0 - 17 - s 1 ∧
      initTerm.eval s 3 = s 0 + s 0 - 17 ∧ initTerm.eval s 11 = s 6 - 1 ∧
      ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 3 → x ≠ 11 → initTerm.eval s x = s x := by
  have hv : ∀ x, initTerm.eval s x = if x = 11 then s 6 - 1 else
      if x = 1 then s 0 + s 0 - 17 else if x = 2 then s 0 + s 0 - 17 - s 1 else
        if x = 3 then s 0 + s 0 - 17 else s x := by
    intro x
    simp [initTerm, block, eval, dest, res, bump, Function.update_apply]
  refine ⟨?_, ?_, ?_, ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
  iterate 4 simp [hv]
  simp [hv, h₁, h₂, h₃, h₄]

end DeterministicMembershipTime

open FirstOrder

namespace BottomUpTreeAutomaton

/-- **Membership for deterministic tree automata in linear time.** There are a program of the
random-access machine `Cslib.Decidability.ramExecN` and a constant `C` with the following property.
For every finite ranked alphabet with `k` symbols, numbered by `e`, every deterministic bottom-up
finite tree automaton over it with states `0, …, m - 1`, given by a list of final states and a list
of transition rules, and every ground term `t` over the alphabet, the program decides whether the
automaton accepts `t`: started on the words of the automaton followed by the words of `t`, `w`
words in all, it halts within `C * (w + 1)` steps with `1` in the accumulator if `t` is in the
language of the automaton and with `0` if it is not. The machine has unit-cost instructions, direct
and indirect addressing, addition and truncated subtraction, and natural numbers in its registers.
The program and the constant depend neither on the alphabet nor on the automaton nor on the term. By
`Cslib.Automata.length_automatonWords` and `Cslib.Automata.length_termWords`, the number of words is
`4` plus the number of listed final states plus `n + 3` for each listed rule with an `n`-ary symbol
plus twice the number of positions of `t`.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.7.3,
<https://inria.hal.science/hal-03367725> (not read; unverified). The machine and the input words
are chosen here. -/
theorem exists_ramAnswersWithin_mem_language_of_deterministic :
    ∃ (prog : List RAMInstr) (C : ℕ), ∀ (L : Language.{0, v}) [Finite (Symbol L)] (k m : ℕ)
      (e : Symbol L ≃ Fin k) (finals : List (Fin m)) (rules : List (TransitionRule L (Fin m)))
      (t : L.Term Empty), (ofRules finals rules).Deterministic →
      RAMAnswersWithin prog (automatonWords e finals rules ++ termWords e t)
        (t ∈ (ofRules finals rules).language)
        (C * ((automatonWords e finals rules ++ termWords e t).length + 1)) := by
  refine ⟨(seq (relocate 16) DeterministicMembershipTime.decideMembership).compile 0 ++
    [.load (.dir 15)], 200, ?_⟩
  intro L _ k m e finals rules t hdet
  obtain ⟨w, hw⟩ : ∃ w, w = automatonWords e finals rules ++ termWords e t := ⟨_, rfl⟩
  have hlen : w.length = 4 + finals.length + ruleOffset rules rules.length +
      (termWords e t).length := by rw [hw, List.length_append, length_automatonWords]
  obtain ⟨hw₁, hw₂, hw₃, hw₄, hw₅, hw₆⟩ :=
    getD_automatonWords_append e finals rules (termWords e t)
  have hw₀ : (automatonWords e finals rules ++ termWords e t).getD 0 0 = k := rfl
  rw [← hw] at hw₀ hw₁ hw₂ hw₃ hw₄ hw₅ hw₆ ⊢
  have hoff : ruleOffset rules 0 = 0 := by simp [ruleOffset]
  suffices h : Spec (seq (relocate 16) DeterministicMembershipTime.decideMembership)
      (ramInit (w.length :: w)).regs
      (14 * w.length + 5 * 16 + 13 + (DeterministicMembershipTime.initRules.size +
        (21 * ruleOffset rules rules.length + 2 + (DeterministicMembershipTime.initTerm.size +
          ((21 + 17 + 3) * (termWords e t).length + 2 +
            (initFinals.size +
              ((DeterministicMembershipTime.checkFinal.size + 3) * finals.length + 2)))))))
      fun s ↦ t ∈ (ofRules finals rules).language ∧ s 15 = 1 ∨
          ¬ t ∈ (ofRules finals rules).language ∧ s 15 = 0 by
    obtain ⟨n, hn, h⟩ := h.ramAnswersWithin
    refine ⟨n, hn.trans ?_, h⟩
    have h₁ : DeterministicMembershipTime.initRules.size = 28 := rfl
    have h₃ : DeterministicMembershipTime.initTerm.size = 12 := rfl
    have h₄ : initFinals.size = 15 := rfl
    have h₅ : DeterministicMembershipTime.checkFinal.size = 23 := rfl
    rw [h₁, h₃, h₄, h₅]
    omega
  refine (spec_relocate (by omega) w).seq ?_
  rintro u ⟨h₀, hu⟩
  generalize hB : w.length + 16 + 1 = B at *
  -- The addresses of the first rule, the term, the stack and the trie.
  obtain ⟨R, hR⟩ : ∃ R, R = B + 4 + finals.length := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = R + ruleOffset rules rules.length := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = T₀ + (termWords e t).length := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = D + w.length + 1 := ⟨_, rfl⟩
  have hrules : ∀ j < rules.length, ∀ i < ruleWord e rules j 1 + 3,
      u (R + ruleOffset rules j + i) = ruleWord e rules j i := fun j hj i hi ↦ by
    rw [ruleWord_one e rules hj] at hi
    rw [show R + ruleOffset rules j + i = B + (4 + finals.length + ruleOffset rules j + i) by omega,
      hu, hw₅ j hj i hi]
  have hzero : ∀ x, D ≤ x → u x = 0 := fun x hx ↦ by
    obtain ⟨i, rfl⟩ : ∃ i, x = B + i := ⟨x - B, by omega⟩
    rw [hu, List.getD_eq_default _ _ (by omega)]
  refine (Spec.of_loopFree rfl
    (Q := fun t ↦ t = DeterministicMembershipTime.initRules.eval u) rfl).seq ?_
  rintro _ rfl
  obtain ⟨a₀, a₁, a₂, a₄, a₅, a₆, a⟩ := DeterministicMembershipTime.eval_initRules (s := u) h₀
    (by omega) ((hu 0).trans hw₀) ((hu 1).trans hw₁) ((hu 2).trans hw₂) (by rw [add_assoc, hu, hw₄])
  generalize DeterministicMembershipTime.initRules.eval u = s₁ at *
  refine ((DeterministicMembershipTime.spec_insertRules (F := F) (k := k) (w := m + 1)
    (N := rules.length) (ar := DeterministicMembershipTime.arityOf e)
    (sy := (ruleWord e rules · 0)) (tg := (ruleWord e rules · 2)) (n := (ruleWord e rules · 1))
    (ad := fun j ↦ R + ruleOffset rules j) (pa := DeterministicMembershipTime.pathOf e rules)
    (ch := fun j i ↦ ruleWord e rules j (3 + i)) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (by omega)
    (fun j hj ↦ ?_) (fun j hj ↦ DeterministicMembershipTime.arityOf_ruleWord e rules hj)
    (fun j hj ↦ rfl) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj i hi ↦ ?_)
    (fun j hj i hi ↦ ?_) (by rw [a₁, hoff, hR, add_zero]) a₂ a₄ (by omega) (by omega)
    (fun x hx ↦ ?_)).mono (by omega) fun _ h ↦ h).seq ?_
  · rw [ruleOffset_succ rules hj, ruleWord_one e rules hj]
    omega
  · have := ruleOffset_mono rules hj
    omega
  · rw [ruleWord_zero e rules hj]
    exact Fin.isLt _
  · rw [a _ (by omega)]
    exact hrules j hj 0 (by omega)
  · rw [a _ (by omega), hrules j hj 1 (by omega)]
  · rw [a _ (by omega), hrules j hj 2 (by omega)]
  · rw [a _ (by omega), add_assoc, hrules j hj (3 + i) (by omega)]
  · rw [ruleWord_one e rules hj] at hi
    rw [ruleWord_add_three e rules hj hi]
    exact Nat.succ_lt_succ (Fin.isLt _)
  · rw [a _ (by omega), hzero x (by omega)]
  rintro s₂ ⟨b₁, ⟨nb, π, T⟩, b⟩
  refine (Spec.of_loopFree rfl
    (Q := fun t ↦ t = DeterministicMembershipTime.initTerm.eval s₂) rfl).seq ?_
  rintro _ rfl
  obtain ⟨c₁, c₂, c₃, c₁₁, c⟩ := DeterministicMembershipTime.eval_initTerm s₂
  generalize DeterministicMembershipTime.initTerm.eval s₂ = s₃ at *
  have b₀ : s₂ 0 = B := (b 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by omega)).trans a₀
  have b₆ : s₂ 6 = F := by
    rw [b 6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega), a₆]
    omega
  rw [b₀] at c₁ c₂ c₃
  have hs₂ : ∀ x, 16 < x → x < F → s₂ x = u x := fun x hx hx' ↦ by
    rw [b x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx',
      a x hx]
  have hs₃ : ∀ x, 16 < x → s₃ x = s₂ x := fun x hx ↦
    c x (by omega) (by omega) (by omega) (by omega)
  have I : DeterministicMembershipTime.StackInv (ofRules finals rules) u s₂ T₀ D F s₃
      (T₀ + (termWords e t).length) [] := by
    refine ⟨?_, by omega, by omega, by simp; omega, ?_, by omega, by simp; omega,
      fun x hx hx' ↦ ?_, fun x hx ↦ hs₃ x (by omega), fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · rw [c 0 (by simp) (by simp) (by simp) (by simp), b₀, h₀]
    · rw [c 6 (by simp) (by simp) (by simp) (by simp), b₆]
    · rw [hs₃ x hx, hs₂ x hx (by omega)]
  refine (spec_evalTerm (γ := 21) (β := 17) (u := u) e (fun _ _ _ I ↦ I.count)
    (fun s a n f ts l ha hf hn I ↦ ?_) t (fun i hi ↦ ?_) I).seq ?_
  · exact DeterministicMembershipTime.spec_evalNode e finals rules hdet T
      (by rw [hs₂ _ (by omega) (by omega), hzero _ (by omega)]) (by omega) (by omega) f ts l ha hf
      hn I
  · rw [← hw₆ i, ← hu]
    congr 1
    omega
  rintro s₄ I₄
  refine (Spec.of_loopFree rfl
    (Q := fun t ↦ t = initFinals.eval s₄) rfl).seq ?_
  rintro _ rfl
  obtain ⟨d₁, d₂, d₁₃, d₁₅, d⟩ := eval_initFinals (s := s₄) (B := B)
    (p := D) (I₄.input.trans h₀) (by omega) (by rw [I₄.top]; rfl) (by omega)
  generalize initFinals.eval s₄ = s₅ at *
  have hroot := (I₄.values 0 (by simp)).2
  simp only [List.length_cons, List.length_nil, zero_add, Nat.add_sub_cancel, Nat.sub_zero,
    List.getElem_cons_zero] at hroot
  refine (DeterministicMembershipTime.spec_checkFinals (fs := fun i ↦ w.getD (3 + i) 0) (by omega)
    (fun i hi ↦ ?_) d₁ ?_ d₁₃ d₁₅).mono le_rfl fun s hs ↦ ?_
  · rw [d _ (by omega), I₄.frame _ (by omega) (by omega), add_assoc, hu]
  · rw [d₂, I₄.frame _ (by omega) (by omega), hu, hw₂]
  · have hiff : (∃ i < finals.length, s₄ D = w.getD (3 + i) 0 + 1) ↔
        t ∈ (ofRules finals rules).language := by
      rw [mem_language_iff_exists_mem_rootStates]
      constructor
      · rintro ⟨i, hi, h⟩
        rw [hw₃ i hi, ← hroot] at h
        exact ⟨finals[i], List.getElem_mem hi, h⟩
      · rintro ⟨q, hq, h⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show q ∈ finals from hq)
        exact ⟨i, hi, by rw [hw₃ i hi, ← hroot]; exact h⟩
    rwa [hiff] at hs

end BottomUpTreeAutomaton

end Cslib.Automata
