/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import Mathlib.Tactic.FinCases

/-!
# Time-bounded runs of random-tape machines on a finite random word

A finite random-tape machine (`Cslib.Turing.RandomTapeTM`) run for a limited number of steps on a
random tape that holds a given finite word and zeros everywhere else.

## Main definitions

- `RandomTapeTM.randomWordTape`: the random tape that holds a word on its cells `0, 1, …` and the
  bit `0` on every other cell.
- `RandomTapeTM.printWithin`: what the machine prints within `t` steps on such a tape.

## Main results

- `RandomTapeTM.printWithin_mono`: a word printed within `t` steps is printed within `t' ≥ t` steps.
- `RandomTapeTM.printWithin_append`: within `t` steps only the first `t` random bits matter.
- `RandomTapeTM.exists_printBlock`: a machine that prints `p` on the input `1^|p| 0 p y`.
-/

@[expose] public section

open _root_.Turing

namespace Cslib.Turing.RandomTapeTM

variable {k s : ℕ}

/-- **The random tape holding a word.** For a binary word $w$, the assignment of bits to the cells
of a random tape that has the letters of $w$ on the cells $0, \dots, |w| - 1$ and the bit $0$ on
every other cell.

Source: derived here. -/
def randomWordTape (w : List Bool) : ℤ → Bool
  | .ofNat i => w.getD i false
  | .negSucc _ => false

/-- **What a random-tape machine prints within a time bound.** Let $M$ be a random-tape machine, $x$
an input, $w$ a binary word and $t$ a natural number. Run $M$ for $t$ transitions on $x$ with the
random tape that holds $w$ on the cells $0, \dots, |w| - 1$ and the bit $0$ elsewhere. The value is
the output word if $M$ has halted by then, and undefined otherwise.

Source: derived here. -/
noncomputable def printWithin (M : RandomTapeTM k s) (x w : List Bool) (t : ℕ) :
    Option (List Bool) :=
  match (M.run x (randomWordTape w) t).state with
  | none => some (M.run x (randomWordTape w) t).output
  | some _ => none

/-- **Reading off what is printed within a time bound.** For a random-tape machine $M$, an input
$x$, a word $w$ on the random tape, a natural number $t$ and a word $z$: $M$ prints $z$ within $t$
steps if and only if it has halted after $t$ transitions and its output word is then $z$.

Source: derived here. -/
theorem printWithin_eq_some_iff {M : RandomTapeTM k s} {x w z : List Bool} {t : ℕ} :
    M.printWithin x w t = some z ↔
      (M.run x (randomWordTape w) t).Halted ∧ (M.run x (randomWordTape w) t).output = z := by
  unfold printWithin
  cases h : (M.run x (randomWordTape w) t).state <;> simp [Cfg.Halted, h]

/-- **Printed words persist.** Let $t \le t'$ be natural numbers. If a random-tape machine prints
$z$ within $t$ steps on an input $x$ with the word $w$ on its random tape, then it prints $z$ within
$t'$ steps on the same $x$ and $w$.

Source: derived here. -/
theorem printWithin_mono {M : RandomTapeTM k s} {x w z : List Bool} {t t' : ℕ} (htt' : t ≤ t')
    (h : M.printWithin x w t = some z) : M.printWithin x w t' = some z := by
  rw [printWithin_eq_some_iff] at h ⊢
  rwa [show M.run x (randomWordTape w) t' = M.run x (randomWordTape w) t from
    _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ htt' h.1]

/-- **One more step of a run.** Let $M$ be a random-tape machine, $x$ an input, $r$ an assignment of
bits to the random tape and $t$ a natural number. The configuration after $t + 1$ transitions is the
successor, under the transition table of $M$, of the configuration after $t$ transitions; a halted
configuration is its own successor.

Source: derived here. -/
theorem run_succ (M : RandomTapeTM k s) (x : List Bool) (r : ℤ → Bool) (t : ℕ) :
    M.run x r (t + 1) = MultiTapeTM.stepWith M.transition (M.run x r t) := by
  rw [run_eq_iterate, run_eq_iterate, Function.iterate_succ_apply']

private theorem signType_le_one (d : SignType) : (d : ℤ) ≤ 1 := by
  cases d <;> decide

/-- Two random tapes that agree on the cells left of `t` give the same run for `t` steps, up to the
contents of the random tape, and the random head stays on the cells up to `t`. -/
private theorem run_congr (M : RandomTapeTM k s) (x : List Bool) {r r' : ℤ → Bool} {t : ℕ}
    (hr : ∀ i : ℤ, i < t → r i = r' i) (m : ℕ) (hm : m ≤ t) :
    M.run x r' m = loadTape r' (M.run x r m) ∧ (M.run x r m).workTapes 0 = (fun i ↦ some (r i)) ∧
      (M.run x r m).workTapePos 0 ≤ m := by
  induction m with
  | zero =>
    refine ⟨?_, by simp [run, loadTape], by simp [run, loadTape]⟩
    simp [run, loadTape]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [run_succ, run_succ, h1]
    set c := M.run x r m with hc
    cases hq : c.state with
    | none =>
      have e1 : MultiTapeTM.stepWith M.transition c = c := by simp [MultiTapeTM.stepWith, hq]
      have e2 : MultiTapeTM.stepWith M.transition (loadTape r' c) = loadTape r' c := by
        simp [MultiTapeTM.stepWith, loadTape, hq]
      rw [e1, e2]
      exact ⟨rfl, h2, by push_cast; omega⟩
    | some q =>
      have hsym : (loadTape r' c).workTapeSymbols = c.workTapeSymbols := by
        funext i
        by_cases hi : i = 0
        · subst hi
          simp only [Cfg.workTapeSymbols, loadTape, Function.update_self, h2]
          rw [hr _ (by omega)]
        · simp [Cfg.workTapeSymbols, loadTape, hi]
      have hro := M.readOnly q c.inputSymbol c.workTapeSymbols
      have e1 : MultiTapeTM.stepWith M.transition c =
          (M.transition q c.inputSymbol c.workTapeSymbols).apply c := by
        simp [MultiTapeTM.stepWith, hq]
      have e2 : MultiTapeTM.stepWith M.transition (loadTape r' c) =
          (M.transition q c.inputSymbol c.workTapeSymbols).apply (loadTape r' c) := by
        simp only [MultiTapeTM.stepWith, hsym]
        rw [show (loadTape r' c).state = some q from hq]
        rfl
      rw [e1, e2]
      generalize M.transition q c.inputSymbol c.workTapeSymbols = a at hro
      refine ⟨Cfg.ext rfl rfl (funext fun i ↦ ?_) rfl rfl, ?_, ?_⟩
      · by_cases hi : i = 0
        · subst hi
          simp [Action.apply, loadTape, hro]
        · simp [Action.apply, loadTape, hi]
      · simp [Action.apply, hro, h2]
      · have := signType_le_one (a.workTapes 0).2
        simp only [Action.apply_workTapePos]
        push_cast
        omega

/-- **Only the first random bits matter.** Let $M$ be a random-tape machine, $x$ an input, $w$ and
$v$ binary words and $t \le |w|$ a natural number. Then $M$ prints the same within $t$ steps with
$wv$ on its random tape as with $w$: the same word, or nothing in both cases.

Source: derived here. -/
theorem printWithin_append (M : RandomTapeTM k s) (x w v : List Bool) {t : ℕ}
    (ht : t ≤ w.length) : M.printWithin x (w ++ v) t = M.printWithin x w t := by
  have hr : ∀ i : ℤ, i < t → randomWordTape w i = randomWordTape (w ++ v) i := by
    intro i hi
    cases i with
    | ofNat i =>
      have : i < w.length := by
        have : (i : ℤ) < t := hi
        omega
      simp [randomWordTape, List.getElem?_append_left this]
    | negSucc i => rfl
  have h := (M.run_congr x hr t le_rfl).1
  unfold printWithin
  rw [h]
  rfl

/-! ### Printing a delimited block -/

/-- The machine that prints `p` on the input `1^|p| 0 p y`: it copies `1^|p|` to its work tape and
then prints one letter for each mark. -/
private def printBlock : RandomTapeTM 1 2 where
  start := 0
  transition q a v :=
    if q = 0 then
      if a = some true then ⟨1, ![(none, 0), (some (some true), 1)], none, some 0⟩
      else ⟨1, ![(none, 0), (none, -1)], none, some 1⟩
    else if v 1 = none then ⟨0, fun _ ↦ (none, 0), none, none⟩
      else ⟨1, ![(none, 0), (none, -1)], a, some 1⟩
  readOnly q a v := by split_ifs <;> rfl

/-- The configuration of `printBlock` with the input head on the letter `i` and the work head on the
cell `z`, when the work tape holds `m` marks. -/
private def blockCfg (X : List Bool) (r : ℤ → Bool) (q : Option (Fin 2)) (i m : ℕ) (z : ℤ)
    (o : List Bool) : Cfg 2 Bool (Fin 2) X :=
  ⟨q, ⟨min (i + 1) (X.length + 1), by omega⟩,
    ![fun i ↦ some (r i), tapeOfList (List.replicate m true)], ![0, z], o⟩

private theorem inputSymbol_blockCfg {X : List Bool} {r : ℤ → Bool} {q : Option (Fin 2)} {i m : ℕ}
    {z : ℤ} {o : List Bool} : (blockCfg X r q i m z o).inputSymbol = X[i]? := by
  by_cases h : i < X.length
  · rw [inputSymbolInner i (by simp [blockCfg]; omega) h, List.getElem?_eq_getElem h]
  · rw [inputSymbol_eq_none_of_boundary (Or.inr (by simp [blockCfg]; omega)),
      List.getElem?_eq_none (by omega)]

private theorem move_blockCfg {n i : ℕ} (h : min (i + 1) (n + 1) < n + 2) :
    moveInputPos (⟨min (i + 1) (n + 1), h⟩ : Fin (n + 2)) 1 =
      ⟨min (i + 1 + 1) (n + 1), by omega⟩ := by
  apply Fin.ext
  have h := val_moveInputPos_eq (⟨min (i + 1) (n + 1), h⟩ : Fin (n + 2)) 1
  simp only [SignType.coe_one] at h ⊢
  omega

/-- **Printing a delimited block.** There is a random-tape machine that, for all binary words $p$
and $y$, every binary word $w$ on its random tape and every natural number $t \ge 2|p| + 2$, prints
$p$ within $t$ steps on the input $1^{|p|} 0 p y$.

Source: derived here. -/
theorem exists_printBlock :
    ∃ M : RandomTapeTM 1 2, ∀ (p y w : List Bool) (t : ℕ), 2 * p.length + 2 ≤ t →
      M.printWithin (List.replicate p.length true ++ false :: (p ++ y)) w t = some p := by
  refine ⟨printBlock, fun p y w t ht ↦ ?_⟩
  set X := List.replicate p.length true ++ false :: (p ++ y) with hX
  set r := randomWordTape w with hr
  have h1 : ∀ j < p.length, X[j]? = some true := fun j hj ↦ by
    simp [hX, List.getElem?_append_left, hj]
  have h2 : X[p.length]? = some false := by simp [hX]
  have h3 : ∀ i < p.length, X[p.length + 1 + i]? = p[i]? := fun i hi ↦ by
    rw [hX, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show p.length + 1 + i - p.length = i + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left hi]
  have hstep : ∀ {q : Fin 2} {i m : ℕ} {z : ℤ} {o : List Bool},
      MultiTapeTM.stepWith printBlock.transition (blockCfg X r (some q) i m z o) =
        (printBlock.transition q X[i]? (blockCfg X r (some q) i m z o).workTapeSymbols).apply
          (blockCfg X r (some q) i m z o) := fun {q i m z o} ↦ by
    rw [← inputSymbol_blockCfg (q := some q) (r := r) (m := m) (z := z) (o := o)]
    rfl
  have hread : ∀ i ≤ p.length, printBlock.run X r i = blockCfg X r (some 0) i i i [] := by
    intro i hi
    induction i with
    | zero =>
      refine Cfg.ext rfl ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_) rfl
      · apply Fin.ext
        simp [run, loadTape, blockCfg]
      · fin_cases j <;> simp [run, loadTape, blockCfg]
      · fin_cases j <;> simp [run, loadTape, blockCfg]
    | succ i ih =>
      rw [run_succ, ih (by omega), hstep, h1 i (by omega)]
      simp only [printBlock, ite_true]
      refine Cfg.ext rfl (move_blockCfg _) (funext fun j ↦ ?_) (funext fun j ↦ ?_) rfl
      · fin_cases j
        · rfl
        · simp [Action.apply, blockCfg, List.replicate_succ', tapeOfList_append_single]
      · fin_cases j <;> simp [Action.apply, blockCfg]
  have hprint : ∀ i ≤ p.length, printBlock.run X r (p.length + 1 + i) =
      blockCfg X r (some 1) (p.length + 1 + i) p.length ((p.length : ℤ) - 1 - i) (p.take i) := by
    intro i hi
    induction i with
    | zero =>
      rw [add_zero, run_succ, hread _ le_rfl, hstep, h2]
      simp only [printBlock, ite_true, Option.some.injEq, Bool.false_eq_true, ite_false]
      refine Cfg.ext rfl (move_blockCfg _) (funext fun j ↦ ?_) (funext fun j ↦ ?_) rfl
      · fin_cases j <;> simp [Action.apply, blockCfg]
      · fin_cases j <;> simp [Action.apply, blockCfg, sub_eq_add_neg]
    | succ i ih =>
      have hz : tapeOfList (List.replicate p.length true) ((p.length : ℤ) - 1 - i) ≠ none := by
        rw [Ne, tapeOfList_eq_none_iff, List.length_replicate]
        omega
      rw [← add_assoc, run_succ, ih (by omega), hstep, h3 i (by omega)]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      refine Cfg.ext rfl (move_blockCfg _) (funext fun j ↦ ?_) (funext fun j ↦ ?_) ?_
      · fin_cases j <;> simp [Action.apply, blockCfg]
      · fin_cases j
        · simp [Action.apply, blockCfg]
        · simp [Action.apply, blockCfg]
          ring
      · rw [List.take_add_one]
        rfl
  refine printWithin_mono ht (printWithin_eq_some_iff.2 ?_)
  have hz : tapeOfList (List.replicate p.length true) ((p.length : ℤ) - 1 - p.length) = none := by
    rw [tapeOfList_eq_none_iff]
    omega
  rw [show 2 * p.length + 2 = p.length + 1 + p.length + 1 by ring, run_succ, hprint _ le_rfl, hstep]
  refine Eq.mpr (congrArg (fun a : Action 2 Bool (Fin 2) ↦ (a.apply _).Halted ∧
    (a.apply _).output = p) (ite_eq_left hz)) ?_
  simp [Action.apply, blockCfg, Cfg.Halted]

end Cslib.Turing.RandomTapeTM
