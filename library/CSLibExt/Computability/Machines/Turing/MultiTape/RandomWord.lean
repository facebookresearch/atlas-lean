/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Mathlib.Computability.Primrec.List

/-!
# Random-tape machines on a finite random word

`Cslib.Turing.RandomTapeTM` is a finite binary machine with a read-only input tape, a read-only
random tape, `k` work tapes and a write-only output. Its runs in `MultiTape/RandomTape.lean` take
an infinite random tape. Here the random tape holds a finite binary word `w` on its cells
`0, …, |w| - 1` and blanks on all others (CSLib's `Turing.tapeOfList`), as time-bounded complexity
measures need: a run of `t` steps cannot read more than the first `t` bits of `w`.

## Main definitions

- `RandomTapeTM.runWord`: the run on a finite random word.
- `RandomTapeTM.outputWithin`: the output word, if the machine has halted within `t` steps.
- `RandomTapeTM.toBlankTM`: the deterministic machine with a blank random tape.
- `RandomTapeTM.ignoreRandom`: the machine that never looks at its random tape.

## Main results

- `RandomTapeTM.outputWithin_mono`: outputs persist under longer time bounds.
- `RandomTapeTM.outputWithin_congr`: within `t` steps only the first `t` cells of the input and of
  the random word matter.
- `RandomTapeTM.outputWithin_nil_eq_some_iff`: on the empty random word the machine is
  `toBlankTM`.
- `RandomTapeTM.outputWithin_ignoreRandom`: `ignoreRandom` runs as if the random word were empty.
- `RandomTapeTM.primrec_outputWithin`: the time-bounded output is primitive recursive in the
  input, the random word and the time bound.
-/

@[expose] public section

open _root_.Turing

namespace Cslib.Turing.RandomTapeTM

variable {k s : ℕ} (M : RandomTapeTM k s) {x : List Bool}

/-! ### Runs on a finite random word -/

/-- **Running a machine on a finite random word.** The configuration of the random-tape machine
$M$ after $t$ transitions on input $x$, when its random tape holds the binary word $w$ on the
cells $0, \dots, |w| - 1$ and blanks elsewhere. At the start the random head is on cell $0$, every
ordinary work tape is blank and the output is empty. A halted configuration stays fixed.

Source: derived here. -/
noncomputable def runWord (x w : List Bool) (t : ℕ) : Cfg (k + 1) Bool (Fin s) x :=
  (_root_.Turing.MultiTapeTM.ofTr M.start M.transition).runFrom
    (wordsCfg x (some M.start) (Function.update (fun _ ↦ []) 0 w) []) t

/-- **Output within a time bound.** For a random-tape machine $M$, an input $x$, a random word $w$
and a natural number $t$: the output word of $M$ if its run on $x$ with $w$ on the random tape has
halted after $t$ transitions, and no value otherwise.

Source: derived here. -/
noncomputable def outputWithin (x w : List Bool) (t : ℕ) : Option (List Bool) :=
  match (M.runWord x w t).state with
  | none => some (M.runWord x w t).output
  | some _ => none

/-- **Reading off the output within a time bound.** For a random-tape machine $M$, an input $x$, a
random word $w$, a natural number $t$ and a word $o$: the output of $M$ on $x$ and $w$ within $t$
steps is $o$ if and only if the run has halted after $t$ transitions and its output word is $o$.

Source: derived here. -/
theorem outputWithin_eq_some_iff {w o : List Bool} {t : ℕ} :
    M.outputWithin x w t = some o ↔ (M.runWord x w t).Halted ∧ (M.runWord x w t).output = o := by
  unfold outputWithin
  cases h : (M.runWord x w t).state <;> simp [Cfg.Halted, h]

/-- **Outputs persist.** Let $t \le t'$ be natural numbers. If a random-tape machine outputs $o$
within $t$ steps on input $x$ and random word $w$, then it outputs $o$ within $t'$ steps on the
same $x$ and $w$.

Source: derived here. -/
theorem outputWithin_mono {w o : List Bool} {t t' : ℕ} (htt' : t ≤ t')
    (h : M.outputWithin x w t = some o) : M.outputWithin x w t' = some o := by
  rw [outputWithin_eq_some_iff] at h ⊢
  have he : M.runWord x w t' = M.runWord x w t :=
    _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ htt' h.1
  rwa [he]

/-- **The machine with a blank random tape.** The deterministic multi-tape machine with $k + 1$
work tapes that has the start state and the transition table of the random-tape machine $M$. Its
runs start with all work tapes blank, the random tape included.

Source: derived here. -/
def toBlankTM : MultiTapeTM (k + 1) Bool (Fin s) := .ofTr M.start M.transition

/-- **The empty random word is a blank random tape.** For a random-tape machine $M$, an input $x$, a
natural number $t$ and a word $o$: on the empty random word $M$ outputs $o$ within $t$ steps if and
only if the deterministic machine with a blank random tape computes $o$ on $x$ and runs in time
$t$ on $x$.

Source: derived here. -/
theorem outputWithin_nil_eq_some_iff {o : List Bool} {t : ℕ} :
    M.outputWithin x [] t = some o ↔
      M.toBlankTM.Computes x o ∧ M.toBlankTM.RunsInTime x t := by
  have h0 : wordsCfg x (some M.start) (Function.update (fun _ : Fin (k + 1) ↦ []) 0 []) [] =
      M.toBlankTM.initCfg x := by
    simp [wordsCfg, MultiTapeNTM.initCfg, toBlankTM]
  have hrun : M.runWord x [] t = M.toBlankTM.runFrom (M.toBlankTM.initCfg x) t := by
    rw [runWord, h0, toBlankTM]
  rw [outputWithin_eq_some_iff, hrun, MultiTapeTM.runsInTime_iff_halted]
  constructor
  · rintro ⟨hh, ho⟩
    exact ⟨⟨t, hh, ho⟩, hh⟩
  · rintro ⟨hc, hh⟩
    exact ⟨hh, MultiTapeTM.computes_unique ⟨t, hh, rfl⟩ hc⟩

/-- **The machine that ignores its random tape.** The random-tape machine that acts in every state
as $M$ does when it reads a blank on its random tape, whatever its own random tape holds.

Source: derived here. -/
def ignoreRandom : RandomTapeTM k s where
  start := M.start
  transition q a v := M.transition q a (Function.update v 0 none)
  readOnly _ _ _ := M.readOnly _ _ _

/-! ### An explicit evaluator

The type of a CSLib configuration depends on the input, and its tapes are functions. The clocked
evaluator `Cslib.Turing.MultiTapeTM.Code.evalSteps` avoids both but starts on blank tapes, so it
cannot hold a random word. The evaluator below keeps, for each auxiliary tape, the head position
and the list of all writes, latest first; the random word is looked up and not stored. -/

section Evaluator

/-- State, input head, and for each auxiliary tape its head and its writes; then the output. -/
private abbrev EvalCfg (k s : ℕ) : Type :=
  Option (Fin s) × ℕ × (Fin (k + 1) → ℤ × List (ℤ × Option Bool)) × List Bool

private def inputCell (x : List Bool) (n : ℕ) : Option Bool := if n = 0 then none else x[n - 1]?

/-- The latest symbol written in cell `z`, or the blank. -/
private def cellOf (T : ℤ × List (ℤ × Option Bool)) (z : ℤ) : Option Bool :=
  (T.2.lookup z).getD none

private def readCells (w : List Bool) (T : Fin (k + 1) → ℤ × List (ℤ × Option Bool)) :
    Fin (k + 1) → Option Bool :=
  fun i ↦ if i = 0 then tapeOfList w (T i).1 else cellOf (T i) (T i).1

/-- The input head after a move `m` from position `p` on an input of length `n`. -/
private def moveInput (n p : ℕ) (m : SignType) : ℕ :=
  min (n + 1) (p + (if m = 1 then 1 else 0) - (if m = -1 then 1 else 0))

private def tapeAct (a : Option (Option Bool) × SignType) (T : ℤ × List (ℤ × Option Bool)) :
    ℤ × List (ℤ × Option Bool) :=
  (T.1 + (a.2 : ℤ), match a.1 with
    | none => T.2
    | some b => (T.1, b) :: T.2)

private def evalAct (n : ℕ) (a : Action (k + 1) Bool (Fin s)) (e : EvalCfg k s) : EvalCfg k s :=
  (a.state, moveInput n e.2.1 a.inputTape, fun i ↦ tapeAct (a.workTapes i) (e.2.2.1 i),
    e.2.2.2 ++ a.output.toList)

private def evalStep (x w : List Bool) (e : EvalCfg k s) : EvalCfg k s :=
  match e.1 with
  | none => e
  | some q => evalAct x.length (M.transition q (inputCell x e.2.1) (readCells w e.2.2.1)) e

private def evalInit : EvalCfg k s := (some M.start, 1, fun _ ↦ (0, []), [])

private def evalOut (e : EvalCfg k s) : Option (List Bool) :=
  match e.1 with
  | none => some e.2.2.2
  | some _ => none

/-- The explicit configuration `e` describes the configuration `c`, with `w` on the random tape. -/
private structure Describes (w : List Bool) (e : EvalCfg k s)
    (c : Cfg (k + 1) Bool (Fin s) x) : Prop where
  state : e.1 = c.state
  pos : e.2.1 = c.inputPos.val
  heads : ∀ i, (e.2.2.1 i).1 = c.workTapePos i
  random : c.workTapes 0 = tapeOfList w
  cells : ∀ i, i ≠ 0 → ∀ z, c.workTapes i z = cellOf (e.2.2.1 i) z
  out : e.2.2.2 = c.output

private theorem inputSymbol_eq (c : Cfg (k + 1) Bool (Fin s) x) :
    c.inputSymbol = inputCell x c.inputPos.val := by
  have hlt := c.inputPos.isLt
  unfold inputCell
  split_ifs with h0
  · exact inputSymbol_eq_none_of_boundary (Or.inl h0)
  · by_cases h1 : c.inputPos.val = x.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr h1), h1]
      simp
    · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega),
        List.getElem?_eq_getElem (by omega)]

private theorem moveInput_eq {n : ℕ} (p : Fin (n + 2)) (m : SignType) :
    moveInput n p.val m = (moveInputPos p m).val := by
  have hv := val_moveInputPos_eq p m
  have hlt := p.isLt
  unfold moveInput
  cases m <;> simp [SignType.cast] at hv ⊢ <;> omega

private theorem Describes.step {w : List Bool} {e : EvalCfg k s} {c : Cfg (k + 1) Bool (Fin s) x}
    (h : Describes w e c) :
    Describes w (M.evalStep x w e) (MultiTapeTM.stepWith M.transition c) := by
  unfold evalStep MultiTapeTM.stepWith
  rw [← h.state]
  cases hq : e.1 with
  | none => exact h
  | some q =>
    have hreads : c.workTapeSymbols = readCells w e.2.2.1 := by
      funext i
      unfold Cfg.workTapeSymbols readCells
      split_ifs with hi
      · subst hi
        rw [h.random, h.heads]
      · rw [h.cells i hi, h.heads]
    simp only [inputSymbol_eq, ← h.pos, hreads]
    have hro := M.readOnly q (inputCell x e.2.1) (readCells w e.2.2.1)
    generalize M.transition q (inputCell x e.2.1) (readCells w e.2.2.1) = a at hro ⊢
    refine ⟨rfl, ?_, fun i ↦ ?_, ?_, fun i hi z ↦ ?_, ?_⟩
    · simp only [evalAct, Action.apply_inputPos, h.pos]
      exact moveInput_eq _ _
    · simp [evalAct, tapeAct, Action.apply_workTapePos, h.heads]
    · simp [Action.apply_workTapes, hro, h.random]
    · simp only [evalAct, tapeAct, Action.apply_workTapes]
      cases (a.workTapes i).1 with
      | none => exact h.cells i hi z
      | some b =>
        simp only [cellOf, List.lookup_cons, h.heads]
        by_cases hz : z = c.workTapePos i
        · subst hz
          simp
        · have hb : (z == c.workTapePos i) = false := by simpa using hz
          rw [Function.update_of_ne hz, hb]
          exact h.cells i hi z
    · simp [evalAct, Action.apply_output, h.out]

private theorem outputWithin_eq_eval (x w : List Bool) (t : ℕ) :
    M.outputWithin x w t = evalOut ((M.evalStep x w)^[t] M.evalInit) := by
  have h : Describes w ((M.evalStep x w)^[t] M.evalInit) (M.runWord x w t) := by
    rw [runWord, MultiTapeTM.runFrom_ofTr]
    induction t with
    | zero =>
      refine ⟨rfl, rfl, fun _ ↦ rfl, ?_, fun i hi z ↦ ?_, rfl⟩
      · simp [wordsCfg]
      · simp [wordsCfg, hi, cellOf, evalInit]
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.step M
  unfold outputWithin evalOut
  rw [h.state, h.out]

end Evaluator

/-! ### Only the first cells matter -/

private theorem length_min_eq {x x' : List Bool} {n : ℕ} (h : ∀ i < n, x[i]? = x'[i]?) :
    min x.length n = min x'.length n := by
  have key : ∀ {u v : List Bool}, (∀ i < n, u[i]? = v[i]?) → min v.length n ≤ min u.length n := by
    intro u v h
    by_cases hu : u.length < n
    · have hv := h _ hu
      rw [List.getElem?_eq_none le_rfl] at hv
      have := List.getElem?_eq_none_iff.1 hv.symm
      omega
    · omega
  exact le_antisymm (key fun i hi ↦ (h i hi).symm) (key h)

private theorem iterate_evalStep_congr {x x' w w' : List Bool} {n : ℕ}
    (hx : ∀ i < n, x[i]? = x'[i]?) (hw : ∀ i < n, w[i]? = w'[i]?) (m : ℕ) (hm : m ≤ n) :
    (M.evalStep x w)^[m] M.evalInit = (M.evalStep x' w')^[m] M.evalInit ∧
      ((M.evalStep x w)^[m] M.evalInit).2.1 ≤ m + 1 ∧
      (((M.evalStep x w)^[m] M.evalInit).2.2.1 0).1 ≤ m := by
  induction m with
  | zero => exact ⟨rfl, le_rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨he, hp, hh⟩ := ih (by omega)
    simp only [Function.iterate_succ_apply']
    rw [← he]
    generalize (M.evalStep x w)^[m] M.evalInit = e at hp hh ⊢
    have hlen := length_min_eq hx
    have hin : inputCell x e.2.1 = inputCell x' e.2.1 := by
      unfold inputCell
      split_ifs with h0
      · rfl
      · exact hx _ (by omega)
    have hrd : readCells w e.2.2.1 = readCells w' e.2.2.1 := by
      funext i
      unfold readCells
      split_ifs with hi
      · subst hi
        generalize (e.2.2.1 0).1 = z at hh ⊢
        cases z with
        | ofNat n => exact hw n (by simp only [Int.ofNat_eq_natCast] at hh; omega)
        | negSucc n => rfl
      · rfl
    have hmv : ∀ d, moveInput x.length e.2.1 d = moveInput x'.length e.2.1 d := by
      intro d
      unfold moveInput
      split_ifs <;> omega
    unfold evalStep
    rw [hin, hrd]
    cases e.1 with
    | none =>
      dsimp only
      exact ⟨rfl, by omega, by push_cast; omega⟩
    | some q =>
      simp only [evalAct, hmv, true_and]
      refine ⟨?_, ?_⟩
      · unfold moveInput
        split_ifs <;> omega
      · have hd : ∀ d : SignType, (d : ℤ) ≤ 1 := by decide
        have := hd (((M.transition q (inputCell x' e.2.1) (readCells w' e.2.2.1)).workTapes 0).2)
        simp only [tapeAct]
        push_cast
        omega

/-- **Only the first cells matter.** Let $t$ be a natural number, let $x$ and $x'$ be inputs that
agree in their first $t$ cells, and let $w$ and $w'$ be random words that agree in their first $t$
cells, where a cell beyond the end of a word is blank. Then a random-tape machine has the same
output within $t$ steps on $x$ and $w$ as on $x'$ and $w'$: both runs halt within $t$ steps with
the same output, or neither run halts within $t$ steps.

Source: derived here. -/
theorem outputWithin_congr {x x' w w' : List Bool} {t : ℕ} (hx : ∀ i < t, x[i]? = x'[i]?)
    (hw : ∀ i < t, w[i]? = w'[i]?) : M.outputWithin x w t = M.outputWithin x' w' t := by
  rw [outputWithin_eq_eval, outputWithin_eq_eval,
    (M.iterate_evalStep_congr hx hw t le_rfl).1]

/-- **Ignoring the random tape.** For a random-tape machine $M$, an input $x$, a random word $w$ and
a natural number $t$, the machine that ignores its random tape has on $x$ and $w$ the output
within $t$ steps that $M$ has on $x$ and the empty random word.

Source: derived here. -/
theorem outputWithin_ignoreRandom (x w : List Bool) (t : ℕ) :
    M.ignoreRandom.outputWithin x w t = M.outputWithin x [] t := by
  have hstep : M.ignoreRandom.evalStep x w = M.evalStep x [] := by
    funext e
    have hrd : Function.update (readCells w e.2.2.1) 0 none = readCells [] e.2.2.1 := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [readCells]
      · simp [readCells, hi]
    unfold evalStep
    cases e.1 with
    | none => rfl
    | some q => simp only [ignoreRandom, hrd]
  rw [outputWithin_eq_eval, outputWithin_eq_eval, hstep]
  rfl

/-! ### The output is primitive recursive -/

section Primrec

variable {α κ σ : Type*} [Primcodable α] [Primcodable κ] [Primcodable σ]

/-- A function of two arguments is primitive recursive when the first ranges over a finite type
and every function of the second obtained by fixing it is primitive recursive. -/
private theorem primrec₂_of_finite [Finite κ] {f : κ → α → σ} (h : ∀ i, Primrec (f i)) :
    Primrec₂ f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hf : Primrec₂ fun (i : Fin n) (a : α) ↦ f (e.symm i) a :=
    Primrec.fin_curry₁.2 fun i ↦ h (e.symm i)
  exact (hf.comp ((Primrec.dom_finite e).comp Primrec.fst) Primrec.snd).of_eq fun p ↦ by simp

private theorem primrec_pi {n : ℕ} {f : α → Fin n → σ} (h : ∀ i, Primrec fun a ↦ f a i) :
    Primrec f :=
  Primrec.fin_curry.2 ((primrec₂_of_finite h).comp Primrec.snd Primrec.fst)

private theorem primrec_int_succ : Primrec fun z : ℤ ↦ z + 1 := by
  refine Primrec.encode_iff.1 ((Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_add.comp Primrec.encode (Primrec.const 2))
    (Primrec.nat_sub.comp Primrec.encode (Primrec.const 2))).of_eq fun z ↦ ?_)
  cases z with
  | ofNat n =>
    change (if 2 * n % 2 = 0 then 2 * n + 2 else 2 * n - 2) = 2 * (n + 1)
    split_ifs <;> omega
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (if (2 * (n + 1) + 1) % 2 = 0 then 2 * (n + 1) + 1 + 2 else 2 * (n + 1) + 1 - 2) =
        2 * n + 1
      split_ifs <;> omega

private theorem primrec_int_pred : Primrec fun z : ℤ ↦ z + -1 := by
  refine Primrec.encode_iff.1 ((Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_sub.comp Primrec.encode (Primrec.const 2)))
    (Primrec.nat_add.comp Primrec.encode (Primrec.const 2))).of_eq fun z ↦ ?_)
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n + 1) + -1 = Int.ofNat n by simp only [Int.ofNat_eq_natCast]; omega]
      change (if 2 * (n + 1) % 2 = 0 then
        (if 2 * (n + 1) = 0 then 1 else 2 * (n + 1) - 2) else 2 * (n + 1) + 2) = 2 * n
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      omega
  | negSucc n =>
    change (if (2 * n + 1) % 2 = 0 then
      (if 2 * n + 1 = 0 then 1 else 2 * n + 1 - 2) else 2 * n + 1 + 2) = 2 * (n + 1) + 1
    split_ifs <;> omega

private theorem primrec_tapeOfList : Primrec₂ (tapeOfList (Symbol := Bool)) := by
  have he : Primrec fun p : List Bool × ℤ ↦ Encodable.encode p.2 :=
    Primrec.encode.comp Primrec.snd
  refine (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2)) (Primrec.const 0))
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.nat_div.comp he (Primrec.const 2)))
    (Primrec.const none)).of_eq fun p ↦ ?_
  obtain ⟨w, z⟩ := p
  cases z with
  | ofNat n =>
    change (if 2 * n % 2 = 0 then w[2 * n / 2]? else none) = w[n]?
    simp
  | negSucc n =>
    change (if (2 * n + 1) % 2 = 0 then w[(2 * n + 1) / 2]? else none) = none
    rw [ite_eq_right (by omega)]

private theorem primrec_tapeAct (a : Option (Option Bool) × SignType) : Primrec (tapeAct a) := by
  have hmove : Primrec fun T : ℤ × List (ℤ × Option Bool) ↦ T.1 + (a.2 : ℤ) := by
    rcases a.2 with _ | _ | _
    · exact Primrec.fst.of_eq fun T ↦ by simp [SignType.cast]
    · exact (primrec_int_pred.comp Primrec.fst).of_eq fun T ↦ by simp [SignType.cast]
    · exact (primrec_int_succ.comp Primrec.fst).of_eq fun T ↦ by simp [SignType.cast]
  unfold tapeAct
  refine hmove.pair ?_
  cases a.1 with
  | none => exact Primrec.snd
  | some b => exact Primrec.list_cons.comp (Primrec.fst.pair (Primrec.const b)) Primrec.snd

private theorem primrec_evalAct (a : Action (k + 1) Bool (Fin s)) :
    Primrec fun p : ℕ × EvalCfg k s ↦ evalAct p.1 a p.2 := by
  have hpos : Primrec fun p : ℕ × EvalCfg k s ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have htapes : Primrec fun p : ℕ × EvalCfg k s ↦ p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hout : Primrec fun p : ℕ × EvalCfg k s ↦ p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.const _).pair (Primrec.pair ?_ (Primrec.pair (primrec_pi fun i ↦ ?_) ?_))
  · exact Primrec.nat_min.comp (Primrec.succ.comp Primrec.fst)
      (Primrec.nat_sub.comp (Primrec.nat_add.comp hpos (Primrec.const _)) (Primrec.const _))
  · exact (primrec_tapeAct _).comp (Primrec.fin_app.comp htapes (Primrec.const i))
  · exact Primrec.list_append.comp hout (Primrec.const _)

private theorem primrec_evalStep :
    Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦ M.evalStep p.1.1 p.1.2 p.2 := by
  have hx : Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦ p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hw : Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦ p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have he : Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦ p.2 := Primrec.snd
  have hin : Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦
      inputCell p.1.1 p.2.2.1 := by
    have hp : Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦ p.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp he)
    exact Primrec.ite (Primrec.eq.comp hp (Primrec.const 0)) (Primrec.const none)
      (Primrec.list_getElem?.comp hx (Primrec.nat_sub.comp hp (Primrec.const 1)))
  have hrd : Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦
      readCells p.1.2 p.2.2.2.1 := by
    refine primrec_pi fun i ↦ ?_
    have hT : Primrec fun p : (List Bool × List Bool) × EvalCfg k s ↦ p.2.2.2.1 i :=
      Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he)))
        (Primrec.const i)
    unfold readCells
    split_ifs
    · exact primrec_tapeOfList.comp hw (Primrec.fst.comp hT)
    · exact Primrec.option_getD.comp (Primrec.listLookup.comp (Primrec.fst.comp hT)
        (Primrec.snd.comp hT)) (Primrec.const none)
  have hact : Primrec₂ fun (key : Fin s × Option Bool × (Fin (k + 1) → Option Bool))
      (p : ℕ × EvalCfg k s) ↦ evalAct p.1 (M.transition key.1 key.2.1 key.2.2) p.2 :=
    primrec₂_of_finite fun _ ↦ primrec_evalAct _
  refine (Primrec.option_casesOn (Primrec.fst.comp he) he
    (hact.comp (Primrec.snd.pair ((hin.comp Primrec.fst).pair (hrd.comp Primrec.fst)))
      ((Primrec.list_length.comp (hx.comp Primrec.fst)).pair
        (he.comp Primrec.fst))).to₂).of_eq fun p ↦ ?_
  unfold evalStep
  cases p.2.1 <;> rfl

/-- **The time-bounded output is primitive recursive.** For a fixed random-tape machine, the
function that sends an input $x$, a random word $w$ and a natural number $t$ to the output within
$t$ steps, or to no value when the machine has not halted after $t$ steps, is primitive
recursive.

Source: derived here. -/
theorem primrec_outputWithin :
    Primrec fun q : (List Bool × List Bool) × ℕ ↦ M.outputWithin q.1.1 q.1.2 q.2 := by
  have hit : Primrec fun q : (List Bool × List Bool) × ℕ ↦
      (M.evalStep q.1.1 q.1.2)^[q.2] M.evalInit :=
    Primrec.nat_iterate Primrec.snd (Primrec.const _)
      (M.primrec_evalStep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  refine (Primrec.option_casesOn (Primrec.fst.comp hit)
    (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hit))))
    (Primrec.const none).to₂).of_eq fun q ↦ ?_
  rw [outputWithin_eq_eval]
  unfold evalOut
  cases ((M.evalStep q.1.1 q.1.2)^[q.2] M.evalInit).1 <;> rfl

end Primrec

end Cslib.Turing.RandomTapeTM
