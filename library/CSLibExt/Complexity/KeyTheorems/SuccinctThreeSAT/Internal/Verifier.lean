/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Machines.Turing.SingleTape.PolyTime
import CSLibExt.Computability.Machines.Turing.SingleTape.TapeView

/-!
# Problems with exponentially long witnesses are in NEXP

`mem_NEXP_of_verifier`: a problem is in `NEXP` if its yes-instances `x` are the words for which some
word `w` of length `witnessLength |x|`, which is at least `2 ^ |x|`, makes a predicate in `P` true
of `delimit x ++ w`.

The machine (`machine`) has one binary work tape that holds a counter of `|x|` digits, and one for
every symbol of a single-tape machine for the predicate, which tells the cells that hold this
symbol (`conf`).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes

/-! ### The length of a witness -/

-- The number of steps in which the counter of `j` digits runs through its values.
@[expose] public def witnessLength : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * witnessLength j + j + 3

private theorem witnessLength_add (j : ℕ) : witnessLength j + j + 4 = 4 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [witnessLength, Nat.pow_succ]
    omega

public theorem two_pow_le_witnessLength {j : ℕ} (hj : 1 ≤ j) : 2 ^ j ≤ witnessLength j := by
  have h := witnessLength_add j
  have h₁ : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h₂ : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
  omega

/-! ### The machine -/

section Machine

open Turing Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- The states: the counter is increased (`inc`) or its head returns to the first digit (`ret`),
the input is copied (`bit`, `one`), the machine for the predicate runs (`sim`), and its answer is
given (`out`). -/
private inductive St (Q : Type)
  | inc | ret | bit | one | sim (q : Q) | out

private instance instFiniteSt {Q : Type} [Finite Q] : Finite (St Q) :=
  Finite.of_injective (β := Option Q × Fin 6)
    (fun | .inc => (none, 0) | .ret => (none, 1) | .bit => (none, 2) | .one => (none, 3)
         | .sim q => (some q, 4) | .out => (none, 5))
    fun s s' h => by cases s <;> cases s' <;> simp_all

/-- What the machine does in one step. -/
private structure Instr (Symbol Q : Type) where
  /-- The next state. -/
  st : Option (St Q)
  /-- The move of the input head and of the head of the counter. -/
  inp : SignType
  /-- The digit written on the counter. -/
  digit : Option Bool
  /-- The symbol written on the simulated tape. -/
  sym : Option Symbol
  /-- The move of the head of the simulated tape. -/
  dir : Option Dir
  /-- The output. -/
  out : Option Bool

/-- The state in which the machine for the predicate is simulated. -/
private def simSt {Q : Type} : Option Q → St Q
  | some q => .sim q
  | none => .out

/-- The program, for the guessed bit `b`, the state, the scanned symbol of the input, the scanned
digit of the counter and the scanned symbol of the simulated tape. -/
private def prog (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) [DecidableEq Symbol] (b : Bool) :
    St tm.State → Option Bool → Option Bool → Option Symbol → Instr Symbol tm.State
  | .inc, some _, some true, _ => ⟨some .inc, 1, none, some (ι b), some .left, none⟩
  | .inc, some _, _, _ => ⟨some .ret, -1, some true, some (ι b), some .left, none⟩
  | .inc, none, c, _ => ⟨some .bit, -1, c, some (ι false), some .left, none⟩
  | .ret, some _, c, _ => ⟨some .ret, -1, c, some (ι b), some .left, none⟩
  | .ret, none, c, _ => ⟨some .inc, 1, c, some (ι b), some .left, none⟩
  | .bit, some a, c, _ => ⟨some .one, 0, c, some (ι a), some .left, none⟩
  | .bit, none, c, r => ⟨some (.sim tm.q₀), 0, c, r, some .right, none⟩
  | .one, _, c, _ => ⟨some .bit, -1, c, some (ι true), some .left, none⟩
  | .sim q, _, c, r => ⟨some (simSt (tm.tr q r).2), 0, c, (tm.tr q r).1.symbol,
      (tm.tr q r).1.movement, none⟩
  | .out, _, c, r => ⟨none, 0, c, r, none, some (decide (r = some (ι true)))⟩

/-- The move of a head as a sign. -/
private def sign : Option Dir → SignType
  | none => 0
  | some .left => -1
  | some .right => 1

private theorem cast_sign (d : Option Dir) : ((sign d).cast : ℤ) = BiTape.optionMoveOffset d := by
  rcases d with _ | _ | _ <;> simp [sign, BiTape.optionMoveOffset, SignType.cast]

variable {k : ℕ} (e : Option Symbol ≃ Fin k)

/-- The action of an instruction on the work tapes: tape `e none` is the counter, and tape
`e (some s)` tells which cells of the simulated tape hold `s`. -/
private def toAction [DecidableEq Symbol] {Q : Type} (i : Instr Symbol Q) :
    Action k Bool (St Q) where
  inputTape := i.inp
  workTapes j := (e.symm j).elim (some i.digit, i.inp)
    fun s => (some (if i.sym = some s then some true else none), sign i.dir)
  output := i.out
  state := i.st

open Classical in
/-- The symbol of the simulated tape that the heads scan. -/
private noncomputable def scan (w : Fin k → Option Bool) : Option Symbol :=
  if h : ∃ s, w (e (some s)) = some true then some h.choose else none

variable (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)

section

variable [DecidableEq Symbol]

/-- The nondeterministic machine. -/
private noncomputable def machine : MultiTapeNTM k Bool (St tm.State) where
  q₀ := .inc
  Tr q a w act := ∃ b, act = toAction e (prog tm ι b q a (w (e none)) (scan e w))

variable {x : List Bool}

/-- One step of the machine with the guessed bit `b`. -/
private noncomputable def next (b : Bool) (c : Cfg k Bool (St tm.State) x) :
    Cfg k Bool (St tm.State) x :=
  c.state.elim c fun q => (toAction e
    (prog tm ι b q c.inputSymbol (c.workTapeSymbols (e none)) (scan e c.workTapeSymbols))).apply c

/-- The configuration after the steps with the guessed bits `l`. -/
private noncomputable def runs (l : List Bool) (c : Cfg k Bool (St tm.State) x) :
    Cfg k Bool (St tm.State) x :=
  l.foldl (fun c b => next e tm ι b c) c

private theorem step_iff_next {c c' : Cfg k Bool (St tm.State) x} :
    (machine e tm ι).Step c c' ↔ ∃ b, c' = next e tm ι b c := by
  cases h : c.state with
  | none =>
    rw [MultiTapeNTM.step_of_halt h]
    simp [next, h]
  | some q =>
    simp only [MultiTapeNTM.Step, h, next, Option.elim_some, machine]
    exact ⟨fun ⟨_, ⟨b, hb⟩, hc⟩ => ⟨b, hb ▸ hc⟩, fun ⟨b, hc⟩ => ⟨_, ⟨b, rfl⟩, hc⟩⟩

private theorem runs_append (l l' : List Bool) (c : Cfg k Bool (St tm.State) x) :
    runs e tm ι (l ++ l') c = runs e tm ι l' (runs e tm ι l c) :=
  List.foldl_append

private theorem runs_cons (b : Bool) (l : List Bool) (c : Cfg k Bool (St tm.State) x) :
    runs e tm ι (b :: l) c = runs e tm ι l (next e tm ι b c) := rfl

private theorem runs_of_halted {c : Cfg k Bool (St tm.State) x} (h : c.Halted) (l : List Bool) :
    runs e tm ι l c = c := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : next e tm ι b c = c := by simp [next, show c.state = none from h]
    rw [runs_cons, hb, ih]

-- The computation paths are the runs of the lists of guessed bits.
private theorem exists_runs_of_path (p : (machine e tm ι).RunPath x) :
    ∃ l : List Bool, l.length = p.length ∧ p.last = runs e tm ι l p.head := by
  induction p using RelSeries.inductionOn' with
  | singleton c => exact ⟨[], rfl, rfl⟩
  | snoc p c hc ih =>
    obtain ⟨l, hl, h⟩ := ih
    obtain ⟨b, hb⟩ := (step_iff_next e tm ι).mp hc
    refine ⟨l ++ [b], by simp [hl], ?_⟩
    rw [RelSeries.last_snoc, RelSeries.head_snoc, runs_append, ← h, hb]
    rfl

private theorem exists_path_of_runs (l : List Bool) : ∃ p : (machine e tm ι).ComputationPath x,
    p.last = runs e tm ι l ((machine e tm ι).initCfg x) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨RelSeries.singleton _ _, rfl⟩, rfl⟩
  | append_singleton l b ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨⟨p.toRunPath.snoc (next e tm ι b p.last) ((step_iff_next e tm ι).mpr ⟨b, rfl⟩), ?_⟩, ?_⟩
    · rw [RelSeries.head_snoc]
      exact p.head_eq
    · rw [RelSeries.last_snoc, runs_append, ← hp]
      rfl

/-! ### Configurations -/

/-- The symbol of the input at position `p` of the input head. -/
private def inAt (x : List Bool) : ℕ → Option Bool
  | 0 => none
  | p + 1 => x[p]?

/-- The configuration with the state `st`, the input head at position `p`, the digits `C` of the
counter, the simulated tape `t` with its head at cell `z`, and the output `o`. The digit scanned
is the one of the scanned symbol of the input. -/
private def conf (x : List Bool) (st : Option (St tm.State)) (p : ℕ) (C : ℤ → Option Bool)
    (t : BiTape Symbol) (z : ℤ) (o : List Bool) : Cfg k Bool (St tm.State) x where
  state := st
  inputPos := ⟨min p (x.length + 1), by omega⟩
  workTapes j := (e.symm j).elim C fun s i => if t.toTape.nth (i - z) = some s then some true
    else none
  workTapePos j := (e.symm j).elim ((p : ℤ) - 1) fun _ => z
  output := o

omit [Inhabited Symbol] [DecidableEq Symbol] in
private theorem scan_eq (r : Option Symbol) (w : Fin k → Option Bool)
    (h : ∀ s, w (e (some s)) = some true ↔ r = some s) : scan e w = r := by
  classical
  unfold scan
  split
  · next hs => exact ((h _).mp hs.choose_spec).symm
  · next hs =>
    cases r with
    | none => rfl
    | some s => exact (hs ⟨s, (h s).mpr rfl⟩).elim

private theorem next_conf (b : Bool) (q : St tm.State) {p p' : ℕ} (C : ℤ → Option Bool)
    (t : BiTape Symbol) (z : ℤ) (o : List Bool) {i : Instr Symbol tm.State}
    (hi : prog tm ι b q (inAt x p) (C (p - 1)) t.head = i) (hp : p ≤ x.length + 1)
    (hp' : p' ≤ x.length + 1) (hpp : (p' : ℤ) = p + i.inp.cast) :
    next e tm ι b (conf e tm x (some q) p C t z o) =
      conf e tm x i.st p' (Function.update C (p - 1) i.digit) ((t.write i.sym).optionMove i.dir)
        (z + BiTape.optionMoveOffset i.dir) (o ++ i.out.toList) := by
  have h₁ : (conf e tm x (some q) p C t z o).inputSymbol = inAt x p := by
    have hv : (conf e tm x (some q) p C t z o).inputPos.val = p := Nat.min_eq_left hp
    cases p with
    | zero => exact inputSymbol_eq_none_of_boundary (.inl hv)
    | succ p =>
      by_cases h : p < x.length
      · rw [inputSymbolInner p (by omega) h, inAt, List.getElem?_eq_getElem h]
      · rw [inputSymbol_eq_none_of_boundary (.inr (by omega)), inAt,
          List.getElem?_eq_none (by omega)]
  have h₂ : (conf e tm x (some q) p C t z o).workTapeSymbols (e none) = C (p - 1) := by
    simp [Cfg.workTapeSymbols, conf]
  have h₃ : scan e (conf e tm x (some q) p C t z o).workTapeSymbols = t.head := by
    refine scan_eq e _ _ fun s => ?_
    simp [Cfg.workTapeSymbols, conf, ← BiTape.head_toTape]
  rw [next, show (conf e tm x (some q) p C t z o).state = some q from rfl, Option.elim_some, h₁,
    h₂, h₃, hi]
  refine Cfg.ext rfl (Fin.ext ?_) (funext fun j => ?_) (funext fun j => ?_) rfl
  · zify
    refine (val_moveInputPos_eq _ _).trans ?_
    simp only [conf, toAction]
    omega
  · simp only [Action.apply, conf, toAction]
    cases e.symm j with
    | none => rfl
    | some s =>
      funext i'
      simp only [Option.elim_some]
      rw [BiTape.nth_toTape_write_optionMove]
      by_cases h : i' = z
      · subst h
        simp
      · rw [Function.update_of_ne h, sub_add_eq_sub_sub, sub_add_cancel,
          ite_eq_right (sub_ne_zero.mpr h)]
  · simp only [Action.apply, conf, toAction]
    cases e.symm j with
    | none =>
      simp only [Option.elim_none]
      omega
    | some s => simp only [Option.elim_some, cast_sign]

/-! ### The phases of a run -/

/-- The tape that holds the word `s` to the right of the head, and blanks elsewhere. -/
private def before (s : List Symbol) : BiTape Symbol := ⟨none, ∅, StackTape.mapSome s⟩

-- A step that writes a symbol in front of the word on the simulated tape.
private theorem next_push (b : Bool) (q : St tm.State) {p p' : ℕ} (C : ℤ → Option Bool)
    (s : List Symbol) (z : ℤ) {st : Option (St tm.State)} {m : SignType} {d : Option Bool}
    {a : Symbol}
    (hi : prog tm ι b q (inAt x p) (C (p - 1)) none = ⟨st, m, d, some a, some .left, none⟩)
    (hp : p ≤ x.length + 1) (hp' : p' ≤ x.length + 1) (hpp : (p' : ℤ) = p + m.cast) :
    next e tm ι b (conf e tm x (some q) p C (before s) z []) =
      conf e tm x st p' (Function.update C (p - 1) d) (before (a :: s)) (z - 1) [] :=
  next_conf e tm ι b q C (before s) z [] hi hp hp' hpp

-- The head of the counter returns to the first digit.
private theorem runs_ret (C : ℤ → Option Bool) {p : ℕ} (hp : p ≤ x.length) {l : List Bool}
    (hl : l.length = p + 1) (s : List Symbol) (z : ℤ) :
    ∃ z', runs e tm ι l (conf e tm x (some .ret) p C (before s) z []) =
      conf e tm x (some .inc) 1 C (before (l.reverse.map ι ++ s)) z' [] := by
  induction p generalizing l s z with
  | zero =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    have h := next_push (x := x) e tm ι b .ret (p := 0) (p' := 1) C s z rfl (by omega) (by omega)
      (by simp)
    rw [Function.update_eq_self] at h
    exact ⟨_, h⟩
  | succ p ih =>
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have h := next_push (x := x) e tm ι b .ret (p := p + 1) (p' := p) C s z
      (by rw [inAt, List.getElem?_eq_getElem (by omega)]; rfl) (by omega) (by omega) (by simp)
    rw [Function.update_eq_self] at h
    obtain ⟨z', h'⟩ := ih (by omega) (by simpa using hl) (ι b :: s) (z - 1)
    refine ⟨z', ?_⟩
    rw [runs_cons, h, h']
    simp

private theorem exists_append {l : List Bool} {m n : ℕ} (h : l.length = m + n) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.length = m ∧ l₂.length = n :=
  ⟨l.take m, l.drop m, (List.take_append_drop m l).symm, by simp; omega, by simp; omega⟩

-- The counter runs through the values of its first `j` digits.
private theorem runs_inc {j : ℕ} (hj : j ≤ x.length) {l : List Bool}
    (hl : l.length = witnessLength j) (C : ℤ → Option Bool)
    (hC : ∀ i : ℕ, i < j → C i ≠ some true) (s : List Symbol) (z : ℤ) :
    ∃ C' z', (∀ i : ℕ, i < j → C' i ≠ some true) ∧ (∀ i : ℕ, j ≤ i → C' i = C i) ∧
      runs e tm ι l (conf e tm x (some .inc) 1 C (before s) z []) =
        conf e tm x (some .inc) (j + 1) C' (before (l.reverse.map ι ++ s)) z' [] := by
  induction j generalizing l C s z with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨C, z, by omega, fun _ _ => rfl, rfl⟩
  | succ j ih =>
    rw [witnessLength, show 2 * witnessLength j + j + 3 =
      witnessLength j + (j + 1 + (witnessLength j + 1) + 1) by omega] at hl
    obtain ⟨l₁, r, rfl, h₁, hl⟩ := exists_append hl
    obtain ⟨b₁, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨l₂, r, rfl, h₂, hl⟩ := exists_append (by simpa using hl)
    obtain ⟨l₃, b₂, rfl, h₃, hb₂⟩ := exists_append hl
    obtain ⟨b₂, rfl⟩ := List.length_eq_one_iff.mp hb₂
    have hin : inAt x (j + 1) = some x[j] := List.getElem?_eq_getElem _
    have hcast : ((j + 1 : ℕ) : ℤ) - 1 = j := by simp
    obtain ⟨C₁, z₁, hC₁, hC₁', e₁⟩ := ih (by omega) h₁ C (fun i hi => hC i (by omega)) s z
    have e₂ := next_push (x := x) e tm ι b₁ .inc (p := j + 1) (p' := j) (st := some .ret)
      (m := -1) (d := some true) (a := ι b₁) C₁ (l₁.reverse.map ι ++ s) z₁ (by
        have h : C₁ j ≠ some true := hC₁' j le_rfl ▸ hC j (by omega)
        rw [hin, hcast]
        rcases hc : C₁ j with _ | _ | _
        · rfl
        · rfl
        · exact (h hc).elim) (by omega) (by omega) (by simp)
    rw [hcast] at e₂
    obtain ⟨z₂, e₃⟩ := runs_ret e tm ι (x := x) (Function.update C₁ j (some true)) (p := j)
      (by omega) h₂ (ι b₁ :: (l₁.reverse.map ι ++ s)) (z₁ - 1)
    obtain ⟨C₃, z₃, hC₃, hC₃', e₄⟩ := ih (by omega) h₃ (Function.update C₁ j (some true))
      (fun i hi => by
        rw [Function.update_of_ne (by omega)]
        exact hC₁ i hi) (l₂.reverse.map ι ++ ι b₁ :: (l₁.reverse.map ι ++ s)) z₂
    have e₅ := next_push (x := x) e tm ι b₂ .inc (p := j + 1) (p' := j + 1 + 1)
      (st := some .inc) (m := 1) (d := none) (a := ι b₂) C₃
      (l₃.reverse.map ι ++ (l₂.reverse.map ι ++ ι b₁ :: (l₁.reverse.map ι ++ s))) z₃ (by
        rw [hin, hcast, hC₃' j le_rfl, Function.update_self]
        rfl) (by omega) (by omega) (by simp)
    rw [hcast] at e₅
    refine ⟨Function.update C₃ j none, z₃ - 1, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · by_cases h : i = j
      · subst h
        simp
      · rw [Function.update_of_ne (by omega)]
        exact hC₃ i (by omega)
    · rw [Function.update_of_ne (by omega), hC₃' i (by omega), Function.update_of_ne (by omega),
        hC₁' i (by omega)]
    · rw [runs_append, e₁, runs_cons, e₂, runs_append, e₃, runs_append, e₄, runs_cons, e₅]
      simp [runs]

-- The input is copied in front of the word on the simulated tape.
private theorem runs_bit (C : ℤ → Option Bool) {p : ℕ} (hp : p ≤ x.length) {l : List Bool}
    (hl : l.length = 2 * p + 1) (s : List Symbol) (z : ℤ) :
    ∃ z', runs e tm ι l (conf e tm x (some .bit) p C (before s) z []) =
      conf e tm x (some (.sim tm.q₀)) 0 C
        (BiTape.mk₁ (((x.take p).flatMap fun b => [true, b]).map ι ++ s)) z' [] := by
  induction p generalizing l s z with
  | zero =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    have h := next_conf (x := x) e tm ι b .bit (p := 0) (p' := 0) C (before s) z []
      (i := ⟨some (.sim tm.q₀), 0, C ((0 : ℕ) - 1), none, some .right, none⟩) rfl
      (by omega) (by omega) (by simp)
    rw [Function.update_eq_self] at h
    have ht : ((before s).write none).optionMove (some .right) = BiTape.mk₁ s := by
      cases s <;> rfl
    exact ⟨_, h.trans (by rw [ht]; rfl)⟩
  | succ p ih =>
    rw [show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by omega] at hl
    obtain ⟨b₁, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨b₂, l, rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa using hl)
    have h₁ := next_push (x := x) e tm ι b₁ .bit (p := p + 1) (p' := p + 1) (a := ι x[p]) C s z
      (by rw [inAt, List.getElem?_eq_getElem (by omega)]; rfl) (by omega) (by omega) (by simp)
    have h₂ := next_push (x := x) e tm ι b₂ .one (p := p + 1) (p' := p) (a := ι true) C
      (ι x[p] :: s) (z - 1) rfl (by omega) (by omega) (by simp)
    rw [Function.update_eq_self] at h₁ h₂
    obtain ⟨z', h⟩ := ih (by omega) (by simpa using hl) (ι true :: ι x[p] :: s) (z - 1 - 1)
    refine ⟨z', ?_⟩
    rw [runs_cons, runs_cons, h₁, h₂, h, ← List.take_concat_get' x p (by omega),
      List.flatMap_append, List.map_append, List.append_assoc]
    rfl

-- The machine for the predicate runs on the simulated tape.
private theorem runs_sim (C : ℤ → Option Bool) {c c' : tm.Cfg} {m : ℕ}
    (h : Relation.RelatesInSteps tm.TransitionRelation c c' m) {l : List Bool} (hl : l.length = m)
    (z : ℤ) : ∃ z', runs e tm ι l (conf e tm x (some (simSt c.state)) 0 C c.BiTape z []) =
      conf e tm x (some (simSt c'.state)) 0 C c'.BiTape z' [] := by
  induction m generalizing c l z with
  | zero =>
    obtain rfl := h.zero
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨z, rfl⟩
  | succ m ih =>
    obtain ⟨c₁, h₁, h₂⟩ := h.succ'
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨_ | q, t⟩ := c
    · simp [SingleTapeTM.TransitionRelation] at h₁
    · obtain rfl := Option.some.inj h₁
      have h := next_conf (x := x) e tm ι b (.sim q) (p := 0) (p' := 0) C t z []
        (i := ⟨some (simSt (tm.tr q t.head).2), 0, C ((0 : ℕ) - 1), (tm.tr q t.head).1.symbol,
          (tm.tr q t.head).1.movement, none⟩) rfl (by omega) (by omega) (by simp)
      rw [Function.update_eq_self] at h
      obtain ⟨z', h'⟩ := ih h₂ (by simpa using hl) (z + BiTape.optionMoveOffset
        (tm.tr q t.head).1.movement)
      exact ⟨z', (congrArg (runs e tm ι l) h).trans h'⟩

-- The answer of the machine for the predicate is given.
private theorem next_out (hι : Function.Injective ι) (b a : Bool) (C : ℤ → Option Bool) (z : ℤ) :
    next e tm ι b (conf e tm x (some .out) 0 C (BiTape.mk₁ [ι a]) z []) =
      conf e tm x none 0 C (BiTape.mk₁ [ι a]) (z + 0) [a] := by
  have h := next_conf (x := x) e tm ι b .out (p := 0) (p' := 0) C (BiTape.mk₁ [ι a]) z []
    (i := ⟨none, 0, C ((0 : ℕ) - 1), some (ι a), none, some (decide (some (ι a) = some (ι true)))⟩)
    rfl (by omega) (by omega) (by simp)
  have ha : decide (some (ι a) = some (ι true)) = a :=
    Bool.eq_iff_iff.mpr (by simp [hι.eq_iff])
  rw [Function.update_eq_self] at h
  simp only [ha] at h
  exact h

private theorem delimit_eq (x : List Bool) :
    delimit x = (x.flatMap fun b => [true, b]) ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [delimit, ih, List.flatMap_cons]; rfl

-- After sufficiently many steps the machine has halted with the answer of the predicate `V` on the
-- input and the bits guessed while the counter ran.
private theorem runs_eq {V : DecisionProblem} {q : Polynomial ℕ} (hι : Function.Injective ι)
    (hV : ∀ w : List Bool, tm.OutputsWithinTime (w.map ι) [ι (V w)] (q.eval w.length))
    {l : List Bool} (hl : witnessLength x.length + (2 * x.length + 2) +
      (q.eval (2 * x.length + 1 + witnessLength x.length) + 1) ≤ l.length) :
    ∃ (l₁ l₂ : List Bool), l = l₁ ++ l₂ ∧ l₁.length = witnessLength x.length ∧
      (runs e tm ι l ((machine e tm ι).initCfg x)).Halted ∧
      (runs e tm ι l ((machine e tm ι).initCfg x)).output = [V (delimit x ++ l₁.reverse)] := by
  have h₀ : (machine e tm ι).initCfg x =
      conf e tm x (some .inc) 1 (fun _ => none) (before []) 0 [] := by
    refine Cfg.ext rfl (Fin.ext ?_) (funext fun j => ?_) (funext fun j => ?_) rfl
    · simp [conf]
    · simp only [conf]
      cases e.symm j with
      | none => rfl
      | some s =>
        funext i
        rw [Option.elim_some, show (before ([] : List Symbol)) = BiTape.mk₁ [] from rfl,
          BiTape.nth_toTape_mk₁]
        simp
    · simp only [conf]
      cases e.symm j <;> simp
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hl
  rw [show witnessLength x.length + (2 * x.length + 2) +
    (q.eval (2 * x.length + 1 + witnessLength x.length) + 1) + n = witnessLength x.length +
      (2 * x.length + 1 + (q.eval (2 * x.length + 1 + witnessLength x.length) + n + 1) + 1)
    by omega] at hn
  obtain ⟨l₁, r, rfl, h₁, hr⟩ := exists_append hn
  obtain ⟨b₁, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
  obtain ⟨l₂, r, rfl, h₂, hr⟩ := exists_append (by simpa using hr)
  obtain ⟨m, hm, hrun⟩ := hV (delimit x ++ l₁.reverse)
  rw [List.length_append, length_delimit, List.length_reverse, h₁] at hm
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hm
  rw [hm', show m + m' + n + 1 = m + (m' + n + 1) by omega] at hr
  obtain ⟨l₃, r, rfl, h₃, hr⟩ := exists_append hr
  obtain ⟨b₂, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
  refine ⟨l₁, _, rfl, h₁, ?_⟩
  obtain ⟨C, z₁, -, -, e₁⟩ := runs_inc e tm ι (x := x) le_rfl h₁ (fun _ => none)
    (fun _ _ => by simp) [] 0
  have e₂ := next_push (x := x) e tm ι b₁ .inc (p := x.length + 1) (p' := x.length)
    (a := ι false) (st := some .bit) (m := -1) (d := C ((x.length + 1 : ℕ) - 1)) C
    (l₁.reverse.map ι ++ []) z₁ (by rw [inAt, List.getElem?_eq_none le_rfl]; rfl) le_rfl
    (by omega) (by simp)
  rw [Function.update_eq_self] at e₂
  obtain ⟨z₃, e₃⟩ := runs_bit e tm ι (x := x) C le_rfl h₂
    (ι false :: (l₁.reverse.map ι ++ [])) (z₁ - 1)
  have hw : (((x.take x.length).flatMap fun b => [true, b]).map ι ++
      ι false :: (l₁.reverse.map ι ++ [])) = (delimit x ++ l₁.reverse).map ι := by
    rw [List.take_length, delimit_eq]
    simp
  rw [hw] at e₃
  obtain ⟨z₄, e₄⟩ := runs_sim e tm ι (x := x) C hrun h₃ z₃
  have hall : runs e tm ι (l₁ ++ b₁ :: (l₂ ++ (l₃ ++ b₂ :: r))) ((machine e tm ι).initCfg x) =
      runs e tm ι r (next e tm ι b₂ (conf e tm x (some .out) 0 C
        (BiTape.mk₁ [ι (V (delimit x ++ l₁.reverse))]) z₄ [])) := by
    rw [h₀, runs_append, e₁, runs_cons, e₂, runs_append, e₃, runs_append, runs_cons]
    exact congrArg (fun c => runs e tm ι r (next e tm ι b₂ c)) e₄
  rw [hall, next_out e tm ι hι, runs_of_halted e tm ι rfl]
  exact ⟨rfl, rfl⟩

end

-- A problem is in `NEXP` if some predicate in `P` is true of `delimit x ++ w`, for some word `w` of
-- length `witnessLength |x|`, exactly when `x` is a yes-instance.
public theorem mem_NEXP_of_verifier {L V : DecisionProblem} (hV : V ∈ P)
    (h : ∀ x, L x = true ↔ ∃ w : List Bool, w.length = witnessLength x.length ∧
      V (delimit x ++ w) = true) : L ∈ NEXP := by
  classical
  obtain ⟨Symbol, _, _, ι, hι, tm, q, hq⟩ := Cslib.Complexity.P_subset_singleTapeP hV
  let e := Fintype.equivFin (Option Symbol)
  obtain ⟨c, d, hc, hq'⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow q
  -- The running time is singly exponential.
  have htime (n : ℕ) : witnessLength n + (2 * n + 2) +
      (q.eval (2 * n + 1 + witnessLength n) + 1) ≤
        2 * 2 ^ ((Polynomial.X + Polynomial.C (3 + c)) * Polynomial.C (d + 1)).eval n + 2 := by
    have h₁ := witnessLength_add n
    have h₂ : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h₃ : 2 * n + 1 + witnessLength n ≤ 2 ^ (n + 3) := by
      rw [Nat.pow_add]
      omega
    have h₄ : 2 ^ (n + 3) + c ≤ 2 ^ (n + (3 + c)) := by
      have h₅ : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
      have h₆ : 1 ≤ 2 ^ (n + 3) := Nat.one_le_two_pow
      rw [← Nat.add_assoc, Nat.pow_add _ _ c]
      nlinarith
    have h₇ : q.eval (2 * n + 1 + witnessLength n) ≤ 2 ^ ((n + (3 + c)) * (d + 1)) := by
      refine (hq' _).trans ?_
      calc (2 * n + 1 + witnessLength n + c) ^ d ≤ (2 ^ (n + (3 + c))) ^ d :=
            Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ ((n + (3 + c)) * d) := (Nat.pow_mul ..).symm
        _ ≤ 2 ^ ((n + (3 + c)) * (d + 1)) :=
            Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.le_succ d))
    have h₈ : 2 ^ (n + 3) ≤ 2 ^ ((n + (3 + c)) * (d + 1)) :=
      Nat.pow_le_pow_right two_pos ((show n + 3 ≤ n + (3 + c) by omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)))
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  refine ⟨(Polynomial.X + Polynomial.C (3 + c)) * Polynomial.C (d + 1), 2, 2, _, St tm.State,
    inferInstance, machine e tm ι, fun x p hp => ?_, fun x => ?_⟩
  · obtain ⟨l, hl, hlast⟩ := exists_runs_of_path e tm ι p.toRunPath
    obtain ⟨-, -, -, -, hh, -⟩ := runs_eq e tm ι (x := x) hι hq
      ((htime x.length).trans (hp.trans_eq hl.symm))
    rw [← p.head_eq, ← hlast] at hh
    exact hh
  · refine (h x).trans ⟨fun ⟨w, hw, hV⟩ => ?_, fun ⟨p, hh, ho⟩ => ?_⟩
    · -- Guess the reversed witness.
      obtain ⟨p, hp⟩ := exists_path_of_runs e tm ι (x := x) (w.reverse ++ List.replicate
        (2 * x.length + 2 + (q.eval (2 * x.length + 1 + witnessLength x.length) + 1)) false)
      obtain ⟨l₁, l₂, hl, hl₁, hh, ho⟩ := runs_eq e tm ι (x := x) hι hq
        (l := w.reverse ++ List.replicate
          (2 * x.length + 2 + (q.eval (2 * x.length + 1 + witnessLength x.length) + 1)) false)
        (by simp [hw]; omega)
      obtain ⟨rfl, -⟩ := List.append_inj hl (by simp [hw, hl₁])
      rw [List.reverse_reverse, hV] at ho
      exact ⟨p, hp ▸ hh, hp ▸ ho⟩
    · -- Continue the path until the bound on the running time.
      obtain ⟨l, hl, hlast⟩ := exists_runs_of_path e tm ι p.toRunPath
      rw [p.head_eq] at hlast
      have hpad := runs_of_halted e tm ι (c := p.last) hh (List.replicate
        (witnessLength x.length + (2 * x.length + 2) +
          (q.eval (2 * x.length + 1 + witnessLength x.length) + 1)) false)
      rw [hlast, ← runs_append] at hpad
      obtain ⟨l₁, l₂, -, hl₁, -, ho'⟩ := runs_eq e tm ι (x := x) hι hq
        (l := l ++ List.replicate (witnessLength x.length + (2 * x.length + 2) +
          (q.eval (2 * x.length + 1 + witnessLength x.length) + 1)) false) (by simp)
      rw [hpad, ← hlast, ho] at ho'
      exact ⟨l₁.reverse, by simpa using hl₁, by simpa using ho'.symm⟩

end Machine

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
