/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.ConfigGraph.Machine

/-!
# The transducers of the configuration-graph routines

The finite-state transducers that `CSLibExt/Computability/Complexity/ConfigGraph/Routines.lean`
runs with `runT` over codes of window configurations, and what they compute: the first code, the
increment of a binary counter, the initial code, equality, acceptance, validity (`valid_iff`) and
the one-step relation `WStep` (`accS_stepK`). Also the bound `rB` on every register a routine
writes.
-/

@[expose] public section

namespace Cslib.Complexity.ConfigGraph

open Function _root_.Turing Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

variable {R J P : Type} [DecidableEq R]
variable {body : P → Cmd R J P} {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

/-! ### Routine bounds -/

section Routines

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- **Row of a stream letter.** The row coded by the first $w$ bits of a letter (absent bits read
as `false`), if they code a row. -/
noncomputable def rowAt (k : ℕ) (State : Type) [Fintype State] (w : ℕ)
    (lt : List (Option Bool)) : Option (Row k State) :=
  dec (((lt.drop w).take (rowW k State)).map fun o => o.getD false)

/-- **Bit of a stream letter.** Entry $i$ of a letter, `false` if absent. -/
def bitAt (i : ℕ) (lt : List (Option Bool)) : Bool := (lt[i]?).join.getD false

/-- **States of the validity transducer.** First-row flag, all-rows-well-formed flag, comparison
flag (the head position read so far is at most the bound read so far) and, for each work tape, the
number of head flags seen, saturated at $2$. -/
abbrev ValSt (k : ℕ) := Bool × Bool × Bool × (Fin k → Fin 3)

/-- **States of the one-step transducer.** -/
structure StepSt (k : ℕ) (State : Type) where
  /-- the next row is the first one -/
  fst : Bool
  /-- the input symbol under the input head of the source -/
  sym : Option Bool
  /-- control state and output class of the source -/
  qu : Option (Option State × Option Bool)
  /-- control state and output class of the target -/
  qv : Option (Option State × Option Bool)
  /-- the symbol under each work head of the source, once found -/
  ws : Fin k → Option (Option Bool)
  /-- all rows of source and target agree -/
  eqAll : Bool
  /-- the input head positions agree so far -/
  posEq : Bool
  /-- carry of source position plus one -/
  incC : Bool
  /-- target position is source position plus one so far -/
  incOk : Bool
  /-- borrow of source position minus one -/
  decB : Bool
  /-- target position is source position minus one so far -/
  decOk : Bool
  /-- source position is zero so far -/
  uZero : Bool
  /-- source position equals the bound so far -/
  uEqN : Bool
  /-- head flags of the source in the previous row -/
  prevU : Fin k → Bool
  /-- head flags of the target in the previous row -/
  prevV : Fin k → Bool
  /-- head flags of the target are those of the source shifted by a movement, so far -/
  shOk : Fin k → SignType → Bool
  /-- cells of the target are those of the source written as an action says, so far -/
  wrOk : Fin k → Option (Option Bool) → Bool

/-- **`StepSt` as a product.** -/
def StepSt.equivProd : StepSt k State ≃ Bool × Option Bool × Option (Option State × Option Bool) ×
    Option (Option State × Option Bool) × (Fin k → Option (Option Bool)) × Bool × Bool × Bool ×
    Bool × Bool × Bool × Bool × Bool × (Fin k → Bool) × (Fin k → Bool) ×
    (Fin k → SignType → Bool) × (Fin k → Option (Option Bool) → Bool) where
  toFun q := (q.fst, q.sym, q.qu, q.qv, q.ws, q.eqAll, q.posEq, q.incC, q.incOk, q.decB, q.decOk,
    q.uZero, q.uEqN, q.prevU, q.prevV, q.shOk, q.wrOk)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Finitely many states of the one-step transducer.** -/
noncomputable instance instFintypeStepSt : Fintype (StepSt k State) :=
  Fintype.ofEquiv _ StepSt.equivProd.symm

/-- **The routine constant.** A constant depending only on $k$ and `State` that bounds the row
width and the scratch space of every routine. -/
noncomputable def rK (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  8 * rowW k State + 2 * Fintype.card (StepSt k State) + 2 * Fintype.card (ValSt k) + 64

/-- **The routine bound.** `rB k State S = rK k State * (2S + 2)`: every register a routine on codes
of radius $S$ writes has length at most `rB k State S`. -/
noncomputable def rB (k : ℕ) (State : Type) [Fintype State] (S : ℕ) : ℕ :=
  rK k State * (2 * S + 2)

omit [DecidableEq State] in
/-- **Code width within the routine bound.** `2 * width k State S + 16 ≤ rB k State S`. -/
theorem two_width_add_le_rB (S : ℕ) : 2 * width k State S + 16 ≤ rB k State S := by
  have hW : (8 * rowW k State + 2 * Fintype.card (StepSt k State) +
      2 * Fintype.card (ValSt k) + 64) * (2 * S + 2) = rB k State S := rfl
  unfold width
  nlinarith

/-! ### The transducers -/

/-- **Transducer writing the first code.** On each bit of the ruler, emits `rowW` bits `false`. -/
noncomputable def δfirst (k : ℕ) (State : Type) [Fintype State] :
    Unit → List (Option Bool) → Unit × List Bool :=
  fun _ _ => ((), List.replicate (rowW k State) false)

/-- **Transducer incrementing a counter.** State: the carry. -/
def δinc : Bool → List (Option Bool) → Bool × List Bool :=
  fun c lt => (c && bitAt 0 lt, [xor (bitAt 0 lt) c])

/-- **Row $j$ of the initial window configuration.** `initRow q₀ fst mid` is the row of a cell that
is the first ($j = 0$) when `fst` and the middle one ($j = S$) when `mid`. -/
def initRow (q₀ : State) (fst mid : Bool) : Row k State :=
  (fst, fun _ => (mid, none), if fst then some (some q₀, none) else none)

/-- **Transducer writing the initial code.** State: the first-row flag; reads the ruler. -/
noncomputable def δinit (k : ℕ) (q₀ : State) : Bool → List (Option Bool) → Bool × List Bool :=
  fun fst lt => (false, enc (initRow (k := k) q₀ fst (bitAt 0 lt)))

/-- **Transducer testing equality.** State: all bits read so far agree. -/
def δeq : Bool → List (Option Bool) → Bool × List Bool :=
  fun q lt => (q && decide (lt[0]? = lt[1]?), [])

/-- **Transducer testing acceptance.** State: first-row flag and the verdict on the first row. -/
noncomputable def δacc (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] :
    Bool × Bool → List (Option Bool) → (Bool × Bool) × List Bool :=
  fun q lt => ((false, if q.1 then decide ((rowAt k State 0 lt).bind (·.2.2) =
    some (none, some true)) else q.2), [])

/-- **Transducer testing validity.** Reads a row of the code and a bit of the bound $n + 1$. -/
noncomputable def δval (k : ℕ) (State : Type) [Fintype State] :
    ValSt k → List (Option Bool) → ValSt k × List Bool :=
  fun q lt =>
    match rowAt k State 0 lt with
    | none => ((false, false, q.2.2), [])
    | some r =>
      ((false, q.2.1 && decide (r.2.2.isSome = q.1),
        (if r.1 = bitAt (rowW k State) lt then q.2.2.1 else (!r.1 && bitAt (rowW k State) lt)),
        fun i => if (r.2.1 i).1 then (if q.2.2.2 i = 0 then 1 else 2) else q.2.2.2 i), [])

/-- **Verdict of the validity transducer.** -/
def accV (q : ValSt k) : Bool := q.2.1 && q.2.2.1 && decide (∀ i, q.2.2.2 i = 1)

/-- **Transducer extracting the input head position.** Emits bit $j$ of the position for row
$j$. -/
noncomputable def δext (k : ℕ) (State : Type) [Fintype State] :
    Unit → List (Option Bool) → Unit × List Bool :=
  fun _ lt => ((), [((rowAt k State 0 lt).map (·.1)).getD false])

/-- **Initial state of the one-step transducer** for the input symbol $a$. -/
def stepInit (a : Option Bool) : StepSt k State where
  fst := true
  sym := a
  qu := none
  qv := none
  ws := fun _ => none
  eqAll := true
  posEq := true
  incC := true
  incOk := true
  decB := true
  decOk := true
  uZero := true
  uEqN := true
  prevU := fun _ => false
  prevV := fun _ => false
  shOk := fun _ _ => true
  wrOk := fun _ _ => true

/-- **The cell written by an action.** `wcell w c` is $c$ for `w = none` and $b$ for
`w = some b`. -/
def wcell (w : Option (Option Bool)) (c : Option Bool) : Option Bool :=
  match w with
  | none => c
  | some b => b

/-- **Update of the one-step transducer on a pair of rows.** -/
def stepRow (q : StepSt k State) (ru rv : Row k State) (nb : Bool) : StepSt k State where
  fst := false
  sym := q.sym
  qu := if q.fst then ru.2.2 else q.qu
  qv := if q.fst then rv.2.2 else q.qv
  ws := fun i => if (ru.2.1 i).1 then some (ru.2.1 i).2 else q.ws i
  eqAll := q.eqAll && decide (ru = rv)
  posEq := q.posEq && (ru.1 == rv.1)
  incC := ru.1 && q.incC
  incOk := q.incOk && (rv.1 == xor ru.1 q.incC)
  decB := !ru.1 && q.decB
  decOk := q.decOk && (rv.1 == xor ru.1 q.decB)
  uZero := q.uZero && !ru.1
  uEqN := q.uEqN && (ru.1 == nb)
  prevU := fun i => (ru.2.1 i).1
  prevV := fun i => (rv.2.1 i).1
  shOk := fun i d => q.shOk i d && (match d with
    | .zero => (rv.2.1 i).1 == (ru.2.1 i).1
    | .pos => (rv.2.1 i).1 == q.prevU i
    | .neg => q.prevV i == (ru.2.1 i).1)
  wrOk := fun i w => q.wrOk i w &&
    decide ((rv.2.1 i).2 = if (ru.2.1 i).1 then wcell w (ru.2.1 i).2 else (ru.2.1 i).2)

/-- **Transducer of the one-step test.** Reads a row of the source, a row of the target and a bit
of the bound $n + 1$. -/
noncomputable def δstep (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] :
    StepSt k State → List (Option Bool) → StepSt k State × List Bool :=
  fun q lt =>
    match rowAt k State 0 lt, rowAt k State (rowW k State) lt with
    | some ru, some rv => (stepRow q ru rv (bitAt (2 * rowW k State) lt), [])
    | _, _ => (q, [])

/-- **Input head movement accepted by the one-step transducer.** -/
def posOK (q : StepSt k State) : SignType → Bool
  | .zero => q.posEq
  | .pos => if q.uEqN then q.posEq else q.incOk && !q.incC
  | .neg => if q.uZero then q.posEq else q.decOk

/-- **Work head movement accepted by the one-step transducer.** -/
def shFin (q : StepSt k State) (i : Fin k) : SignType → Bool
  | .zero => q.shOk i .zero
  | .pos => q.shOk i .pos && !q.prevU i
  | .neg => q.shOk i .neg && !q.prevV i

open Classical in
/-- **Verdict of the one-step transducer.** -/
noncomputable def accS (M : MultiTapeNTM k Bool State) (q : StepSt k State) : Bool :=
  match q.qu with
  | some (none, _) => q.eqAll
  | some (some st, cu) => decide (∃ a : Action k Bool State,
      M.Tr st q.sym (fun i => (q.ws i).getD none) a ∧ q.qv = some (a.state, emitOut cu a.output) ∧
      posOK q a.inputTape = true ∧
      ∀ i, shFin q i (a.workTapes i).2 = true ∧ q.wrOk i (a.workTapes i).1 = true)
  | none => false

/-- Proves the distinctness of a list of registers from the distinctness of a list containing
them. -/
macro "nodup_sub" h:ident : tactic =>
  `(tactic| (nodup_facts $h:ident hh₂
             simp only [Scr.regs, List.cons_append, List.nil_append, List.nodup_cons,
               List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil, and_true, or_false]
             tauto))

omit [DecidableEq R] in
/-- **Clean scratch registers are empty.** The five scratch registers `runT` uses are empty. -/
theorem clean5 {z : Scr R} {s : Regs R} (hz : z.Clean s) :
    ∀ r ∈ [z.st, z.tA, z.tB, z.tC, z.out], s r = [] := fun r hr =>
  hz r (by simp only [Scr.regs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)

private theorem heads_append {w : ℕ} {x : List Bool} (hx : x.length = w) (t : List Bool) :
    heads w (x ++ t) = x.map some := by
  subst hx
  apply List.ext_getElem (by simp [heads])
  intro i h1 _
  have hi : i < x.length := by simpa [heads] using h1
  simp [heads, List.getElem?_append_left hi, hi]

/-- **Lists of equal length are equal when they agree at every index.** -/
theorem forall_getElem?_iff {a b : List Bool} (h : a.length = b.length) :
    (∀ j < a.length, a[j]? = b[j]?) ↔ a = b := by
  constructor
  · intro hj
    apply List.ext_getElem?
    intro j
    by_cases hja : j < a.length
    · exact hj j hja
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro rfl
    intro _ _
    rfl

/-- **The equality transducer emits nothing.** -/
theorem trun_δeq_snd : ∀ (m : ℕ) (q : Bool) (a b c : List Bool),
    (trun δeq 1 1 0 m q a b c).2 = []
  | 0, _, _, _, _ => rfl
  | m + 1, q, a, b, c => by
    have e : (trun δeq 1 1 0 (m + 1) q a b c).2 = (δeq q (letter 1 1 0 a b c)).2 ++
        (trun δeq 1 1 0 m (δeq q (letter 1 1 0 a b c)).1 (a.drop 1) (b.drop 1) (c.drop 0)).2 :=
      rfl
    rw [e, trun_δeq_snd m]
    rfl

/-- **The equality transducer.** Its final state says the streams agree at every index read. -/
theorem trun_δeq_fst : ∀ (m : ℕ) (q : Bool) (a b c : List Bool),
    (trun δeq 1 1 0 m q a b c).1 = true ↔ q = true ∧ ∀ j < m, a[j]? = b[j]?
  | 0, q, a, b, c => by simp [trun]
  | m + 1, q, a, b, c => by
    have e : (trun δeq 1 1 0 (m + 1) q a b c).1 =
        (trun δeq 1 1 0 m (δeq q (letter 1 1 0 a b c)).1 (a.drop 1) (b.drop 1) (c.drop 0)).1 :=
      rfl
    rw [e, trun_δeq_fst m]
    have hl : (δeq q (letter 1 1 0 a b c)).1 = (q && decide (a[0]? = b[0]?)) := by
      simp [δeq, letter_eq, heads]
    rw [hl, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hq, h0⟩, h⟩
      refine ⟨hq, fun j hj => ?_⟩
      cases j with
      | zero => exact h0
      | succ j => simpa [List.getElem?_drop, Nat.add_comm] using h j (by omega)
    · rintro ⟨hq, h⟩
      exact ⟨⟨hq, h 0 (by omega)⟩, fun j hj => by
        simpa [List.getElem?_drop, Nat.add_comm] using h (j + 1) (by omega)⟩

/-- **The increment transducer.** Run from carry $c$ over $l$, it ends with the overflow bit and
emits the incremented counter `(nextB l).1` when $c$ holds, and emits $l$ unchanged otherwise. -/
theorem trun_δinc : ∀ (l : List Bool) (c : Bool) (x y : List Bool),
    trun δinc 1 0 0 l.length c l x y = if c then ((nextB l).2, (nextB l).1) else (false, l)
  | [], c, x, y => by cases c <;> simp [trun, nextB]
  | b :: l, c, x, y => by
    have e : trun δinc 1 0 0 (b :: l).length c (b :: l) x y =
        ((trun δinc 1 0 0 l.length (c && b) l x y).1,
          [xor b c] ++ (trun δinc 1 0 0 l.length (c && b) l x y).2) := by
      simp [trun, δinc, letter_eq, heads, bitAt]
    rw [e, trun_δinc l (c && b) x y]
    cases c <;> cases b <;> simp [nextB]

/-- **The first-code transducer.** It emits `rowW k State` bits `false` per letter. -/
theorem trun_δfirst (k : ℕ) (State : Type) [Fintype State] :
    ∀ (r x y : List Bool), trun (δfirst k State) 1 0 0 r.length () r x y =
      ((), List.replicate (rowW k State * r.length) false)
  | [], _, _ => by simp [trun]
  | b :: r, x, y => by
    have e : trun (δfirst k State) 1 0 0 (b :: r).length () (b :: r) x y =
        ((trun (δfirst k State) 1 0 0 r.length () r x y).1,
          List.replicate (rowW k State) false ++
            (trun (δfirst k State) 1 0 0 r.length () r x y).2) := by
      simp [trun, δfirst]
    rw [e, trun_δfirst k State r x y, List.length_cons, Nat.mul_succ, Nat.add_comm,
      List.replicate_add]

omit [DecidableEq State] in
private theorem code_cons {n S : ℕ} (c : WinCfg k State n S) :
    code c = enc (rowOf c 0) ++
      (List.ofFn fun j : Fin (2 * S) => enc (rowOf c j.succ)).flatten := by
  unfold code
  rw [List.ofFn_succ, List.flatten_cons]

private theorem trun_δacc_false : ∀ (m : ℕ) (r : Bool) (a x y : List Bool),
    trun (δacc k State) (rowW k State) 0 0 m (false, r) a x y = ((false, r), [])
  | 0, _, _, _, _ => rfl
  | m + 1, r, a, x, y => by
    have e : trun (δacc k State) (rowW k State) 0 0 (m + 1) (false, r) a x y =
        ((trun (δacc k State) (rowW k State) 0 0 m (false, r) (a.drop (rowW k State)) (x.drop 0)
          (y.drop 0)).1, [] ++ (trun (δacc k State) (rowW k State) 0 0 m (false, r)
            (a.drop (rowW k State)) (x.drop 0) (y.drop 0)).2) := rfl
    rw [e, trun_δacc_false m]
    rfl

omit [DecidableEq State] in
private theorem rowAt_enc (row : Row k State) (t : List (Option Bool)) :
    rowAt k State 0 ((enc row).map some ++ t) = some row := by
  unfold rowAt
  rw [List.drop_zero, List.take_append_of_le_length (by simp [rowW]),
    List.take_of_length_le (by simp [rowW]), List.map_map]
  have : ((fun o : Option Bool => o.getD false) ∘ some) = id := by
    funext b
    rfl
  rw [this, List.map_id, dec_enc]

/-- **The acceptance transducer.** Over the code of $c$ it ends in `decide (winAccepts c)`. -/
theorem trun_δacc {n S : ℕ} (c : WinCfg k State n S) (x y : List Bool) :
    trun (δacc k State) (rowW k State) 0 0 (2 * S + 1) (true, false) (code c) x y =
      ((false, decide (winAccepts c)), []) := by
  have e : trun (δacc k State) (rowW k State) 0 0 (2 * S + 1) (true, false) (code c) x y =
      ((trun (δacc k State) (rowW k State) 0 0 (2 * S)
        (δacc k State (true, false) (letter (rowW k State) 0 0 (code c) x y)).1
        ((code c).drop (rowW k State)) (x.drop 0) (y.drop 0)).1,
        (δacc k State (true, false) (letter (rowW k State) 0 0 (code c) x y)).2 ++
        (trun (δacc k State) (rowW k State) 0 0 (2 * S)
        (δacc k State (true, false) (letter (rowW k State) 0 0 (code c) x y)).1
        ((code c).drop (rowW k State)) (x.drop 0) (y.drop 0)).2) := rfl
  have hl : letter (rowW k State) 0 0 (code c) x y = (enc (rowOf c 0)).map some ++ [] := by
    rw [letter_eq, code_cons, heads_append (w := rowW k State) (length_enc _)]
    simp [heads]
  have h1 : (δacc k State (true, false) (letter (rowW k State) 0 0 (code c) x y)) =
      ((false, decide (winAccepts c)), []) := by
    rw [hl]
    simp only [δacc, ↓reduceIte, rowAt_enc, Option.bind_some, Prod.mk.injEq, and_true,
      true_and]
    apply decide_eq_decide.mpr
    simp [rowOf, winAccepts]
  rw [e, h1, trun_δacc_false]
  rfl

/-- **One more step of a transducer.** `trun` for $m + 1$ letters runs `δ` once more on letter
$m$ after the first $m$. -/
theorem trun_succ_right {σ : Type} (δ : σ → List (Option Bool) → σ × List Bool)
    (wa wb wc : ℕ) : ∀ (m : ℕ) (q : σ) (a b c : List Bool),
      trun δ wa wb wc (m + 1) q a b c =
        ((δ (trun δ wa wb wc m q a b c).1 (letter wa wb wc (a.drop (wa * m)) (b.drop (wb * m))
            (c.drop (wc * m)))).1,
          (trun δ wa wb wc m q a b c).2 ++ (δ (trun δ wa wb wc m q a b c).1 (letter wa wb wc
            (a.drop (wa * m)) (b.drop (wb * m)) (c.drop (wc * m)))).2)
  | 0, q, a, b, c => by simp [trun]
  | m + 1, q, a, b, c => by
    have e : ∀ m', trun δ wa wb wc (m' + 1) q a b c =
        ((trun δ wa wb wc m' (δ q (letter wa wb wc a b c)).1 (a.drop wa) (b.drop wb)
          (c.drop wc)).1, (δ q (letter wa wb wc a b c)).2 ++
          (trun δ wa wb wc m' (δ q (letter wa wb wc a b c)).1 (a.drop wa) (b.drop wb)
          (c.drop wc)).2) := fun _ => rfl
    rw [e (m + 1), e m, trun_succ_right δ wa wb wc m]
    have hw : ∀ w : ℕ, w * (m + 1) = w + w * m := fun w => by ring
    simp only [hw, List.drop_drop, List.append_assoc]

/-- **Value of a bit sequence.** `pval f k` is $\sum_{j < k} f(j) \cdot 2^j$. -/
def pval (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pval f k + if f k then 2 ^ k else 0

private theorem pval_lt (f : ℕ → Bool) : ∀ k, pval f k < 2 ^ k
  | 0 => by simp [pval]
  | k + 1 => by
    have := pval_lt f k
    simp only [pval, pow_succ]
    split_ifs <;> omega

private theorem testBit_eq_div_mod : ∀ (k p : ℕ), p.testBit k = decide (p / 2 ^ k % 2 = 1)
  | 0, p => by simp [Nat.testBit_zero]
  | k + 1, p => by
    rw [Nat.testBit_add_one, testBit_eq_div_mod k (p / 2), Nat.div_div_eq_div_mul, ← pow_succ']

private theorem pval_testBit (p : ℕ) : ∀ k, pval (p.testBit ·) k = p % 2 ^ k
  | 0 => by simp [pval, Nat.mod_one]
  | k + 1 => by
    rw [pval, pval_testBit p k, Nat.mod_pow_succ, testBit_eq_div_mod]
    rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ k) with h | h <;> simp [h]

private theorem testBit_pval (f : ℕ → Bool) : ∀ k j, (pval f k).testBit j = (decide (j < k) && f j)
  | 0, j => by simp [pval]
  | k + 1, j => by
    have ih := testBit_pval f k
    have hlt := pval_lt f k
    rcases Nat.lt_trichotomy j k with h | rfl | h
    · have e : decide (j < k + 1) = decide (j < k) := by simp [h, Nat.lt_succ_of_lt h]
      rw [e, ← ih j, pval]
      split_ifs
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h]
      · rw [Nat.add_zero]
    · rw [pval]
      have h0 := ih j
      simp only [lt_self_iff_false, decide_false, Bool.false_and] at h0
      split_ifs with hf
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, h0]
        simp [hf]
      · rw [Nat.add_zero, h0]
        simp [hf]
    · have hl := pval_lt f (k + 1)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hl (Nat.pow_le_pow_right (by norm_num) h))]
      simp only [show ¬ j < k + 1 by omega, decide_false, Bool.false_and]

private theorem ruler_getElem? {S m : ℕ} (hm : m < 2 * S + 1) :
    (ruler S)[m]? = some (decide (m = S)) := by
  unfold ruler
  rcases Nat.lt_trichotomy m S with h | rfl | h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h, Nat.ne_of_lt h]
  · rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show m - S = (m - S - 1) + 1 by omega, List.getElem?_cons_succ]
    simp [show m - S - 1 < S by omega, show m ≠ S by omega]

private theorem testBit_one (j : ℕ) : Nat.testBit 1 j = decide (j = 0) := by
  cases j with
  | zero => rfl
  | succ j => simp [Nat.testBit_add_one]

omit [Fintype State] [DecidableEq State] in
private theorem rowOf_winit (M : MultiTapeNTM k Bool State) (x : List Bool) (S : ℕ)
    (j : Fin (2 * S + 1)) :
    rowOf (winInit M x.length S) j =
      initRow (k := k) M.q₀ (decide (j.val = 0)) (decide (j.val = S)) := by
  unfold rowOf winInit initRow
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [testBit_one]
  · funext i
    simp [Fin.ext_iff, eq_comm]
  · simp

private theorem ofFn_eq_map_range {α : Type} {N : ℕ} (f : Fin N → α) (g : ℕ → α)
    (h : ∀ j : Fin N, f j = g j) : List.ofFn f = (List.range N).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨i, by simpa using h1⟩

omit [DecidableEq State] in
/-- **The code of the initial window configuration**, row by row. -/
theorem code_winit (M : MultiTapeNTM k Bool State) (x : List Bool) (S : ℕ) :
    code (winInit M x.length S) = ((List.range (2 * S + 1)).map fun j =>
      enc (initRow (k := k) M.q₀ (decide (j = 0)) (decide (j = S)))).flatten := by
  unfold code
  rw [ofFn_eq_map_range _ (fun j => enc (initRow (k := k) M.q₀ (decide (j = 0)) (decide (j = S))))
    (fun j => by rw [rowOf_winit])]

omit [DecidableEq State] in
/-- **The initial-code transducer.** Over the first $m$ letters of the ruler it emits the codes of
the first $m$ rows of the initial window configuration. -/
theorem trun_δinit (q₀ : State) (S : ℕ) (x y : List Bool) : ∀ m, m ≤ 2 * S + 1 →
    trun (δinit k q₀) 1 0 0 m true (ruler S) x y =
      (decide (m = 0), ((List.range m).map fun j =>
        enc (initRow (k := k) q₀ (decide (j = 0)) (decide (j = S)))).flatten)
  | 0, _ => by simp [trun]
  | m + 1, hm => by
    rw [trun_succ_right, trun_δinit q₀ S x y m (by omega)]
    have hb : bitAt 0 (letter 1 0 0 ((ruler S).drop (1 * m)) (x.drop (0 * m)) (y.drop (0 * m))) =
        decide (m = S) := by
      simp [letter_eq, heads, bitAt, List.getElem?_drop,
        ruler_getElem? (show m < 2 * S + 1 by omega)]
    simp only [δinit, hb, List.range_succ, List.map_append, List.flatten_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    simp

private theorem heads_eq_take {w : ℕ} {l : List Bool} (h : w ≤ l.length) :
    heads w l = (l.take w).map some := by
  apply List.ext_getElem (by simp [heads]; omega)
  intro i h1 _
  have hi : i < w := by simpa [heads] using h1
  simp [heads, List.getElem?_eq_getElem (show i < l.length by omega), List.getElem_take]

omit [DecidableEq State] in
private theorem rowAt_map {x : List Bool} (hx : x.length = rowW k State) (t : List (Option Bool)) :
    rowAt k State 0 (x.map some ++ t) = dec x := by
  unfold rowAt
  rw [List.drop_zero, List.take_append_of_le_length (by simp [hx]),
    List.take_of_length_le (by simp [hx]), List.map_map]
  have : ((fun o : Option Bool => o.getD false) ∘ some) = id := by
    funext b
    rfl
  rw [this, List.map_id]

private theorem bitAt_append {i : ℕ} {a : List (Option Bool)} (ha : a.length = i) (o : Option Bool)
    (t : List (Option Bool)) : bitAt i (a ++ o :: t) = o.getD false := by
  unfold bitAt
  rw [List.getElem?_append_right (by omega), ha, Nat.sub_self]
  simp

private theorem getD_bin {w v j : ℕ} (hv : v < 2 ^ w) : ((bin w v)[j]?).getD false = v.testBit j
    := by
  rw [getElem?_bin]
  split_ifs with h
  · rfl
  · have : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega)]
    rfl

/-- **Block $j$ of a list.** The bits $wj, \dots, wj + w - 1$. -/
def blk (w j : ℕ) (l : List Bool) : List Bool := (l.drop (w * j)).take w

private theorem flatten_blk (w : ℕ) : ∀ (N : ℕ) (l : List Bool), l.length = w * N →
    ((List.range N).map fun j => blk w j l).flatten = l
  | 0, l, h => by
    simp only [List.range_zero, List.map_nil, List.flatten_nil, List.nil_eq] at h ⊢
    exact List.length_eq_zero_iff.mp (by simpa using h)
  | N + 1, l, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have e : ((List.range N).map ((fun j => blk w j l) ∘ Nat.succ)) =
        (List.range N).map fun j => blk w j (l.drop w) := by
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, blk, List.drop_drop]
      congr 2
      rw [Nat.succ_eq_add_one]
      ring
    rw [e,
      flatten_blk w N (l.drop w) (by simp only [List.length_drop, h]; rw [Nat.mul_succ]; omega)]
    simp [blk]

/-- **Number of true entries.** `fcnt g k` counts the $j < k$ with $g(j)$. -/
def fcnt (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => fcnt g k + if g k then 1 else 0

/-- **Counting saturated at two.** -/
def cap3 (c : ℕ) : Fin 3 := if c = 0 then 0 else if c = 1 then 1 else 2

private theorem cap3_succ (c : ℕ) : (if cap3 c = 0 then (1 : Fin 3) else 2) = cap3 (c + 1) := by
  unfold cap3
  rcases Nat.lt_or_ge c 2 with h | h
  · interval_cases c <;> rfl
  · simp [show c ≠ 0 by omega, show c ≠ 1 by omega]

private theorem cap3_eq_one (c : ℕ) : cap3 c = 1 ↔ c = 1 := by
  unfold cap3
  split_ifs with h1 h2 <;> simp_all

private theorem fcnt_eq_one_of {g : ℕ → Bool} {N h : ℕ} (hh : h < N)
    (hg : ∀ j < N, g j = true ↔ j = h) :
    fcnt g N = 1 := by
  have key : ∀ k ≤ N, fcnt g k = if h < k then 1 else 0 := by
    intro k
    induction k with
    | zero => intro; simp [fcnt]
    | succ k ih =>
      intro hk
      rw [fcnt, ih (by omega)]
      by_cases hkh : k = h
      · subst hkh
        have := (hg k (by omega)).mpr rfl
        simp [this]
      · have : g k = false := by
          cases hgk : g k
          · rfl
          · exact absurd ((hg k (by omega)).mp hgk) hkh
        by_cases h1 : h < k <;> by_cases h2 : h < k + 1 <;>
          simp only [h1, h2, this, ↓reduceIte, Bool.false_eq_true] <;> omega
  simp only [key N le_rfl, hh, ↓reduceIte]

private theorem fcnt_pos_of {g : ℕ → Bool} : ∀ (M j : ℕ), j < M → g j = true → 0 < fcnt g M
  | 0, _, hj, _ => by omega
  | M + 1, j, hj, hgj => by
    rw [fcnt]
    by_cases hjM : j = M
    · subst hjM
      simp [hgj]
    · have := fcnt_pos_of M j (by omega) hgj
      omega

private theorem exists_of_fcnt_eq_one {g : ℕ → Bool} : ∀ {N : ℕ}, fcnt g N = 1 →
    ∃ hd < N, ∀ j < N, g j = true ↔ j = hd
  | 0, h => by simp [fcnt] at h
  | M + 1, h => by
    rw [fcnt] at h
    by_cases hg : g M = true
    · simp only [hg, ↓reduceIte] at h
      refine ⟨M, by omega, fun j hj => ⟨fun hj' => ?_, fun e => e ▸ hg⟩⟩
      by_contra hne
      have := fcnt_pos_of M j (by omega) hj'
      omega
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨hd, hlt, hu⟩ := exists_of_fcnt_eq_one h
      refine ⟨hd, by omega, fun j hj => ?_⟩
      by_cases hjM : j = M
      · rw [hjM]
        constructor
        · intro h'
          exact absurd h' hg
        · intro h'
          omega
      · exact hu j (by omega)

/-- **The decoded row $j$ of a list.** -/
noncomputable def rjOf (k : ℕ) (State : Type) [Fintype State] (l : List Bool) (j : ℕ) :
    Option (Row k State) :=
  dec (blk (rowW k State) j l)

omit [DecidableEq State] in
private theorem trun_δval {mlen S w : ℕ} (hw : mlen + 1 < 2 ^ w) (l d : List Bool)
    (hl : l.length = rowW k State * (2 * S + 1)) :
    ∀ K ≤ 2 * S + 1,
      let q := (trun (δval k State) (rowW k State) 0 1 K ((true, true, true, fun _ => 0) : ValSt k)
        l d (bin w (mlen + 1))).1
      q.1 = decide (K = 0) ∧
      (q.2.1 = true ↔ ∀ j < K, ∃ r, rjOf k State l j = some r ∧ r.2.2.isSome = decide (j = 0)) ∧
      ((∀ j < K, ∃ r, rjOf k State l j = some r) →
        (q.2.2.1 = true ↔ pval (fun j => ((rjOf k State l j).map (·.1)).getD false) K ≤
          (mlen + 1) % 2 ^ K) ∧
        ∀ i, q.2.2.2 i = cap3 (fcnt (fun j => ((rjOf k State l j).map
          (fun r => (r.2.1 i).1)).getD false) K)) := by
  intro K
  induction K with
  | zero =>
    intro _
    simp [trun, pval, fcnt, cap3]
  | succ K ih =>
    intro hK
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    simp only at h1 h2 h3 ⊢
    rw [trun_succ_right]
    set q := (trun (δval k State) (rowW k State) 0 1 K ((true, true, true, fun _ => 0) : ValSt k)
        l d (bin w (mlen + 1))).1 with hq
    have hlt : letter (rowW k State) 0 1 (l.drop (rowW k State * K)) (d.drop (0 * K))
        ((bin w (mlen + 1)).drop (1 * K)) =
        (blk (rowW k State) K l).map some ++ (bin w (mlen + 1))[K]? :: [] := by
      have hWK : rowW k State * K + rowW k State ≤ rowW k State * (2 * S + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [letter_eq, heads_eq_take (by rw [List.length_drop, hl]; omega)]
      simp [heads, blk, List.getElem?_drop]
    have hblk : (blk (rowW k State) K l).length = rowW k State := by
      simp only [blk, List.length_take, List.length_drop, hl]
      have : rowW k State * K + rowW k State ≤ rowW k State * (2 * S + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hnb : bitAt (rowW k State) ((blk (rowW k State) K l).map some ++
        (bin w (mlen + 1))[K]? :: []) = (mlen + 1).testBit K := by
      rw [bitAt_append (by simp [hblk]), getD_bin hw]
    rw [hlt]
    rcases hrk : rjOf k State l K with _ | r
    · have hr : rowAt k State 0 ((blk (rowW k State) K l).map some ++ (bin w (mlen + 1))[K]? :: [])
          = none := by rw [rowAt_map hblk]; exact hrk
      simp only [δval, hr]
      refine ⟨by simp, ⟨fun h => by simp at h, fun h => ?_⟩, fun h => ?_⟩
      · obtain ⟨r, hr', -⟩ := h K (by omega)
        rw [hrk] at hr'
        cases hr'
      · obtain ⟨r, hr'⟩ := h K (by omega)
        rw [hrk] at hr'
        cases hr'
    · have hr : rowAt k State 0 ((blk (rowW k State) K l).map some ++ (bin w (mlen + 1))[K]? :: [])
          = some r := by rw [rowAt_map hblk]; exact hrk
      simp only [δval, hr, hnb]
      refine ⟨by simp, ?_, fun hall => ?_⟩
      · rw [Bool.and_eq_true, h2, decide_eq_true_eq, h1]
        constructor
        · rintro ⟨hall, htop⟩ j hj
          by_cases hjK : j = K
          · subst hjK
            exact ⟨r, hrk, htop⟩
          · exact hall j (by omega)
        · intro hall
          refine ⟨fun j hj => hall j (by omega), ?_⟩
          obtain ⟨r', hr', htop⟩ := hall K (by omega)
          rw [hrk] at hr'
          cases hr'
          exact htop
      · obtain ⟨hle, hcnt⟩ := h3 (fun j hj => hall j (by omega))
        have hpl := pval_lt (fun j => ((rjOf k State l j).map (·.1)).getD false) K
        have hml : (mlen + 1) % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
        refine ⟨?_, fun i => ?_⟩
        · have hY : (mlen + 1) / 2 ^ K % 2 = if (mlen + 1).testBit K then 1 else 0 := by
            rw [testBit_eq_div_mod]
            rcases Nat.mod_two_eq_zero_or_one ((mlen + 1) / 2 ^ K) with h | h <;> simp [h]
          simp only [pval, hrk, Option.map_some, Option.getD_some]
          rw [Nat.mod_pow_succ, hY]
          cases r.1 <;> cases (mlen + 1).testBit K
          · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.mul_zero, hle]
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Nat.add_zero,
              Nat.mul_one, true_iff]
            omega
          · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, Nat.mul_zero, Nat.add_zero, false_iff, not_le]
            omega
          · simp only [↓reduceIte, Nat.mul_one, hle]
            omega
        · rw [hcnt i]
          simp only [fcnt, hrk, Option.map_some, Option.getD_some]
          cases (r.2.1 i).1
          · simp
          · simp only [↓reduceIte, cap3_succ]

omit [DecidableEq State] in
private theorem rowOf_eq_of_code {n S : ℕ} (c : WinCfg k State n S) (j : Fin (2 * S + 1)) :
    rjOf k State (code c) j = some (rowOf c j) := by
  unfold rjOf blk code
  rw [take_drop_flatten (w := rowW k State) _ (fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; exact length_enc _) j.val (by simpa using j.isLt),
    List.getElem_ofFn, dec_enc]

omit [DecidableEq State] in
/-- **The validity transducer.** Over $l$ and the binary numeral of $n + 1$ it ends in a state
whose verdict is `decide (Valid k State n S l)`. -/
theorem valid_iff {mlen S w : ℕ} (hP : PosFits mlen S) (hw : mlen + 1 < 2 ^ w) (l d : List Bool)
    (hl : l.length = width k State S) :
    accV (trun (δval k State) (rowW k State) 0 1 (2 * S + 1)
      ((true, true, true, fun _ => 0) : ValSt k) l d (bin w (mlen + 1))).1 =
      decide (Valid k State mlen S l) := by
  obtain ⟨h1, h2, h3⟩ := trun_δval (S := S) hw l d hl (2 * S + 1) le_rfl
  set q := (trun (δval k State) (rowW k State) 0 1 (2 * S + 1)
    ((true, true, true, fun _ => 0) : ValSt k) l d (bin w (mlen + 1))).1
  have hmod : (mlen + 1) % 2 ^ (2 * S + 1) = mlen + 1 := Nat.mod_eq_of_lt hP
  rw [hmod] at h3
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold accV
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, h2]
  constructor
  · rintro ⟨⟨hok, hle⟩, hcnt⟩
    have hall : ∀ j < 2 * S + 1, ∃ r, rjOf k State l j = some r := fun j hj =>
      (hok j hj).imp fun _ h => h.1
    obtain ⟨hle', hcnt'⟩ := h3 hall
    rw [hle'] at hle
    choose! r hr htop using hok
    have hcntr : ∀ i, ∃ hd < 2 * S + 1, ∀ j < 2 * S + 1, ((r j).2.1 i).1 = true ↔ j = hd := by
      intro i
      have h := hcnt i
      rw [hcnt' i] at h
      have h1' : fcnt (fun j => ((rjOf k State l j).map (fun r => (r.2.1 i).1)).getD false)
          (2 * S + 1) = 1 := (cap3_eq_one _).mp h
      obtain ⟨hd, hlt, hu⟩ := exists_of_fcnt_eq_one h1'
      refine ⟨hd, hlt, fun j hj => ?_⟩
      have := hu j hj
      rw [hr j hj] at this
      simpa using this
    choose! hd hdlt hdu using hcntr
    obtain ⟨⟨st, cl⟩, h0⟩ : ∃ p, (r 0).2.2 = some p := by
      have := htop 0 (by omega)
      rw [decide_eq_true rfl] at this
      exact Option.isSome_iff_exists.mp this
    set x := pval (fun j => ((rjOf k State l j).map (·.1)).getD false) (2 * S + 1) with hx
    let c : WinCfg k State mlen S := ⟨st, cl, ⟨x, by omega⟩, fun i => ⟨hd i, hdlt i⟩,
      fun i j => ((r j.val).2.1 i).2⟩
    refine ⟨c, ?_⟩
    have hrow : ∀ j : Fin (2 * S + 1), rowOf c j = r j.val := by
      intro j
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change x.testBit j.val = (r j.val).1
        simp only [hx, testBit_pval, hr j.val j.isLt, j.isLt, decide_true, Bool.true_and,
          Option.map_some, Option.getD_some]
      · funext i
        refine Prod.ext ?_ rfl
        change decide ((⟨hd i, hdlt i⟩ : Fin (2 * S + 1)) = j) = ((r j.val).2.1 i).1
        have := hdu i j.val j.isLt
        rw [show ((r j.val).2.1 i).1 = decide (j.val = hd i) from by
          cases hb : ((r j.val).2.1 i).1 <;> simp_all]
        simp [Fin.ext_iff, eq_comm]
      · change (if j.val = 0 then some (st, cl) else none) = (r j.val).2.2
        split_ifs with hj0
        · rw [hj0, h0]
        · have := htop j.val j.isLt
          cases h : (r j.val).2.2 with
          | none => rfl
          | some p => simp [h, hj0] at this
    unfold code
    rw [ofFn_eq_map_range _ (fun j => blk (rowW k State) j l) (fun j => by
      rw [hrow j]
      have := hr j.val j.isLt
      exact (dec_eq_some.mp this)),
      flatten_blk (rowW k State) (2 * S + 1) l hl]
  · rintro ⟨c, rfl⟩
    have hrj : ∀ j (hj : j < 2 * S + 1), rjOf k State (code c) j = some (rowOf c ⟨j, hj⟩) :=
      fun j hj => rowOf_eq_of_code c ⟨j, hj⟩
    have hall : ∀ j < 2 * S + 1, ∃ r, rjOf k State (code c) j = some r := fun j hj =>
      ⟨_, hrj j hj⟩
    obtain ⟨hle', hcnt'⟩ := h3 hall
    refine ⟨⟨fun j hj => ⟨_, hrj j hj, ?_⟩, ?_⟩, fun i => ?_⟩
    · simp only [rowOf]
      split_ifs with h <;> simp [h]
    · rw [hle']
      have e : pval (fun j => ((rjOf k State (code c) j).map (·.1)).getD false) (2 * S + 1) =
          pval (c.inputPos.val.testBit ·) (2 * S + 1) := by
        have : ∀ K ≤ 2 * S + 1, pval (fun j => ((rjOf k State (code c) j).map (·.1)).getD false) K
            = pval (c.inputPos.val.testBit ·) K := by
          intro K
          induction K with
          | zero => intro; rfl
          | succ K ihK =>
            intro hK
            simp only [pval, ihK (by omega), hrj K (by omega), Option.map_some, Option.getD_some]
            rfl
        exact this _ le_rfl
      rw [e, pval_testBit,
        Nat.mod_eq_of_lt (lt_of_lt_of_le c.inputPos.isLt (show mlen + 2 ≤ _ from hP))]
      exact Nat.lt_succ_iff.mp c.inputPos.isLt
    · rw [hcnt' i]
      have e : fcnt (fun j => ((rjOf k State (code c) j).map (fun r => (r.2.1 i).1)).getD false)
          (2 * S + 1) = 1 := by
        refine fcnt_eq_one_of (c.workPos i).isLt fun j hj => ?_
        simp [hrj j hj, rowOf, Fin.ext_iff, eq_comm]
      rw [e]
      rfl

omit [DecidableEq R] in
/-- **A dispatch over calls-free leaves makes no calls.** -/
theorem noCall_disp (r : R) : ∀ (L : ℕ) (f : List Bool → Cmd R J P), (∀ bs, NoCall (f bs)) →
    NoCall (disp r L f)
  | 0, _, h => h []
  | L + 1, _, h => ⟨noCall_disp r L _ fun _ => h _, ⟨trivial, noCall_disp r L _ fun _ => h _⟩,
      ⟨trivial, noCall_disp r L _ fun _ => h _⟩⟩

/-- **Rows of a window configuration by natural index.** -/
def rowN {n S : ℕ} (c : WinCfg k State n S) (j : ℕ) : Row k State :=
  if h : j < 2 * S + 1 then rowOf c ⟨j, h⟩ else (false, fun _ => (false, none), none)

omit [Fintype State] [DecidableEq State] in
private theorem rowN_of_lt {n S : ℕ} (c : WinCfg k State n S) {j : ℕ} (h : j < 2 * S + 1) :
    rowN c j = rowOf c ⟨j, h⟩ := by
  simp [rowN, h]

/-- **The one-step transducer after `K` rows.** -/
def stepK (q₀ : StepSt k State) (ru rv : ℕ → Row k State) (nb : ℕ → Bool) : ℕ → StepSt k State
  | 0 => q₀
  | K + 1 => stepRow (stepK q₀ ru rv nb K) (ru K) (rv K) (nb K)

private theorem forall_lt_succ_iff {p : ℕ → Prop} {K : ℕ} :
    (∀ j < K + 1, p j) ↔ (∀ j < K, p j) ∧ p K := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h K (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact h1 j h
    · exact h2

section StepK

variable (a : Option Bool) (ru rv : ℕ → Row k State) (nb : ℕ → Bool)

omit [Fintype State] in
private theorem stepK_fst : ∀ K, (stepK (stepInit a) ru rv nb K).fst = decide (K = 0)
  | 0 => rfl
  | K + 1 => by simp [stepK, stepRow]

omit [Fintype State] in
private theorem stepK_sym : ∀ K, (stepK (stepInit a) ru rv nb K).sym = a
  | 0 => rfl
  | K + 1 => by simp [stepK, stepRow, stepK_sym K]

omit [Fintype State] in
private theorem stepK_qu : ∀ K, (stepK (stepInit a) ru rv nb K).qu = if K = 0 then none else
    (ru 0).2.2
  | 0 => rfl
  | K + 1 => by
    simp only [stepK, stepRow, stepK_fst, stepK_qu K]
    cases K <;> simp

omit [Fintype State] in
private theorem stepK_qv : ∀ K, (stepK (stepInit a) ru rv nb K).qv = if K = 0 then none else
    (rv 0).2.2
  | 0 => rfl
  | K + 1 => by
    simp only [stepK, stepRow, stepK_fst, stepK_qv K]
    cases K <;> simp

omit [Fintype State] in
private theorem stepK_prevU (i : Fin k) : ∀ K, (stepK (stepInit a) ru rv nb K).prevU i =
    (decide (0 < K) && ((ru (K - 1)).2.1 i).1)
  | 0 => rfl
  | K + 1 => by simp [stepK, stepRow]

omit [Fintype State] in
private theorem stepK_prevV (i : Fin k) : ∀ K, (stepK (stepInit a) ru rv nb K).prevV i =
    (decide (0 < K) && ((rv (K - 1)).2.1 i).1)
  | 0 => rfl
  | K + 1 => by simp [stepK, stepRow]

omit [Fintype State] in
private theorem stepK_ws (i : Fin k) {hd N : ℕ}
    (hfl : ∀ j < N, ((ru j).2.1 i).1 = decide (j = hd)) :
    ∀ K ≤ N, (stepK (stepInit a) ru rv nb K).ws i =
      if hd < K then some ((ru hd).2.1 i).2 else none
  | 0, _ => by simp [stepK, stepInit]
  | K + 1, hK => by
    simp only [stepK, stepRow, hfl K (by omega), stepK_ws i hfl K (by omega)]
    by_cases h : K = hd
    · subst h
      simp
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h' : hd < K
      · simp [h', show hd < K + 1 by omega]
      · simp [h', show ¬ hd < K + 1 by omega]

omit [Fintype State] in
private theorem stepK_eqAll : ∀ K, (stepK (stepInit a) ru rv nb K).eqAll = true ↔ ∀ j < K, ru j =
    rv j
  | 0 => by simp [stepK, stepInit]
  | K + 1 => by
    simp only [stepK, stepRow, Bool.and_eq_true, decide_eq_true_eq, stepK_eqAll K,
      forall_lt_succ_iff]

omit [Fintype State] in
private theorem stepK_shZero (i : Fin k) : ∀ K, (stepK (stepInit a) ru rv nb K).shOk i .zero =
    true ↔
    ∀ j < K, ((rv j).2.1 i).1 = ((ru j).2.1 i).1
  | 0 => by simp [stepK, stepInit]
  | K + 1 => by
    simp only [stepK, stepRow, Bool.and_eq_true, beq_iff_eq, stepK_shZero i K, forall_lt_succ_iff]

omit [Fintype State] in
private theorem stepK_shPos (i : Fin k) : ∀ K, (stepK (stepInit a) ru rv nb K).shOk i .pos = true ↔
    ∀ j < K, ((rv j).2.1 i).1 = (decide (0 < j) && ((ru (j - 1)).2.1 i).1)
  | 0 => by simp [stepK, stepInit]
  | K + 1 => by
    simp only [stepK, stepRow, Bool.and_eq_true, beq_iff_eq, stepK_shPos i K, forall_lt_succ_iff,
      stepK_prevU]

omit [Fintype State] in
private theorem stepK_shNeg (i : Fin k) : ∀ K, (stepK (stepInit a) ru rv nb K).shOk i .neg = true ↔
    ∀ j < K, (decide (0 < j) && ((rv (j - 1)).2.1 i).1) = ((ru j).2.1 i).1
  | 0 => by simp [stepK, stepInit]
  | K + 1 => by
    simp only [stepK, stepRow, Bool.and_eq_true, beq_iff_eq, stepK_shNeg i K, forall_lt_succ_iff,
      stepK_prevV]

omit [Fintype State] in
private theorem stepK_wrOk (i : Fin k) (w : Option (Option Bool)) : ∀ K,
    (stepK (stepInit a) ru rv nb K).wrOk i w = true ↔ ∀ j < K, ((rv j).2.1 i).2 =
      if ((ru j).2.1 i).1 then wcell w ((ru j).2.1 i).2 else ((ru j).2.1 i).2
  | 0 => by simp [stepK, stepInit]
  | K + 1 => by
    simp only [stepK, stepRow, Bool.and_eq_true, decide_eq_true_eq, stepK_wrOk i w K,
      forall_lt_succ_iff]

omit [Fintype State] in
private theorem stepK_arith : ∀ K,
    (stepK (stepInit a) ru rv nb K).posEq =
      decide (pval (fun j => (ru j).1) K = pval (fun j => (rv j).1) K) ∧
    (stepK (stepInit a) ru rv nb K).incC = decide (pval (fun j => (ru j).1) K + 1 = 2 ^ K) ∧
    (stepK (stepInit a) ru rv nb K).incOk =
      decide ((pval (fun j => (ru j).1) K + 1 = 2 ^ K ∧ pval (fun j => (rv j).1) K = 0) ∨
        (pval (fun j => (ru j).1) K + 1 ≠ 2 ^ K ∧
          pval (fun j => (rv j).1) K = pval (fun j => (ru j).1) K + 1)) ∧
    (stepK (stepInit a) ru rv nb K).decB = decide (pval (fun j => (ru j).1) K = 0) ∧
    (stepK (stepInit a) ru rv nb K).decOk =
      decide ((pval (fun j => (ru j).1) K = 0 ∧ pval (fun j => (rv j).1) K + 1 = 2 ^ K) ∨
        (pval (fun j => (ru j).1) K ≠ 0 ∧
          pval (fun j => (rv j).1) K + 1 = pval (fun j => (ru j).1) K)) ∧
    (stepK (stepInit a) ru rv nb K).uZero = decide (pval (fun j => (ru j).1) K = 0) ∧
    (stepK (stepInit a) ru rv nb K).uEqN = decide (pval (fun j => (ru j).1) K = pval nb K)
  | 0 => by simp [stepK, stepInit, pval]
  | K + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stepK_arith K
    have hx := pval_lt (fun j => (ru j).1) K
    have hy := pval_lt (fun j => (rv j).1) K
    have hz := pval_lt nb K
    simp only [stepK, stepRow, pval, h1, h2, h3, h4, h5, h6, h7, pow_succ]
    have hb1 := Bool.eq_false_or_eq_true (ru K).1
    have hb2 := Bool.eq_false_or_eq_true (rv K).1
    have hb3 := Bool.eq_false_or_eq_true (nb K)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rcases hb1 with e1 | e1 <;> rcases hb2 with e2 | e2 <;> rcases hb3 with e3 | e3 <;>
      rw [Bool.eq_iff_iff] <;>
      simp [e1, e2, e3] <;>
      omega

end StepK

omit [DecidableEq State] in
/-- **The row coded by a full letter.** -/
theorem rowAt_map' {x : List Bool} (hx : x.length = rowW k State) :
    rowAt k State 0 (x.map some) = dec x := by
  have := rowAt_map (k := k) (State := State) hx []
  rwa [List.append_nil] at this

omit [DecidableEq State] in
private theorem rowAt_shift {x : List Bool} (hx : x.length = rowW k State)
    (t : List (Option Bool)) :
    rowAt k State (rowW k State) (x.map some ++ t) = rowAt k State 0 t := by
  unfold rowAt
  rw [List.drop_zero, List.drop_left' (by simp [hx])]

omit [DecidableEq State] in
private theorem blk_code {n S : ℕ} (c : WinCfg k State n S) {j : ℕ} (hj : j < 2 * S + 1) :
    blk (rowW k State) j (code c) = enc (rowOf c ⟨j, hj⟩) := by
  unfold blk code
  rw [take_drop_flatten (w := rowW k State) _ (fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; exact length_enc _) j (by simpa using hj),
    List.getElem_ofFn]

omit [DecidableEq State] in
/-- **Letter $j$ of a code** is the code of row $j$. -/
theorem heads_code {n S : ℕ} (c : WinCfg k State n S) {j : ℕ} (hj : j < 2 * S + 1) :
    heads (rowW k State) ((code c).drop (rowW k State * j)) = (enc (rowOf c ⟨j, hj⟩)).map some := by
  have hWj : rowW k State * j + rowW k State ≤ rowW k State * (2 * S + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  rw [heads_eq_take (by rw [List.length_drop, length_code]; unfold width; omega)]
  have := blk_code c hj
  unfold blk at this
  rw [this]

/-- **The one-step transducer as a fold.** Over two codes and the numeral of $n + 1$ it runs
`stepRow` once per row (`stepK`) and emits nothing. -/
theorem trun_δstep {n S w : ℕ} (c c' : WinCfg k State n S) (q₀ : StepSt k State)
    (hw : n + 1 < 2 ^ w) :
    ∀ K ≤ 2 * S + 1, trun (δstep k State) (rowW k State) (rowW k State) 1 K q₀ (code c) (code c')
      (bin w (n + 1)) = (stepK q₀ (rowN c) (rowN c') (fun j => (n + 1).testBit j) K, [])
  | 0, _ => rfl
  | K + 1, hK => by
    rw [trun_succ_right, trun_δstep c c' q₀ hw K (by omega)]
    have hlt : letter (rowW k State) (rowW k State) 1 ((code c).drop (rowW k State * K))
        ((code c').drop (rowW k State * K)) ((bin w (n + 1)).drop (1 * K)) =
        (enc (rowOf c ⟨K, by omega⟩)).map some ++ ((enc (rowOf c' ⟨K, by omega⟩)).map some ++
          (bin w (n + 1))[K]? :: []) := by
      rw [letter_eq, heads_code c (by omega), heads_code c' (by omega)]
      simp [heads, List.getElem?_drop]
    have h1 := rowAt_map (k := k) (State := State) (length_enc (rowOf c ⟨K, by omega⟩))
      ((enc (rowOf c' ⟨K, by omega⟩)).map some ++ (bin w (n + 1))[K]? :: [])
    have h2 : rowAt k State (rowW k State) ((enc (rowOf c ⟨K, by omega⟩)).map some ++
        ((enc (rowOf c' ⟨K, by omega⟩)).map some ++ (bin w (n + 1))[K]? :: [])) =
        some (rowOf c' ⟨K, by omega⟩) := by
      rw [rowAt_shift (length_enc _), rowAt_map (length_enc _), dec_enc]
    have h3 : bitAt (2 * rowW k State) ((enc (rowOf c ⟨K, by omega⟩)).map some ++
        ((enc (rowOf c' ⟨K, by omega⟩)).map some ++ (bin w (n + 1))[K]? :: [])) =
        (n + 1).testBit K := by
      rw [← List.append_assoc, bitAt_append (by simp [rowW, two_mul]), getD_bin hw]
    rw [hlt]
    simp only [δstep, h1, dec_enc, h2, h3, stepK, List.append_nil,
      rowN_of_lt c (show K < 2 * S + 1 by omega),
      rowN_of_lt c' (show K < 2 * S + 1 by omega)]

private theorem pval_congr {f g : ℕ → Bool} : ∀ K, (∀ j < K, f j = g j) → pval f K = pval g K
  | 0, _ => rfl
  | K + 1, h => by
    simp only [pval, pval_congr K (fun j hj => h j (by omega)), h K (by omega)]

omit [Fintype State] in
/-- **The one-step transducer decides `WStep`.** After all $2S + 1$ rows of the codes of $c$ and
$c'$, its verdict is `decide (WStep M x c c')`. -/
theorem accS_stepK [Finite State] (M : MultiTapeNTM k Bool State) (x : List Bool) {S : ℕ}
    (c c' : WinCfg k State x.length S) (hP : PosFits x.length S) :
    accS M (stepK (stepInit (inputTapeAt x c.inputPos)) (rowN c) (rowN c')
      (fun j => (x.length + 1).testBit j) (2 * S + 1)) = decide (WStep M x c c') := by
  have : Fintype State := Fintype.ofFinite State
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := stepK_arith (inputTapeAt x c.inputPos) (rowN c) (rowN c')
    (fun j => (x.length + 1).testBit j) (2 * S + 1)
  set N := 2 * S + 1 with hN
  set q := stepK (stepInit (inputTapeAt x c.inputPos)) (rowN c) (rowN c')
    (fun j => (x.length + 1).testBit j) N with hq
  have hPN : x.length + 1 < 2 ^ N := hP
  -- the rows
  have hub : pval (fun j => (rowN c j).1) N = c.inputPos.val := by
    rw [pval_congr (g := (c.inputPos.val.testBit ·)) N (fun j hj => by rw [rowN_of_lt c hj]; rfl),
      pval_testBit, Nat.mod_eq_of_lt (by have := c.inputPos.isLt; omega)]
  have hvb : pval (fun j => (rowN c' j).1) N = c'.inputPos.val := by
    rw [pval_congr (g := (c'.inputPos.val.testBit ·)) N (fun j hj => by rw [rowN_of_lt c' hj]; rfl),
      pval_testBit, Nat.mod_eq_of_lt (by have := c'.inputPos.isLt; omega)]
  have hnb : pval (fun j => (x.length + 1).testBit j) N = x.length + 1 := by
    rw [pval_testBit, Nat.mod_eq_of_lt hPN]
  have hufl : ∀ i j, j < N → ((rowN c j).2.1 i).1 = decide (j = (c.workPos i).val) := by
    intro i j hj
    rw [rowN_of_lt c hj]
    simp [rowOf, Fin.ext_iff, eq_comm]
  have hvfl : ∀ i j, j < N → ((rowN c' j).2.1 i).1 = decide (j = (c'.workPos i).val) := by
    intro i j hj
    rw [rowN_of_lt c' hj]
    simp [rowOf, Fin.ext_iff, eq_comm]
  simp only [hub, hvb, hnb] at a1 a2 a3 a4 a5 a6 a7
  have hcp := c.inputPos.isLt
  have hcp' := c'.inputPos.isLt
  -- the facts the verdict reads
  have hqu : q.qu = some (c.state, c.out) := by
    rw [hq, stepK_qu, rowN_of_lt c (show 0 < N by omega)]
    simp [rowOf]
  have hqv : q.qv = some (c'.state, c'.out) := by
    rw [hq, stepK_qv, rowN_of_lt c' (show 0 < N by omega)]
    simp [rowOf]
  have hsym : q.sym = inputTapeAt x c.inputPos := stepK_sym _ _ _ _ _
  have hws : ∀ i, (q.ws i).getD none = c.workTape i (c.workPos i) := by
    intro i
    rw [hq, stepK_ws _ _ _ _ i (fun j hj => hufl i j hj) N le_rfl]
    simp only [show (c.workPos i).val < N from (c.workPos i).isLt, ↓reduceIte, Option.getD_some]
    rw [rowN_of_lt c (c.workPos i).isLt]
    rfl
  have hpos : ∀ d : SignType, posOK q d = true ↔ c'.inputPos = moveInputPos c.inputPos d := by
    intro d
    have hm := val_moveInputPos_eq c.inputPos d
    rw [Fin.ext_iff]
    rcases d with _ | _ | _
    · simp only [SignType.cast] at hm
      simp only [posOK, a1, decide_eq_true_eq]
      constructor <;> intro h <;> omega
    · simp only [SignType.cast] at hm
      simp only [posOK, a6, a5, a1]
      split
      · rename_i h0
        simp only [decide_eq_true_eq] at h0 ⊢
        constructor <;> intro h <;> omega
      · rename_i h0
        simp only [decide_eq_true_eq] at h0 ⊢
        constructor <;> intro h <;> omega
    · simp only [SignType.cast] at hm
      simp only [posOK, a7, a3, a2, a1]
      split
      · rename_i h0
        simp only [decide_eq_true_eq] at h0 ⊢
        constructor <;> intro h <;> omega
      · rename_i h0
        simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at h0 ⊢
        constructor <;> intro h <;> omega
  have hprevU : ∀ i, q.prevU i = decide ((c.workPos i).val + 1 = N) := by
    intro i
    rw [hq, stepK_prevU, hufl i _ (by omega)]
    simp only [show 0 < N by omega, decide_true, Bool.true_and]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hprevV : ∀ i, q.prevV i = decide ((c'.workPos i).val + 1 = N) := by
    intro i
    rw [hq, stepK_prevV, hvfl i _ (by omega)]
    simp only [show 0 < N by omega, decide_true, Bool.true_and]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hsh : ∀ i d, shFin q i d = true ↔
      ((c'.workPos i : ℕ) : ℤ) = ((c.workPos i : ℕ) : ℤ) + (d : ℤ) := by
    intro i d
    have h := (c.workPos i).isLt
    have h' := (c'.workPos i).isLt
    rcases d with _ | _ | _
    · simp only [shFin, SignType.cast]
      rw [hq, stepK_shZero]
      constructor
      · intro hall
        have := hall (c.workPos i).val h
        rw [hufl i _ h, hvfl i _ h] at this
        simp only [decide_true, decide_eq_true_eq] at this
        omega
      · intro he j hj
        rw [hufl i j hj, hvfl i j hj]
        have e : (c'.workPos i).val = (c.workPos i).val := by omega
        rw [e]
    · simp only [shFin, SignType.cast, Bool.and_eq_true, Bool.not_eq_true', hprevV,
        decide_eq_false_iff_not]
      rw [hq, stepK_shNeg]
      constructor
      · rintro ⟨hall, -⟩
        have := hall (c.workPos i).val h
        rw [hufl i _ h] at this
        by_cases hz : (c.workPos i).val = 0
        · simp [hz] at this
        · rw [hvfl i _ (by omega)] at this
          simp only [decide_true, Bool.and_eq_true, decide_eq_true_eq] at this
          omega
      · intro he
        refine ⟨fun j hj => ?_, by omega⟩
        rw [hufl i j hj]
        by_cases hz : j = 0
        · subst hz
          simp only [lt_self_iff_false, decide_false, Bool.false_and]
          exact (decide_eq_false (by omega)).symm
        · rw [hvfl i _ (by omega)]
          simp only [show 0 < j by omega, decide_true, Bool.true_and]
          exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    · simp only [shFin, SignType.cast, Bool.and_eq_true, Bool.not_eq_true', hprevU,
        decide_eq_false_iff_not]
      rw [hq, stepK_shPos]
      constructor
      · rintro ⟨hall, hlast⟩
        have hlt : (c.workPos i).val + 1 < N := by omega
        have := hall ((c.workPos i).val + 1) hlt
        rw [hvfl i _ hlt, hufl i _ (by omega)] at this
        simp only [show 0 < (c.workPos i).val + 1 by omega, decide_true, Bool.true_and,
          Nat.add_sub_cancel] at this
        have := of_decide_eq_true this
        omega
      · intro he
        refine ⟨fun j hj => ?_, by omega⟩
        rw [hvfl i j hj]
        by_cases hz : j = 0
        · subst hz
          simp only [lt_self_iff_false, decide_false, Bool.false_and]
          exact decide_eq_false (by omega)
        · rw [hufl i _ (by omega)]
          simp only [show 0 < j by omega, decide_true, Bool.true_and]
          exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hwr : ∀ i w, q.wrOk i w = true ↔ c'.workTape i = wwrite w (c.workTape i) (c.workPos i) := by
    intro i w
    rw [hq, stepK_wrOk]
    constructor
    · intro hall
      funext j
      have := hall j.val j.isLt
      rw [rowN_of_lt c j.isLt, rowN_of_lt c' j.isLt] at this
      simp only [rowOf, Fin.eta] at this
      rw [this]
      cases w with
      | none => simp [wwrite, wcell]
      | some b =>
        simp only [wwrite, wcell, Function.update_apply]
        by_cases hj : c.workPos i = j
        · simp [hj]
        · simp [hj, Ne.symm hj]
    · intro he j hj
      rw [rowN_of_lt c hj, rowN_of_lt c' hj]
      simp only [rowOf]
      rw [he]
      cases w with
      | none => simp [wwrite, wcell]
      | some b =>
        simp only [wwrite, wcell, Function.update_apply]
        by_cases hj' : c.workPos i = ⟨j, hj⟩
        · simp [hj']
        · simp [hj', Ne.symm hj']
  have heq : q.eqAll = true ↔ c = c' := by
    rw [hq, stepK_eqAll]
    constructor
    · intro hall
      apply code_injective hP
      unfold code
      congr 1
      apply List.ofFn_inj.mpr
      funext j
      have := hall j.val j.isLt
      rw [rowN_of_lt c j.isLt, rowN_of_lt c' j.isLt] at this
      simp only [Fin.eta] at this
      rw [this]
    · rintro rfl j _
      rfl
  -- the verdict
  unfold accS
  rw [hqu]
  rcases hs : c.state with _ | st
  · dsimp only
    rw [Bool.eq_iff_iff, heq, decide_eq_true_eq, wstep_none hs]
    exact eq_comm
  · dsimp only
    refine decide_eq_decide.mpr ?_
    rw [wstep_some hs]
    refine exists_congr fun a => ?_
    rw [hsym, hqv, hpos]
    simp only [Option.some.injEq, Prod.mk.injEq]
    simp only [hws]
    simp only [hsh, hwr]
    simp only [forall_and]
    tauto

omit [DecidableEq State] in
/-- **The register bound unfolded.** -/
theorem le_rB (S : ℕ) : (8 * rowW k State + 2 * Fintype.card (StepSt k State) +
    2 * Fintype.card (ValSt k) + 64) * (2 * S + 2) = rB k State S := rfl

end Routines

end Cslib.Complexity.ConfigGraph
