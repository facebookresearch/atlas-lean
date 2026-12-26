/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.CountingRegularAlphabet
public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
public import Mathlib.Computability.DFA
import CSLibExt.Computability.Languages.RegularHomImage
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Counting with a reversal-bounded work tape or pushdown

The accepted language of an unambiguous reversal-bounded machine has a regular counting
witness after intersection with any regular language. The witness alphabet has one more
letter than the input alphabet.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CountingRegularWanted

/-- A nondeterministic machine with one one-way read-only input tape, whose head never moves
left, and one two-way worktape. The unused output tape of CSLib's model emits nothing;
accepting states have no successors. The worktape alphabet is `Option Γ`, with `none` the
blank symbol. -/
structure TapeAcceptor (Γ Q : Type*) extends Turing.MultiTapeNTM 1 Γ Q where
  accept : Set Q
  oneWay : ∀ q i t a, Tr q i t a → a.inputTape ≠ .neg
  noOutput : ∀ q i t a, Tr q i t a → a.output = none
  acceptHalting : ∀ q ∈ accept, ∀ i t a, ¬ Tr q i t a

/-- Primitive pushdown operations. Replacement changes the top symbol without changing
height, and popping or replacing an empty stack is forbidden. -/
inductive StackOp (Γ : Type*) where
  | keep
  | push (symbol : Γ)
  | pop
  | replace (symbol : Γ)

/-- Apply a primitive operation to a stack, whose first element is its top. -/
def StackOp.apply {Γ : Type*} : StackOp Γ → List Γ → Option (List Γ)
  | .keep, s => some s
  | .push a, s => some (a :: s)
  | .pop, [] => none
  | .pop, _ :: s => some s
  | .replace _, [] => none
  | .replace a, _ :: s => some (a :: s)

/-- A pushdown transition optionally advances the read-only input head by one cell. -/
structure PushdownAction (Γ Q : Type*) where
  state : Q
  consume : Bool
  stack : StackOp Γ

/-- A nondeterministic pushdown automaton with empty initial stack and halting accepting
states. Its transitions read the input symbol and the stack top, with `none` denoting an
input boundary or the empty stack, respectively. -/
structure PushdownAcceptor (Γ Q : Type*) where
  initial : Q
  accept : Set Q
  Tr : Q → Option Γ → Option Γ → PushdownAction Γ Q → Prop
  acceptHalting : ∀ q ∈ accept, ∀ i t a, ¬ Tr q i t a

/-- A pushdown configuration on a fixed input. Positions `0` and `w.length + 1` are the
input boundaries, as in CSLib's Turing-machine configurations. -/
structure PushdownCfg (Γ Q : Type*) (w : List Γ) where
  state : Q
  inputPos : Fin (w.length + 2)
  stack : List Γ

/-- A pushdown step applies one allowed stack operation and either stays on the current
input cell or advances right. -/
def PushdownAcceptor.Step {Γ Q : Type*} {w : List Γ} (M : PushdownAcceptor Γ Q)
    (c d : PushdownCfg Γ Q w) : Prop :=
  ∃ a : PushdownAction Γ Q,
    M.Tr c.state (if c.inputPos = 0 then none else w[c.inputPos.val - 1]?)
      c.stack.head? a ∧
    a.stack.apply c.stack = some d.stack ∧ d.state = a.state ∧
    d.inputPos = Turing.moveInputPos c.inputPos (if a.consume then .pos else .zero)

/-- A finite pushdown computation starts on the first input symbol, with an empty stack.
The initial input position is `1`, which is the right boundary for the empty word. -/
def PushdownAcceptor.Computation {Γ Q : Type*} (M : PushdownAcceptor Γ Q) (w : List Γ) :=
  {p : RelSeries {(c, d) : PushdownCfg Γ Q w × PushdownCfg Γ Q w | M.Step c d} //
    p.head = ⟨M.initial, 1, []⟩}

/-- The machine models of the counting-regularity theorem: a tape acceptor (`TapeAcceptor`)
or a pushdown acceptor (`PushdownAcceptor`). -/
inductive Machine (Γ Q : Type*) where
  | turing (M : TapeAcceptor Γ Q)
  | pushdown (M : PushdownAcceptor Γ Q)

/-- Finite computations in the chosen machine model. -/
def Machine.Computation {Γ Q : Type*} : Machine Γ Q → List Γ → Type _
  | .turing M, w => M.toMultiTapeNTM.ComputationPath w
  | .pushdown M, w => M.Computation w

/-- An accepting computation has consumed the entire input and ends in an accepting state.
Halting accepting states exclude continuations and padded copies of accepting computations. -/
def Machine.Accepting {Γ Q : Type*} {w : List Γ} (M : Machine Γ Q) :
    M.Computation w → Prop :=
  match M with
  | .turing T => fun p =>
      p.last.inputPos.val = w.length + 1 ∧ ∃ q ∈ T.accept, p.last.state = some q
  | .pushdown P => fun p =>
      p.val.last.inputPos.val = w.length + 1 ∧ p.val.last.state ∈ P.accept

/-- The language accepted on input letters embedded into the machine's alphabet. -/
def Machine.language {α Γ Q : Type*} (M : Machine Γ Q) (ι : α ↪ Γ) : Language α :=
  {w | ∃ p : M.Computation (w.map ι), M.Accepting p}

/-- Unambiguity means at most one accepting computation for every input word. -/
def Machine.IsUnambiguous {α Γ Q : Type*} (M : Machine Γ Q) (ι : α ↪ Γ) : Prop :=
  ∀ (w : List α) (p q : M.Computation (w.map ι)),
    M.Accepting p → M.Accepting q → p = q

/-- Count changes between nonzero successive movements, ignoring stationary steps. -/
def reversalCount (displacements : List ℤ) : ℕ :=
  let moves := displacements.filter (fun d => d ≠ 0)
  ((moves.zip moves.tail).filter (fun pair => pair.1 ≠ pair.2)).length

/-- Work-head displacements for a Turing computation, or stack-height displacements for a
pushdown computation. Each displacement is `-1`, `0`, or `1`. -/
def Machine.displacements {Γ Q : Type*} {w : List Γ} (M : Machine Γ Q) :
    M.Computation w → List ℤ :=
  match M with
  | .turing _ => fun p =>
      List.ofFn fun i : Fin p.toRunPath.length =>
        (p.toRunPath i.succ).workTapePos 0 - (p.toRunPath i.castSucc).workTapePos 0
  | .pushdown _ => fun p =>
      List.ofFn fun i : Fin p.val.length =>
        ((p.val i.succ).stack.length : ℤ) - ((p.val i.castSucc).stack.length : ℤ)

/-- One fixed reversal bound applies to every finite computation on every input, including
nonaccepting computations. For pushdowns it bounds alternations between pushes and pops. -/
def Machine.IsReversalBounded {α Γ Q : Type*} (M : Machine Γ Q) (ι : α ↪ Γ) : Prop :=
  ∃ r : ℕ, ∀ (w : List α) (p : M.Computation (w.map ι)),
    reversalCount (M.displacements p) ≤ r

end Cslib.CountingRegularWanted

end

namespace Cslib.CountingRegularWanted

/-
Represent the two halves of the work tape by stacks, keeping the scanned symbol in the
control. During each sweep only one stack can grow. Interleaved markers record consumed
letters with the sweep number. They travel with the cells but are invisible to the machine.
Reading markers in physical order gives a regular language; reading by sweep in alternating
directions recovers the input. The event list records just movement and consumption, so
different actions inducing the same path do not produce different codes.
-/

variable {X Q Y : Type*}

-- A pair of stacks recognized by finite summaries read from the bottom up.
private def Stable (f : List X → Y) : Prop :=
  ∀ {l r}, f l = f r → ∀ x, f (x :: l) = f (x :: r)

private def Recognized (P : Q → List X → List X → Prop) : Prop :=
  ∃ (n : ℕ) (f : List X → Fin n), Stable f ∧
    ∀ {q l r l' r'}, f l = f l' → f r = f r' → P q l r → P q l' r'

private theorem recognized_of [Finite Y] {P : Q → List X → List X → Prop}
    (f : List X → Y) (h : Stable f)
    (hp : ∀ {q l r l' r'}, f l = f l' → f r = f r' → P q l r → P q l' r') :
    Recognized P := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Y
  exact ⟨n, e ∘ f, fun he x => congrArg e (h (e.injective he) x),
    fun hl hr => hp (e.injective hl) (e.injective hr)⟩

private theorem fiber_regular {n : ℕ} {f : List X → Fin n} (hf : Stable f) (i : Fin n) :
    Language.IsRegular {w | f w = i} := by
  classical
  let rep (j : Fin n) := if h : ∃ l, f l = j then h.choose else []
  let D : DFA X (Fin n) := ⟨fun j x => f (x :: rep j), f [], {i}⟩
  have eval (w : List X) : D.eval w.reverse = f w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.reverse_cons, DFA.eval_append_singleton, ih]
      apply hf _ x
      have h : ∃ l, f l = f w := ⟨w, rfl⟩
      simpa only [rep, dite_eq_left h] using h.choose_spec
  apply Language.isRegular_reverse_iff.mp
  refine ⟨_, inferInstance, D, ?_⟩
  ext w
  change D.eval w = i ↔ f w.reverse = i
  rw [← eval, List.reverse_reverse]

private def display (P : Q → List X → List X → Prop) (F : Q → Prop) : Language X :=
  {w | ∃ q l r, P q l r ∧ F q ∧ l.reverse ++ r = w}

private theorem Recognized.display_regular {P : Q → List X → List X → Prop}
    (hp : Recognized P) (F : Q → Prop) : (display P F).IsRegular := by
  obtain ⟨n, f, hf, h⟩ := hp
  let s : Set (Fin n × Fin n) := {p | ∃ q l r, P q l r ∧ F q ∧ f l = p.1 ∧ f r = p.2}
  let A (i : Fin n) : Language X := {w | f w = i}
  have he : display P F = ⨆ p ∈ s, (A p.1).reverse * A p.2 := by
    ext w
    simp only [Language.mem_iSup, Language.mem_mul, Language.mem_reverse]
    constructor
    · rintro ⟨q, l, r, hp, hq, rfl⟩
      exact ⟨(f l, f r), ⟨q, l, r, hp, hq, rfl, rfl⟩, l.reverse,
        congrArg f (List.reverse_reverse l), r, rfl, rfl⟩
    · rintro ⟨p, ⟨q, l, r, hp, hq, hl, hr⟩, a, ha, b, hb, rfl⟩
      exact ⟨q, a.reverse, b, h (hl.trans (Eq.symm ha)) (hr.trans (Eq.symm hb)) hp, hq,
        by rw [List.reverse_reverse]⟩
  rw [he]
  exact Cslib.Language.IsRegular.iSup fun _ _ => Cslib.Language.IsRegular.mul
    (Language.isRegular_reverse_iff.mpr (fiber_regular hf _)) (fiber_regular hf _)

-- A sweep reads only from the right stack and pushes only onto the left stack.
private abbrev Rules (Q X : Type*) := Q → Option X → Option X → Bool → Q → Prop

private inductive Sweep (P : Q → List X → List X → Prop) (E : Rules Q X) :
    Q → List X → List X → Prop where
  | start {q l r} (h : P q l r) : Sweep P E q l r
  | step {q l r a b z q'} (h : Sweep P E q l (a.toList ++ r))
      (e : E q a b z q') (hz : z = true → r = []) : Sweep P E q' (b.toList ++ l) r

private theorem sweep_right {P : Q → List X → List X → Prop} {E : Rules Q X}
    {f : List X → Y} (hf : Stable f)
    (hp : ∀ {q l r r'}, f r = f r' → P q l r → P q l r')
    {q l r} (h : Sweep P E q l r) {s} (hs : f r = f s) (he : r.isEmpty = s.isEmpty) :
    Sweep P E q l s := by
  induction h generalizing s with
  | start h => exact .start (hp hs h)
  | @step q l r a b z q' h e hz ih =>
    refine .step (a := a) (ih ?_ ?_) e ?_
    · cases a with
      | none => exact hs
      | some x => exact hf hs x
    · cases a <;> simp [he]
    · intro htrue
      rw [hz htrue] at he
      cases s <;> simp_all

private theorem sweep_cons {P : Q → List X → List X → Prop} {E : Rules Q X}
    {l l' : List X} {x : X}
    (hp : ∀ {q r}, P q (x :: l) r → P q (x :: l') r)
    (hr : ∀ {q r}, Sweep P E q l r → Sweep P E q l' r)
    {q r} (h : Sweep P E q (x :: l) r) : Sweep P E q (x :: l') r := by
  generalize he : x :: l = t at h
  induction h with
  | start h => rw [← he] at h; exact .start (hp h)
  | @step q m r a b z q' h e hz ih =>
    cases b with
    | none => exact .step (ih he) e hz
    | some y =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact .step (hr h) e hz

-- The right stack is only shortened, so its old summary and emptiness suffice.
-- For the growing stack, also remember which controls and right summaries can
-- occur with it. `sweep_cons` shows this extra finite table respects a push.
private theorem Recognized.sweep [Finite Q] {P : Q → List X → List X → Prop}
    (hp : Recognized P) (E : Rules Q X) : Recognized (Sweep P E) := by
  obtain ⟨n, f, hf, h⟩ := hp
  let seen (l : List X) (q : Q) (j : Fin n) (b : Bool) :=
    ∃ r, f r = j ∧ r.isEmpty = b ∧ Sweep P E q l r
  let g (l : List X) := (f l, l.isEmpty, seen l)
  have left {l l' : List X} (hl : g l = g l') {q r} (hr : Sweep P E q l r) :
      Sweep P E q l' r := by
    have hu : seen l' q (f r) r.isEmpty := by
      rw [← show seen l = seen l' from congrArg (fun t => t.2.2) hl]
      exact ⟨r, rfl, rfl, hr⟩
    obtain ⟨s, hs, he, h'⟩ := hu
    exact sweep_right (f := f) (P := P) hf (fun eq => h rfl eq) h' hs he
  have cons {l l' : List X} (hl : g l = g l') (x : X) {q j b}
      (u : seen (x :: l) q j b) : seen (x :: l') q j b := by
    obtain ⟨r, hr, he, hu⟩ := u
    exact ⟨r, hr, he, sweep_cons (fun h0 => h (hf (congrArg Prod.fst hl) x) rfl h0)
      (fun h0 => left hl h0) hu⟩
  apply recognized_of g
  · intro l l' hl x
    refine Prod.ext (hf (congrArg Prod.fst hl) x) (Prod.ext rfl ?_)
    funext q j b
    exact propext ⟨cons hl x, cons hl.symm x⟩
  · intro q l r l' r' hl hr h0
    exact sweep_right (f := f) (P := P) hf (fun eq => h rfl eq) (left hl h0) (congrArg Prod.fst hr)
      (congrArg (fun t => t.2.1) hr)

variable {A B G : Type*}

-- Each marker records one input letter, not a work cell. A head move passes all
-- intervening markers, in order, before reading the next cell (or a blank).
private def pull (blank : G) (l : List (G ⊕ B)) : List (G ⊕ B) → G × List (G ⊕ B) × List (G ⊕ B)
  | [] => (blank, l, [])
  | .inl x :: r => (x, l, r)
  | .inr b :: r => pull blank (.inr b :: l) r

private def mark (o : Option B) (l : List (G ⊕ B)) := (o.map Sum.inr).toList ++ l

private def advance (blank x : G) (o : Option B) (l r : List (G ⊕ B)) :=
  let p := pull blank (mark o l) r
  (Sum.inl x :: p.2.1, p.2.2)

private abbrev Program (Q G B : Type*) := Q → Option B → Option (G × G) → Q → Prop

private inductive Micro (blank : G) (T : Program Q G B) : Rules (Q ⊕ (Q × Option B)) (G ⊕ B)
  | stay {q o q'} (h : T q o none q') :
      Micro blank T (.inl q) none (o.map Sum.inr) false (.inl q')
  | beginMove (q o) : Micro blank T (.inl q) none (o.map Sum.inr) false (.inr (q, o))
  | pass (q b) : Micro blank T (.inr q) (some (.inr b)) (some (.inr b)) false (.inr q)
  | cell {q o x y q'} (h : T q o (some (x, y)) q') :
      Micro blank T (.inr (q, o)) (some (.inl y)) (some (.inl x)) false (.inl q')
  | outside {q o x q'} (h : T q o (some (x, blank)) q') :
      Micro blank T (.inr (q, o)) none (some (.inl x)) true (.inl q')

private def base (P : Q → List X → List X → Prop) {Z : Type*} : Q ⊕ Z → List X → List X → Prop
  | .inl q => P q
  | .inr _ => fun _ _ => False

private def scan (blank : G) (P : Q → List (G ⊕ B) → List (G ⊕ B) → Prop)
    (T : Program Q G B) (q : Q) (l r : List (G ⊕ B)) :=
  Sweep (base P) (Micro blank T) (.inl q) l r

section Scan

variable {blank : G} {P : Q → List (G ⊕ B) → List (G ⊕ B) → Prop} {T : Program Q G B}

private theorem Recognized.scan [Finite Q] [Finite B] (hp : Recognized P) (blank : G)
    (T : Program Q G B) : Recognized (scan blank P T) := by
  have hb : Recognized (base (Z := Q × Option B) P) := by
    obtain ⟨n, f, hf, h⟩ := hp
    refine ⟨n, f, hf, ?_⟩
    rintro (q | q) l r l' r' hl hr
    · exact h hl hr
    · exact id
  obtain ⟨n, f, hf, h⟩ := hb.sweep (Micro blank T)
  exact ⟨n, f, hf, fun {q} => @h (.inl q)⟩

private theorem scan_move {q l r o x q'} (h : scan blank P T q l r)
    (ht : T q o (some (x, (pull blank (mark o l) r).1)) q') :
    scan blank P T q' (advance blank x o l r).1 (advance blank x o l r).2 := by
  have hs : Sweep (base P) (Micro blank T) (.inr (q, o)) (mark o l) r :=
    Sweep.step (a := none) h (Micro.beginMove q o) (by simp)
  unfold advance scan
  generalize mark o l = m at hs ht ⊢
  clear h
  induction r generalizing m with
  | nil =>
    change T q o (some (x, blank)) q' at ht
    exact Sweep.step (a := none) (b := some (.inl x)) (l := m) (r := []) hs
      (Micro.outside ht) (fun _ => rfl)
  | cons c r ih =>
    cases c with
    | inl y =>
      change T q o (some (x, y)) q' at ht
      exact Sweep.step (a := some (.inl y)) (b := some (.inl x)) (l := m) (r := r)
        hs (Micro.cell ht) (by simp)
    | inr b =>
      exact ih (.inr b :: m) (Sweep.step (X := G ⊕ B) (l := m) (r := r)
        (a := some (.inr b)) (b := some (.inr b)) hs (Micro.pass _ b) (by simp)) ht

private theorem scan_induction (D : Q → List (G ⊕ B) → List (G ⊕ B) → Prop)
    (start : ∀ {q l r}, P q l r → D q l r)
    (stay : ∀ {q l r o q'}, D q l r → T q o none q' → D q' (mark o l) r)
    (move : ∀ {q l r o x q'}, D q l r → T q o (some (x, (pull blank (mark o l) r).1)) q' →
      D q' (advance blank x o l r).1 (advance blank x o l r).2)
    {q l r} (h : scan blank P T q l r) : D q l r := by
  let Inv : Q ⊕ (Q × Option B) → List (G ⊕ B) → List (G ⊕ B) → Prop
    | .inl p => D p
    | .inr (p, o) => fun a b => ∀ x p', T p o (some (x, (pull blank a b).1)) p' →
        D p' (.inl x :: (pull blank a b).2.1) (pull blank a b).2.2
  change Inv (.inl q) l r
  unfold scan at h
  generalize he : (Sum.inl q : Q ⊕ (Q × Option B)) = z at h ⊢
  clear he
  induction h with
  | @start q l r h => cases q with
    | inl p => exact start h
    | inr p => exact False.elim h
  | @step q l r a b z q' h e hz ih =>
    cases e with
    | stay ht => exact stay ih ht
    | beginMove p o => exact fun _ _ ht => move ih ht
    | pass p b => exact ih
    | cell ht => exact ih _ _ ht
    | outside ht =>
      specialize hz rfl
      subst r
      exact ih _ _ ht

end Scan

private abbrev Event (A : Type*) := Option Bool × Option A

-- Number the sweeps starting at zero, initially to the right. The stack at the
-- front of a sweep is always the second stack; a turn exchanges the two.
private def right : ℕ → Bool
  | 0 => true
  | i + 1 => !right i

private structure Device (A G Q : Type*) where
  blank : G
  start : Q → Prop
  stop : Q → Prop
  tr : Q → Option A → Option (Bool × G × G) → Q → Prop

private inductive Walk (M : Device A G Q) (tag : ℕ → A → B) :
    ℕ → List (Event A) → Q → List (G ⊕ B) → List (G ⊕ B) → Prop where
  | init {q} (h : M.start q) : Walk M tag 0 [] q [] []
  | stay {i t q l r a p} (h : Walk M tag i t q l r) (e : M.tr q a none p) :
      Walk M tag i ((none, a) :: t) p (mark (a.map (tag i)) l) r
  | go {i t q l r a x p} (h : Walk M tag i t q l r)
      (e : M.tr q a (some (right i, x, (pull M.blank (mark (a.map (tag i)) l) r).1)) p) :
      Walk M tag i ((some (right i), a) :: t) p
        (advance M.blank x (a.map (tag i)) l r).1 (advance M.blank x (a.map (tag i)) l r).2
  | turn {i t q l r a x p} (h : Walk M tag i t q l r)
      (e : M.tr q a (some (right (i + 1), x,
        (pull M.blank (mark (a.map (tag (i + 1))) r) l).1)) p) :
      Walk M tag (i + 1) ((some (right (i + 1)), a) :: t) p
        (advance M.blank x (a.map (tag (i + 1))) r l).1
        (advance M.blank x (a.map (tag (i + 1))) r l).2

section Stages

variable (M : Device A G Q) (tag : ℕ → A → B)

private def stage (i : ℕ) (q : Q) (l r : List (G ⊕ B)) := ∃ t, Walk M tag i t q l r

-- The extra bit is set only before the first move of a new sweep. This fixes
-- which sweep owns the stationary transitions at the turning point.
private def seed : ℕ → Q × Bool → List (G ⊕ B) → List (G ⊕ B) → Prop
  | 0, (q, b), l, r => b = false ∧ M.start q ∧ l = [] ∧ r = []
  | i + 1, (q, b), l, r => b = true ∧ stage M tag i q r l

private def program (i : ℕ) : Program (Q × Bool) G B := fun q o m p =>
  p.2 = false ∧ (m = none → q.2 = false) ∧
    ∃ a, o = a.map (tag i) ∧ M.tr q.1 a (m.map fun xy => (right i, xy)) p.1

private theorem stage_iff (i : ℕ) (q : Q) (l r : List (G ⊕ B)) :
    stage M tag i q l r ↔ scan M.blank (seed M tag i) (program M tag i) (q, false) l r := by
  constructor
  · rintro ⟨t, ht⟩
    induction ht with
    | init h => exact Sweep.start ⟨rfl, h, rfl, rfl⟩
    | @stay i t q l r a p h e ih =>
      exact Sweep.step (a := none) (b := (a.map (tag i)).map Sum.inr) ih
        (Micro.stay (q := (q, false)) (o := a.map (tag i)) ⟨rfl, fun _ => rfl, a, rfl, e⟩)
        (by simp)
    | @go i t q l r a x p h e ih =>
      exact scan_move (x := x) (o := a.map (tag i)) ih ⟨rfl, by simp, a, rfl, e⟩
    | @turn i t q l r a x p h e _ =>
      have hs : scan M.blank (seed M tag (i + 1)) (program M tag (i + 1)) (q, true) r l :=
        Sweep.start ⟨rfl, t, h⟩
      exact scan_move (x := x) (o := a.map (tag (i + 1))) hs ⟨rfl, by simp, a, rfl, e⟩
  · intro hs
    let D (p : Q × Bool) (a b : List (G ⊕ B)) :=
      if p.2 then seed M tag i p a b else stage M tag i p.1 a b
    suffices D (q, false) l r from this
    refine scan_induction (P := seed M tag i) (T := program M tag i) (blank := M.blank)
      D ?_ ?_ ?_ hs
    · rintro ⟨p, b⟩ u v h
      cases i with
      | zero => obtain ⟨rfl, h, rfl, rfl⟩ := h; exact ⟨[], Walk.init h⟩
      | succ i => obtain ⟨rfl, h⟩ := h; exact And.intro rfl h
    · rintro ⟨q, b⟩ u v o ⟨p, c⟩ h ⟨hc, hb, a, rfl, e⟩
      change c = false at hc
      have : b = false := hb rfl
      subst b c
      change stage M tag i q u v at h
      obtain ⟨t, h⟩ := h
      exact ⟨_, Walk.stay h e⟩
    · rintro ⟨q, b⟩ u v o x ⟨p, c⟩ h ⟨hc, _, a, rfl, e⟩
      change c = false at hc
      subst c
      cases b with
      | false =>
        change stage M tag i q u v at h
        obtain ⟨t, h⟩ := h
        exact ⟨_, Walk.go (x := x) h e⟩
      | true =>
        change seed M tag i (q, true) u v at h
        cases i with
        | zero => simp [seed] at h
        | succ i => obtain ⟨_, t, h⟩ := h; exact ⟨_, Walk.turn (x := x) h e⟩

private theorem stage_recognized [Finite Q] [Finite B] (i : ℕ) : Recognized (stage M tag i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hs : Recognized (seed M tag i) := by
      cases i with
      | zero =>
        apply recognized_of List.isEmpty
        · exact fun _ _ => rfl
        · rintro ⟨q, b⟩ l r l' r' hl hr ⟨rfl, h, rfl, rfl⟩
          cases l' <;> cases r' <;> simp_all [seed]
      | succ j =>
        obtain ⟨n, f, hf, h⟩ := ih j (by omega)
        refine ⟨n, f, hf, ?_⟩
        rintro ⟨q, b⟩ l r l' r' hl hr ⟨rfl, hu⟩
        exact ⟨rfl, h hr hl hu⟩
    obtain ⟨n, f, hf, h⟩ := hs.scan M.blank (program M tag i)
    exact ⟨n, f, hf, fun hl hr hu => (stage_iff M tag _ _ _ _).mpr
      (h hl hr ((stage_iff M tag _ _ _ _).mp hu))⟩

end Stages

-- Forget work symbols without forgetting their positions. The resulting two
-- stacks depend only on the sequence of head moves and input reads.
private def shape (l : List (G ⊕ B)) : List (Unit ⊕ B) := l.map (Sum.map (fun _ => ()) id)

private theorem shape_mark (o : Option B) (l : List (G ⊕ B)) :
    shape (mark o l) = mark o (shape l) := by cases o <;> rfl

private theorem shape_pull (d : G) (l r : List (G ⊕ B)) :
    (shape (pull d l r).2.1, shape (pull d l r).2.2) = (pull () (shape l) (shape r)).2 := by
  induction r generalizing l with
  | nil => rfl
  | cons c r ih => cases c with
    | inl x => rfl
    | inr b => exact ih (.inr b :: l)

private theorem shape_advance (d x : G) (o : Option B) (l r : List (G ⊕ B)) :
    (shape (advance d x o l r).1, shape (advance d x o l r).2) =
      advance () () o (shape l) (shape r) := by
  have h := shape_pull d (mark o l) r
  rw [shape_mark] at h
  exact congrArg (fun p => (Sum.inl () :: p.1, p.2)) h

private theorem Walk.unique {M : Device A G Q} {tag : ℕ → A → B} {i j t q l r p u v}
    (h : Walk M tag i t q l r) (k : Walk M tag j t p u v) :
    i = j ∧ shape l = shape u ∧ shape r = shape v := by
  induction h generalizing j p u v with
  | init => cases k; exact ⟨rfl, rfl, rfl⟩
  | stay _ _ ih =>
    cases k with
    | stay h _ =>
      obtain ⟨rfl, hl, hr⟩ := ih h
      exact ⟨rfl, by rw [shape_mark, shape_mark, hl], hr⟩
  | go _ _ ih =>
    generalize he : right _ = dir at k
    cases k with
    | go h _ =>
      obtain ⟨rfl, hl, hr⟩ := ih h
      refine ⟨rfl, Prod.mk.inj ?_⟩
      rw [shape_advance, shape_advance, hl, hr]
    | turn h _ => obtain ⟨rfl, _⟩ := ih h; simp [right] at he
  | turn _ _ ih =>
    generalize he : right (_ + 1) = dir at k
    cases k with
    | go h _ => obtain ⟨rfl, _⟩ := ih h; simp [right] at he
    | turn h _ =>
      obtain ⟨rfl, hl, hr⟩ := ih h
      refine ⟨rfl, Prod.mk.inj ?_⟩
      rw [shape_advance, shape_advance, hl, hr]

private def labels (l : List (G ⊕ B)) := l.filterMap Sum.getRight?

private def stream (l r : List (G ⊕ B)) := (labels l).reverse ++ labels r

private theorem labels_shape (l : List (G ⊕ B)) : labels (shape l) = labels l := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c with
    | inl x => exact ih
    | inr y => exact congrArg (y :: ·) ih

private theorem stream_pull (d : G) (l r : List (G ⊕ B)) :
    stream (pull d l r).2.1 (pull d l r).2.2 = stream l r := by
  induction r generalizing l with
  | nil => rfl
  | cons c r ih => cases c with
    | inl x => rfl
    | inr b =>
      rw [pull, ih]
      simp [stream, labels, Sum.getRight?]

private theorem stream_advance (d x : G) (o : Option B) (l r : List (G ⊕ B)) :
    stream (advance d x o l r).1 (advance d x o l r).2 = stream (mark o l) r :=
  stream_pull d (mark o l) r

private theorem stream_mark (o : Option B) (l r : List (G ⊕ B)) :
    stream (mark o l) r = (labels l).reverse ++ o.toList ++ labels r := by
  cases o <;> simp [stream, mark, labels, Sum.getRight?]

private theorem stream_swap (l r : List (G ⊕ B)) : stream r l = (stream l r).reverse := by
  simp [stream]

private def orient (i : ℕ) (w : List B) := if right i then w else w.reverse

private theorem orient_succ (i : ℕ) (w : List B) : orient (i + 1) w.reverse = orient i w := by
  cases h : right i <;> simp [orient, right, h]

private theorem orient_twice (i : ℕ) (w : List B) : orient i (orient i w) = w := by
  cases h : right i <;> simp [orient, h]

private def code (i : ℕ) (l r : List (G ⊕ B)) := orient i (stream l r)

private theorem Walk.code_eq {M : Device A G Q} {tag : ℕ → A → B} {i j t q l r p u v}
    (h : Walk M tag i t q l r) (k : Walk M tag j t p u v) : code i l r = code j u v := by
  obtain ⟨rfl, hl, hr⟩ := h.unique k
  simp only [code, stream, ← labels_shape l, ← labels_shape r, hl, hr,
    labels_shape u, labels_shape v]

private def codes (M : Device A G Q) (tag : ℕ → A → B) (N : ℕ) : Language B :=
  {w | ∃ i ≤ N, ∃ t q l r, Walk M tag i t q l r ∧ M.stop q ∧ code i l r = w}

private theorem codes_regular [Finite G] [Finite Q] [Finite B] (M : Device A G Q)
    (tag : ℕ → A → B) (N : ℕ) : (codes M tag N).IsRegular := by
  let V (i : Fin (N + 1)) : Language B :=
    labels '' display (stage M tag i.val) M.stop
  have hV (i) : (V i).IsRegular := by
    have h := (stage_recognized M tag i.val).display_regular M.stop
    have he : (labels (G := G) (B := B)) = fun w =>
        (w.map (fun x => x.getRight?.toList)).flatten := by
      funext w
      rw [labels, List.filterMap_eq_flatMap_toList, List.flatMap_def]
    unfold V
    rw [he]
    exact Cslib.Language.IsRegular.homImage h _
  let W (i : Fin (N + 1)) : Language B := {w | orient i.val w ∈ V i}
  have hw (i) : (W i).IsRegular := by
    cases h : right i.val
    · simpa [W, orient, h, Language.reverse] using Language.isRegular_reverse_iff.mpr (hV i)
    · simp only [W, orient, h, ↓reduceIte]
      exact hV i
  have he : codes M tag N = ⨆ i ∈ (Set.univ : Set (Fin (N + 1))), W i := by
    ext w
    simp only [Language.mem_iSup, Set.mem_univ, exists_true_left]
    constructor
    · rintro ⟨i, hi, t, q, l, r, h, hq, rfl⟩
      refine ⟨⟨i, by omega⟩, l.reverse ++ r, ⟨q, l, r, ⟨t, h⟩, hq, rfl⟩, ?_⟩
      change labels _ = orient i (orient i (stream l r))
      rw [orient_twice]
      simp [labels, stream]
    · rintro ⟨i, _, ⟨q, l, r, ⟨t, h⟩, hq, rfl⟩, he⟩
      refine ⟨i.val, by omega, t, q, l, r, h, hq, ?_⟩
      have hs : stream l r = orient i.val w := by simpa [labels, stream] using he
      rw [code, hs, orient_twice]
  rw [he]
  exact Cslib.Language.IsRegular.iSup fun i _ => hw i

private abbrev Ink (A : Type*) (N : ℕ) := Fin (N + 1) × A

private def color (N i : ℕ) (a : A) : Ink A N := (⟨min i N, by omega⟩, a)

private def text (t : List (Event A)) := (t.filterMap Prod.snd).reverse

private theorem text_cons (s : Option Bool) (a : Option A) (t : List (Event A)) :
    text ((s, a) :: t) = text t ++ a.toList := by
  cases a <;> simp [text]

variable {N : ℕ}

private def track (i : ℕ) (w : List (Ink A N)) : List A :=
  w.filterMap fun u => if u.1.val = i then some u.2 else none

private theorem track_append (i : ℕ) (v w : List (Ink A N)) :
    track i (v ++ w) = track i v ++ track i w := List.filterMap_append

private theorem track_reverse (i : ℕ) (w : List (Ink A N)) :
    track i w.reverse = (track i w).reverse := List.filterMap_reverse

private theorem track_color {i : ℕ} (hi : i ≤ N) (j : ℕ) (a : Option A) :
    track j (a.map (color N i)).toList = if i = j then a.toList else [] := by
  cases a <;> by_cases h : i = j <;>
    simp only [track, Option.map_none, Option.map_some, Option.toList_none, Option.toList_some,
      List.filterMap_cons, List.filterMap_nil, color, Nat.min_eq_left hi] <;> simp [h]

private def decode : ℕ → List (Ink A N) → List A
  | 0, _ => []
  | n + 1, w => decode n w ++ track n (orient n w)

private theorem decode_insert {i : ℕ} (hi : i ≤ N) (a : Option A) (u v : List (Ink A N))
    (h : track i v = []) (hl : ∀ j, i < j → track j (u ++ v) = []) (k : ℕ) :
    decode k (orient i (u ++ (a.map (color N i)).toList ++ v)) =
      decode k (orient i (u ++ v)) ++ if i < k then a.toList else [] := by
  induction k with
  | zero => simp [decode]
  | succ k ih =>
    rw [decode, decode, ih]
    by_cases he : i = k
    · subst k
      simp [orient_twice, track_append, track_color hi, h]
    · have hsame : track k (orient k (orient i (u ++ (a.map (color N i)).toList ++ v))) =
          track k (orient k (orient i (u ++ v))) := by
        cases h1 : right k <;> cases h2 : right i <;>
          simp only [orient, h1, h2, Bool.false_eq_true, ↓reduceIte, track_reverse,
            track_append, track_color hi, ite_eq_right he, List.append_nil]
      rw [hsame]
      by_cases hk : i < k
      · have hempty : track k (orient k (orient i (u ++ v))) = [] := by
          cases h1 : right k <;> cases h2 : right i <;>
            simp only [orient, h1, h2, Bool.false_eq_true, ↓reduceIte, track_reverse, hl k hk,
              List.reverse_nil]
        simp [hk, Nat.lt_succ_of_lt hk, hempty]
      · simp [hk, show ¬ i < k + 1 by omega]

private structure Written (i : ℕ) (t : List (Event A)) (l r : List (G ⊕ Ink A N)) : Prop where
  future : ∀ j, i < j → track j (stream l r) = []
  front : track i (labels r) = []
  read : decode (N + 1) (code i l r) = text t
  len : (stream l r).length = (text t).length

private theorem Written.add {i t} {l r : List (G ⊕ Ink A N)} (h : Written i t l r) (hi : i ≤ N)
    (d : Option Bool) (a : Option A) :
    Written i ((d, a) :: t) (mark (a.map (color N i)) l) r := by
  refine ⟨?_, h.front, ?_, ?_⟩
  · intro j hj
    have hh := h.future j hj
    rw [stream, track_append] at hh
    rw [stream_mark, track_append, track_append, track_color hi, ite_eq_right (ne_of_lt hj),
      List.append_nil, hh]
  · rw [code, stream_mark, decode_insert hi a _ _ h.front h.future,
      ite_eq_left (by omega), text_cons]
    exact congrArg (· ++ a.toList) h.read
  · have hl := h.len
    simp only [stream, List.length_append, List.length_reverse] at hl
    rw [stream_mark, text_cons]
    cases a <;> simp <;> omega

private theorem Written.swap {i t} {l r : List (G ⊕ Ink A N)} (h : Written i t l r) :
    Written (i + 1) t r l := by
  constructor
  · intro j hj
    rw [stream_swap, track_reverse, h.future j (by omega), List.reverse_nil]
  · have hh := h.future (i + 1) (by omega)
    simp only [stream, track_append, track_reverse, List.append_eq_nil_iff,
      List.reverse_eq_nil_iff] at hh
    exact hh.1
  · rw [code, stream_swap, orient_succ]
    exact h.read
  · rw [stream_swap, List.length_reverse, h.len]

private theorem Written.move {i t} {l r : List (G ⊕ Ink A N)} {o : Option (Ink A N)}
    (h : Written i t (mark o l) r) (d x : G) :
    Written i t (advance d x o l r).1 (advance d x o l r).2 := by
  refine ⟨fun j hj => by rw [stream_advance, h.future j hj], ?_, ?_, by rw [stream_advance, h.len]⟩
  · have aux (u v : List (G ⊕ Ink A N)) (hv : track i (labels v) = []) :
        track i (labels (pull d u v).2.2) = [] := by
      induction v generalizing u with
      | nil => rfl
      | cons c v ih => cases c with
        | inl y => exact hv
        | inr b =>
          apply ih (.inr b :: u)
          change track i ([b] ++ labels v) = [] at hv
          rw [track_append, List.append_eq_nil_iff] at hv
          exact hv.2
    exact aux _ _ h.front
  · rw [code, stream_advance]
    exact h.read

private theorem Walk.written {M : Device A G Q} {i t q l r}
    (h : Walk M (color N) i t q l r) (hi : i ≤ N) : Written i t l r := by
  induction h with
  | init =>
    refine ⟨fun _ _ => rfl, rfl, ?_, rfl⟩
    have he (k : ℕ) : decode k ([] : List (Ink A N)) = [] := by
      induction k with
      | zero => rfl
      | succ n ih => rw [decode, ih]; simp [orient, track]
    exact he _
  | stay _ _ ih => exact (ih hi).add hi _ _
  | go _ _ ih => exact ((ih hi).add hi _ _).move _ _
  | turn _ _ ih => exact ((ih (by omega)).swap.add hi _ _).move _ _

-- Plain runs read the unmarked stacks in physical (left, right) order.
private abbrev Sides (G : Type*) := List G × List G

private def faces (d : Bool) (p : Sides G) : Sides G := if d then p else p.swap

private theorem faces_flip (d : Bool) (x y : List G) : faces (!d) (y, x) = faces d (x, y) := by
  cases d <;> rfl

private inductive Change (M : Device A G Q) (q : Q) (a : Option A) (p : Q) :
    Sides G → Option Bool → Sides G → Prop where
  | stay {s} (h : M.tr q a none p) : Change M q a p s none s
  | move {b l r x} (h : M.tr q a (some (b, x, r.headD M.blank)) p) :
      Change M q a p (faces b (l, r)) (some b) (faces b (x :: l, r.tail))

private inductive Run (M : Device A G Q) : List (Event A) → Q → Sides G → Prop where
  | init {q} (h : M.start q) : Run M [] q ([], [])
  | step {t q s a p s' d} (h : Run M t q s) (e : Change M q a p s d s') :
      Run M ((d, a) :: t) p s'

private def cells (l : List (G ⊕ B)) := l.filterMap Sum.getLeft?

private theorem cells_mark (a : Option B) (l : List (G ⊕ B)) : cells (mark a l) = cells l := by
  cases a <;> rfl

private theorem cells_pull (d : G) (l r : List (G ⊕ B)) :
    (pull d l r).1 = (cells r).headD d ∧ cells (pull d l r).2.1 = cells l ∧
    cells (pull d l r).2.2 = (cells r).tail := by
  induction r generalizing l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c r ih => cases c with
    | inl y => exact ⟨rfl, rfl, rfl⟩
    | inr b => exact ih (.inr b :: l)

private theorem cells_advance (d x : G) (o : Option B) (l r : List (G ⊕ B)) :
    (cells (advance d x o l r).1, cells (advance d x o l r).2) =
      (x :: cells l, (cells r).tail) := by
  obtain ⟨_, h, k⟩ := cells_pull d (mark o l) r
  exact Prod.ext (congrArg (x :: ·) (h.trans (cells_mark o l))) k

section Runs

variable {M : Device A G Q} {tag : ℕ → A → B}

private theorem Walk.run {i t q l r} (h : Walk M tag i t q l r) :
    Run M t q (faces (right i) (cells l, cells r)) := by
  induction h with
  | init h => exact .init h
  | stay _ e ih => rw [cells_mark]; exact .step ih (.stay e)
  | go _ e ih =>
    rw [cells_advance]
    rw [(cells_pull ..).1] at e
    exact .step ih (.move e)
  | turn _ e ih =>
    rw [cells_advance]
    rw [(cells_pull ..).1] at e
    refine .step ?_ (.move e)
    rw [right, faces_flip]
    exact ih

private theorem Run.walk (tag : ℕ → A → B) {t q s} (h : Run M t q s) :
    ∃ i l r, Walk M tag i t q l r ∧ faces (right i) (cells l, cells r) = s := by
  induction h with
  | init h => exact ⟨_, _, _, .init h, rfl⟩
  | @step t q s a p s' d _ e ih =>
    obtain ⟨i, l, r, w, he⟩ := ih
    cases e with
    | stay h => exact ⟨_, _, _, .stay w h, by rw [cells_mark, he]⟩
    | @move b u v x h =>
      by_cases hb : b = right i
      · subst b
        have hp : (cells l, cells r) = (u, v) := by
          cases hd : right i <;> simp [faces, hd] at he ⊢ <;> tauto
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨_, _, _, .go (x := x) w (by rw [(cells_pull ..).1]; exact h),
          by rw [cells_advance]⟩
      · have hb' : b = right (i + 1) := by cases b <;> simp_all [right]
        subst b
        have hp : (cells r, cells l) = (u, v) := by
          cases hd : right i <;> simp [faces, right, hd] at he ⊢ <;> tauto
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨_, _, _, .turn (x := x) w (by rw [(cells_pull ..).1]; exact h),
          by rw [cells_advance]⟩

end Runs

private def delta : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

private def shifts (t : List (Event A)) := (t.map fun e => delta e.1).reverse

private def moving (t : List (Event A)) := (shifts t).filter fun d => d ≠ 0

private def changes (w : List ℤ) := ((w.zip w.tail).filter (fun p => p.1 ≠ p.2)).length

private theorem changes_last (w : List ℤ) (d e : ℤ) (h : d ≠ e) :
    changes (w ++ [d] ++ [e]) = changes (w ++ [d]) + 1 := by
  induction w with
  | nil => simp [changes, h]
  | cons x w ih =>
    cases w with
    | nil => by_cases hx : x = d <;> simp [changes, hx, h]
    | cons y w =>
      by_cases hx : x = y <;> simp [changes, hx] at ih ⊢ <;> omega

private theorem changes_same (w : List ℤ) (d : ℤ) :
    changes (w ++ [d] ++ [d]) = changes (w ++ [d]) := by
  induction w with
  | nil => simp [changes]
  | cons x w ih =>
    cases w with
    | nil => by_cases hx : x = d <;> simp [changes, hx]
    | cons y w => by_cases hx : x = y <;> simp [changes, hx] at ih ⊢ <;> omega

private theorem moving_cons (d : Bool) (a : Option A) (t : List (Event A)) :
    moving ((some d, a) :: t) = moving t ++ [delta (some d)] := by
  cases d <;> simp [moving, shifts, delta]

private theorem Walk.bounded {M : Device A G Q} {tag : ℕ → A → B} {i t q l r}
    (h : Walk M tag i t q l r) : i ≤ reversalCount (shifts t) + 1 := by
  change i ≤ changes (moving t) + 1
  suffices i ≤ changes (moving t) + 1 ∧
      ((i = 0 ∧ moving t = []) ∨ ∃ w, moving t = w ++ [delta (some (right i))]) from this.1
  induction h with
  | init => exact ⟨Nat.zero_le _, .inl ⟨rfl, rfl⟩⟩
  | stay _ _ ih => simpa [moving, shifts, delta] using ih
  | go _ _ ih =>
    rw [moving_cons]
    refine ⟨?_, .inr ⟨_, rfl⟩⟩
    rcases ih with ⟨h, ⟨rfl, _⟩ | ⟨w, hw⟩⟩
    · exact Nat.zero_le _
    · rw [hw, changes_same, ← hw]; exact h
  | @turn i t q l r a x p _ _ ih =>
    rw [moving_cons]
    refine ⟨?_, .inr ⟨_, rfl⟩⟩
    rcases ih with ⟨h, ⟨rfl, _⟩ | ⟨w, hw⟩⟩
    · omega
    · have hn : delta (some (right i)) ≠ delta (some (right (i + 1))) := by
        cases hd : right i <;> simp [right, hd, delta]
      rw [hw, changes_last _ _ _ hn, ← hw]
      omega

-- The finite control guesses the next letter and carries the state of the
-- regular filter. The lookahead must persist on a non-consuming transition.
private structure Control (A G S : Type*) where
  blank : G
  initial : S
  final : S → Prop
  tr : S → Option A → Option A → Option (Bool × G × G) → S → Prop

variable {S Z C : Type*}

private def Control.atLetter (K : Control A G S) (a : Option A) : Device A G S where
  blank := K.blank
  start s := s = K.initial
  stop := K.final
  tr s := K.tr s a

private abbrev Register (A S Z : Type*) := S × Option A × Z

private def inputOK (i a i' : Option A) := (a = none ∧ i = i') ∨ (a ≠ none ∧ i = a)

private def machine (K : Control A G S) (D : DFA A Z) : Device A G (Register A S Z) where
  blank := K.blank
  start q := q.1 = K.initial ∧ q.2.2 = D.start
  stop q := K.final q.1 ∧ q.2.1 = none ∧ q.2.2 ∈ D.accept
  tr q a m p := K.tr q.1 q.2.1 a m p.1 ∧ inputOK q.2.1 a p.2.1 ∧
    D.evalFrom q.2.2 a.toList = p.2.2

private theorem change_iff {K : Control A G S} {D : DFA A Z} {q p a s d s'} :
    Change (machine K D) q a p s d s' ↔
      Change (K.atLetter q.2.1) q.1 a p.1 s d s' ∧ inputOK q.2.1 a p.2.1 ∧
        D.evalFrom q.2.2 a.toList = p.2.2 := by
  constructor
  · intro h
    cases h with
    | stay e => exact ⟨.stay e.1, e.2⟩
    | move e => exact ⟨.move e.1, e.2⟩
  · rintro ⟨h, e⟩
    cases h with
    | stay ht => exact .stay ⟨ht, e⟩
    | move ht => exact .move ⟨ht, e⟩

private structure Paths (C : Type*) where
  rel : SetRel C C
  initial : C
  final : C → Prop
  input : C → ℕ
  work : C → ℤ

-- A concrete path fixes its event list: the difference in work positions
-- determines the motion, and a change of input position identifies the letter.
-- Only soundness needs to recover those events, for unambiguity and the bound.
private structure Simulation (K : Control A G S) (w : List A) (P : Paths C) where
  link : S → Sides G → C → Prop
  start : link K.initial ([], []) P.initial ∧ P.input P.initial = 1
  stop : ∀ {q s c}, link q s c → (K.final q ↔ P.final c)
  sound : ∀ {q s c n a p d s'}, link q s c → P.input c = n + 1 → n ≤ w.length →
    Change (K.atLetter w[n]?) q a p s d s' → ∃ c', (c, c') ∈ P.rel ∧ link p s' c' ∧
      P.input c' = n + a.toList.length + 1 ∧ P.work c' - P.work c = delta d
  complete : ∀ {q s c c' n}, link q s c → P.input c = n + 1 → n ≤ w.length →
    (c, c') ∈ P.rel → ∃ a p d s', Change (K.atLetter w[n]?) q a p s d s' ∧ link p s' c' ∧
      P.input c' = n + a.toList.length + 1 ∧ (a ≠ none → w[n]? = a)

private def edges {R : SetRel C C} (p : RelSeries R) (f : C → C → X) :=
  List.ofFn fun i : Fin p.length => f (p i.castSucc) (p i.succ)

private theorem edges_snoc {R : SetRel C C} (p : RelSeries R) (c : C) (h : (p.last, c) ∈ R)
    (f : C → C → X) : edges (p.snoc c h) f = edges p f ++ [f p.last c] := by
  let g (i : Fin (p.length + 1)) := f (p.snoc c h i.castSucc) (p.snoc c h i.succ)
  change List.ofFn g = _
  rw [List.ofFn_succ', List.concat_eq_append]
  have he (i : Fin (p.length + 1)) : p.snoc c h i.castSucc = p i := p.snoc_cast_castSucc c h i
  congr 1
  · exact congrArg List.ofFn (funext fun i => congrArg₂ f (he i.castSucc) (he i.succ))
  · exact congrArg (fun x => [x]) (congrArg₂ f (he (Fin.last _)) (p.last_snoc c h))

private def displacement (P : Paths C) (c c' : C) := P.work c' - P.work c

private def event (P : Paths C) (w : List A) (c c' : C) : Event A :=
  ((if displacement P c c' = 0 then none else some (decide (0 < displacement P c c'))),
   if P.input c' = P.input c then none else w[P.input c - 1]?)

private theorem event_eq {P : Paths C} {w : List A} {c c' : C} {n : ℕ}
    {a : Option A} {d : Option Bool} (hn : P.input c = n + 1)
    (hn' : P.input c' = n + a.toList.length + 1) (hd : P.work c' - P.work c = delta d)
    (ha : a ≠ none → w[n]? = a) : event P w c c' = (d, a) := by
  refine Prod.ext ?_ ?_
  · cases d with
    | none => simp [event, displacement, hd, delta]
    | some d => cases d <;> simp [event, displacement, hd, delta]
  · cases a <;> simp [event, hn, hn', ha]

private theorem Run.filter {K : Control A G S} {D : DFA A Z} {t q s}
    (h : Run (machine K D) t q s) : D.eval (text t) = q.2.2 := by
  induction h with
  | init h => exact h.2.symm
  | step _ e ih =>
    rw [text_cons, DFA.eval, DFA.evalFrom_of_append, ← (change_iff.mp e).2.2, ← ih]
    rfl

private theorem Run.sound {K : Control A G S} {D : DFA A Z} {P : Paths C} {w : List A}
    (sim : Simulation K w P) {t q s} (h : Run (machine K D) t q s)
    (v : List A) (hw : w = text t ++ v) (hv : v.head? = q.2.1) :
    ∃ p : RelSeries P.rel, p.head = P.initial ∧ sim.link q.1 s p.last ∧
      P.input p.last = (text t).length + 1 ∧ edges p (displacement P) = shifts t ∧
      (edges p (event P w)).reverse = t := by
  induction h generalizing v with
  | init h =>
    refine ⟨RelSeries.singleton P.rel P.initial, rfl, ?_, sim.start.2, rfl, rfl⟩
    rw [RelSeries.last_singleton, h.1]
    exact sim.start.1
  | @step t q s a p s' d h e ih =>
    obtain ⟨ht, ho, _⟩ := change_iff.mp e
    rw [text_cons, List.append_assoc] at hw
    have hk : (a.toList ++ v).head? = q.2.1 := by
      rcases ho with ⟨rfl, hq⟩ | ⟨ha, hq⟩
      · exact hv.trans hq.symm
      · cases a <;> simp_all only [ne_eq, not_true_eq_false, Option.toList_some, List.cons_append,
          List.nil_append, List.head?_cons]
    obtain ⟨u, hu, hl, hn, hd, he⟩ := ih _ hw hk
    have hw' : w[(text t).length]? = q.2.1 := by
      rw [hw, List.getElem?_append_right le_rfl, Nat.sub_self, ← List.head?_eq_getElem?]
      exact hk
    have hle : (text t).length ≤ w.length := by rw [hw, List.length_append]; omega
    rw [← hw'] at ht
    obtain ⟨c, hc, hl', hn', hd'⟩ := sim.sound hl hn hle ht
    refine ⟨u.snoc c hc, by rw [RelSeries.head_snoc, hu], by rw [RelSeries.last_snoc]; exact hl',
      by rw [RelSeries.last_snoc, text_cons, List.length_append, hn'], ?_, ?_⟩
    · rw [edges_snoc, hd]
      simp only [shifts, displacement, hd', List.map_cons, List.reverse_cons]
    · have ha : a ≠ none → w[(text t).length]? = a := by
        intro ha
        exact hw'.trans (ho.resolve_left (fun h => ha h.1)).2
      rw [edges_snoc, List.reverse_append, he, event_eq hn hn' hd' ha]
      rfl

private theorem read_one {a : Option A} {v : List A} (ha : a ≠ none → v.head? = a) :
    ∃ v', v = a.toList ++ v' ∧ inputOK v.head? a v'.head? := by
  cases a with
  | none => exact ⟨v, rfl, .inl ⟨rfl, rfl⟩⟩
  | some a =>
    specialize ha (by simp)
    cases v with
    | nil => cases ha
    | cons b v => cases ha; exact ⟨v, rfl, .inr ⟨by simp, rfl⟩⟩

private theorem run_complete {K : Control A G S} (D : DFA A Z) {P : Paths C} {w : List A}
    (sim : Simulation K w P) (u : RelSeries P.rel) (hu : u.head = P.initial) :
    ∃ t q s v, Run (machine K D) t q s ∧ sim.link q.1 s u.last ∧
      P.input u.last = (text t).length + 1 ∧ w = text t ++ v ∧ v.head? = q.2.1 := by
  induction u using RelSeries.inductionOn' with
  | singleton c =>
    rw [RelSeries.head_singleton] at hu
    subst c
    exact ⟨[], (K.initial, w.head?, D.start), ([], []), w, .init ⟨rfl, rfl⟩,
      sim.start.1, sim.start.2, rfl, rfl⟩
  | snoc u c hc ih =>
    rw [RelSeries.head_snoc] at hu
    obtain ⟨t, q, s, v, h, hl, hn, hw, hv⟩ := ih hu
    have hle : (text t).length ≤ w.length := by rw [hw, List.length_append]; omega
    obtain ⟨a, p, d, s', ht, hl', hn', ha⟩ := sim.complete hl hn hle hc
    have he : w[(text t).length]? = v.head? := by
      rw [hw, List.getElem?_append_right le_rfl, Nat.sub_self, ← List.head?_eq_getElem?]
    rw [he] at ha ht
    obtain ⟨v', hcut, ho⟩ := read_one ha
    rw [hv] at ht ho
    refine ⟨(d, a) :: t, (p, v'.head?, D.evalFrom q.2.2 a.toList), s', v',
      .step h (change_iff.mpr ⟨ht, ho, rfl⟩), by rw [RelSeries.last_snoc]; exact hl', ?_, ?_, rfl⟩
    · rw [RelSeries.last_snoc, hn', text_cons, List.length_append]
    · rw [text_cons, List.append_assoc, ← hcut, hw]

private def Success (P : Paths C) (w : List A) (u : RelSeries P.rel) : Prop :=
  u.head = P.initial ∧ P.input u.last = w.length + 1 ∧ P.final u.last

private def accepts (M : Device A G Q) (t : List (Event A)) :=
  ∃ q s, Run M t q s ∧ M.stop q

private theorem accepts_sound {K : Control A G S} {D : DFA A Z} {P : Paths C} {t : List (Event A)}
    (sim : Simulation K (text t) P) (h : accepts (machine K D) t) :
    text t ∈ D.accepts ∧ ∃ u : RelSeries P.rel, Success P (text t) u ∧
      edges u (displacement P) = shifts t ∧ (edges u (event P (text t))).reverse = t := by
  obtain ⟨q, s, h, hs⟩ := h
  obtain ⟨u, hu, hl, hn, hd, he⟩ := h.sound sim [] (by simp) hs.2.1.symm
  exact ⟨by rw [DFA.mem_accepts, h.filter]; exact hs.2.2,
    u, ⟨hu, hn, (sim.stop hl).mp hs.1⟩, hd, he⟩

private theorem accepts_complete {K : Control A G S} {D : DFA A Z} {P : Paths C} {w : List A}
    (sim : Simulation K w P) {u : RelSeries P.rel} (h : Success P w u) (hw : w ∈ D.accepts) :
    ∃ t, accepts (machine K D) t ∧ text t = w := by
  obtain ⟨t, q, s, v, hr, hl, hn, he, hv⟩ := run_complete D sim u h.1
  have len := h.2.1
  rw [he, List.length_append] at len
  have : v = [] := List.length_eq_zero_iff.mp (by omega)
  subst v
  rw [List.append_nil] at he
  refine ⟨t, ⟨q, s, hr, (sim.stop hl).mpr h.2.2, hv.symm, ?_⟩, he.symm⟩
  rw [← hr.filter, ← he]
  exact hw

private theorem counts_of_map {L : Language A} {V : Language B} (f : List B → List A)
    (hf : ∀ w ∈ V, f w ∈ L ∧ w.length = (f w).length)
    (hi : Set.InjOn f V) (hs : ∀ x ∈ L, ∃ w ∈ V, f w = x) (n : ℕ) :
    Cslib.Language.countAtLength L n = Cslib.Language.countAtLength V n := by
  have he : Cslib.Language.lengthFiber L n = f '' Cslib.Language.lengthFiber V n := by
    ext x
    constructor
    · rintro ⟨h, hx⟩
      obtain ⟨w, hw, rfl⟩ := hs _ h
      exact ⟨w, ⟨hw, (hf _ hw).2.trans hx⟩, rfl⟩
    · rintro ⟨w, ⟨hw, he⟩, rfl⟩
      exact ⟨(hf _ hw).1, (hf _ hw).2.symm.trans he⟩
  unfold Cslib.Language.countAtLength
  rw [he, (hi.mono (show Cslib.Language.lengthFiber V n ⊆ V from fun _ h => h.1)).encard_image]

private theorem count_codes {M : Device A G Q} {L : Language A}
    (hmem : ∀ t, accepts M t → text t ∈ L)
    (hfull : ∀ w ∈ L, ∃ t, accepts M t ∧ text t = w)
    (huniq : ∀ t t', accepts M t → accepts M t' → text t = text t' → t = t')
    (hbound : ∀ t, accepts M t → reversalCount (shifts t) ≤ N) (n : ℕ) :
    Cslib.Language.countAtLength L n =
      Cslib.Language.countAtLength (codes M (color (N + 1)) (N + 1)) n := by
  apply counts_of_map (decode (N + 2)) _ _ _ n
  · rintro _ ⟨i, hi, t, q, l, r, h, hq, rfl⟩
    have hw := h.written hi
    rw [hw.read]
    refine ⟨hmem t ⟨q, _, h.run, hq⟩, ?_⟩
    cases he : right i <;> simp [code, orient, he, hw.len]
  · rintro _ ⟨i, hi, t, q, l, r, h, hq, rfl⟩ _ ⟨j, hj, u, p, y, z, k, hp, rfl⟩ he
    rw [(h.written hi).read, (k.written hj).read] at he
    have : t = u := huniq t u ⟨_, _, h.run, hq⟩ ⟨_, _, k.run, hp⟩ he
    subst u
    exact h.code_eq k
  · intro w hw
    obtain ⟨t, ⟨q, s, h, hq⟩, rfl⟩ := hfull _ hw
    obtain ⟨i, l, r, k, _⟩ := h.walk (color (N + 1))
    have hi := k.bounded.trans (Nat.succ_le_succ (hbound t ⟨q, s, h, hq⟩))
    exact ⟨_, ⟨i, hi, t, q, l, r, k, hq, rfl⟩, (k.written hi).read⟩

private theorem count_paths {K : Control A G S} [Finite S] [Finite G] [Finite A]
    (D : DFA A Z) [Finite Z] (C : List A → Type*) (P : ∀ w, Paths (C w))
    (sim : ∀ w, Simulation K w (P w))
    (uniq : ∀ w (p q : RelSeries (P w).rel), Success (P w) w p → Success (P w) w q → p = q)
    (bound : ∀ w (p : RelSeries (P w).rel), p.head = (P w).initial →
      reversalCount (edges p (displacement (P w))) ≤ N) :
    Cslib.Language.IsCountingRegular
      (({w | ∃ p, Success (P w) w p} : Language A) ⊓ D.accepts) := by
  let M := machine K D
  let V := codes M (color (N + 1)) (N + 1)
  have hV : V.IsRegular := codes_regular _ _ _
  refine Cslib.Language.isCountingRegular_congr_counts (M := V) (count_codes (M := M)
    (N := N) ?_ ?_ ?_ ?_) |>.mpr (Cslib.Language.isCountingRegular_of_isRegular hV)
  · intro t h
    obtain ⟨hw, p, hp, _⟩ := accepts_sound (sim _) h
    exact ⟨⟨p, hp⟩, hw⟩
  · rintro w ⟨⟨p, hp⟩, hw⟩
    exact accepts_complete (sim _) hp hw
  · intro t u ht hu he
    obtain ⟨_, p, hp, _, hep⟩ := accepts_sound (sim _) ht
    obtain ⟨_, q, hq, _, heq⟩ := accepts_sound (sim _) hu
    revert q
    rw [← he]
    intro q hq _ heq
    have hpq := uniq _ p q hp hq
    subst q
    exact hep.symm.trans heq
  · intro t h
    obtain ⟨_, p, hp, hd, _⟩ := accepts_sound (sim _) h
    rw [← hd]
    exact bound _ _ hp.1

variable {Γ : Type*}

private def emit (i : Option A) (d : SignType) := if d = .pos then i else none

private theorem emit_ne {i : Option A} {d : SignType} (h : emit i d ≠ none) : i = emit i d := by
  unfold emit at *
  split <;> simp_all

private theorem emitted_pos {w : List A} {n k : ℕ} {p : Fin (k + 2)} {d : SignType}
    (hk : k = w.length) (hp : p.val = n + 1) (hd : d ≠ .neg) :
    (Turing.moveInputPos p d).val = n + (emit w[n]? d).toList.length + 1 := by
  have hm := Turing.val_moveInputPos_eq p d
  have h := p.isLt
  cases d with
  | neg => contradiction
  | zero => simp [emit, hp]
  | pos =>
    simp [SignType.cast] at hm
    by_cases hn : n < w.length
    · simp [emit, List.getElem?_eq_getElem hn]; omega
    · simp [emit, List.getElem?_eq_none (by omega : w.length ≤ n)]; omega

-- At height zero the current symbol is blank. Otherwise the bottom of the
-- left half is a blank recording the empty stack below the first pushed symbol.
private def below : List Γ → List (Option Γ)
  | [] => []
  | _ :: s => s.head? :: below s

private def stackAction (top : Option Γ) (op : StackOp Γ)
    (m : Option (Bool × Option Γ × Option Γ)) (next : Option Γ) : Prop :=
  match op with
  | .keep => m = none ∧ next = top
  | .push y => (∃ z, m = some (true, top, z)) ∧ next = some y
  | .pop => m = some (false, none, next) ∧ top ≠ none
  | .replace y => m = none ∧ top ≠ none ∧ next = some y

private def stackControl (P : PushdownAcceptor Γ Q) (ι : A ↪ Γ) :
    Control A (Option Γ) (Q × Option Γ) where
  blank := none
  initial := (P.initial, none)
  final q := q.1 ∈ P.accept
  tr q i a m p := ∃ z : PushdownAction Γ Q, P.Tr q.1 (i.map ι) q.2 z ∧
    a = emit i (if z.consume then .pos else .zero) ∧ p.1 = z.state ∧ stackAction q.2 z.stack m p.2

private def stackPaths (P : PushdownAcceptor Γ Q) (ι : A ↪ Γ) (w : List A) :
    Paths (PushdownCfg Γ Q (w.map ι)) where
  rel := {(c, d) | P.Step c d}
  initial := ⟨P.initial, 1, []⟩
  input c := c.inputPos.val
  work c := c.stack.length
  final c := c.state ∈ P.accept

private theorem stack_sound {P : PushdownAcceptor Γ Q} {ι : A ↪ Γ} {i a : Option A}
    {s : List Γ} {r : List (Option Γ)} {q p d u}
    (h : Change ((stackControl P ι).atLetter i) (q, s.head?) a p (below s, r) d u) :
    ∃ (z : PushdownAction Γ Q) (v : List Γ), P.Tr q (i.map ι) s.head? z ∧
      a = emit i (if z.consume then .pos else .zero) ∧ z.stack.apply s = some v ∧
      p.1 = z.state ∧ p.2 = v.head? ∧ u.1 = below v ∧
      (v.length : ℤ) - s.length = delta d := by
  generalize he : (below s, r) = pair at h
  cases h with
  | stay ht =>
    obtain ⟨⟨q', b, op⟩, ht, ha, hp, hm⟩ := ht
    cases op with
    | keep => exact ⟨_, s, ht, ha, rfl, hp, hm.2, (congrArg Prod.fst he).symm, sub_self _⟩
    | replace y =>
      cases s with
      | nil => exact False.elim (hm.2.1 rfl)
      | cons x s => exact ⟨_, y :: s, ht, ha, rfl, hp, hm.2.2,
          (congrArg Prod.fst he).symm, sub_self _⟩
    | push y => obtain ⟨⟨_, h⟩, _⟩ := hm; cases h
    | pop => cases hm.1
  | @move b l t x ht =>
    obtain ⟨⟨q', c, op⟩, ht, ha, hp, hm⟩ := ht
    cases op with
    | keep => cases hm.1
    | replace y => cases hm.1
    | push y =>
      obtain ⟨⟨z, heq⟩, hv⟩ := hm
      have hb := (Prod.mk.inj (Option.some.inj heq)).1
      have hx := (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).1
      subst b
      have hl := (Prod.mk.inj he).1
      refine ⟨_, y :: s, ht, ha, rfl, hp, hv, ?_, by simp [delta]⟩
      change x :: l = s.head? :: below s
      exact congrArg₂ List.cons hx hl.symm
    | pop =>
      obtain ⟨heq, hne⟩ := hm
      have hb := (Prod.mk.inj (Option.some.inj heq)).1
      have hv := (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).2
      subst b
      cases s with
      | nil => exact False.elim (hne rfl)
      | cons y s =>
        have ht' : s.head? :: below s = t := (Prod.mk.inj he).1
        subst t
        exact ⟨_, s, ht, ha, rfl, hp, hv.symm, rfl, by simp [delta]⟩

private theorem stack_complete {P : PushdownAcceptor Γ Q} {ι : A ↪ Γ} {i : Option A} {q : Q}
    {s v : List Γ} (r : List (Option Γ)) {z : PushdownAction Γ Q}
    (h : P.Tr q (i.map ι) s.head? z) (hv : z.stack.apply s = some v) :
    ∃ d r', Change ((stackControl P ι).atLetter i) (q, s.head?)
      (emit i (if z.consume then .pos else .zero)) (z.state, v.head?)
      (below s, r) d (below v, r') := by
  obtain ⟨q', b, op⟩ := z
  cases op with
  | keep =>
    cases hv
    exact ⟨_, _, .stay ⟨_, h, rfl, rfl, rfl, rfl⟩⟩
  | replace y =>
    cases s with
    | nil => cases hv
    | cons x s =>
      cases hv
      exact ⟨_, _, .stay ⟨_, h, rfl, rfl, rfl, by simp, rfl⟩⟩
  | push y =>
    cases hv
    exact ⟨_, _, .move (b := true) (l := below s) (r := r) (x := s.head?)
      ⟨_, h, rfl, rfl, ⟨_, rfl⟩, rfl⟩⟩
  | pop =>
    cases s with
    | nil => cases hv
    | cons x s =>
      cases hv
      exact ⟨_, _, .move (b := false) (l := r) (r := below (x :: v)) (x := none)
        ⟨_, h, rfl, rfl, rfl, by simp⟩⟩

private theorem stack_read {ι : A ↪ Γ} {w : List A} {n : ℕ}
    {p : Fin ((w.map ι).length + 2)} (hp : p.val = n + 1) :
    (if p = 0 then none else (w.map ι)[p.val - 1]?) = w[n]?.map ι := by
  have h : p ≠ 0 := fun he => by rw [he, Fin.val_zero] at hp; omega
  simp [h, hp]

private def stackSimulation (P : PushdownAcceptor Γ Q) (ι : A ↪ Γ) (w : List A) :
    Simulation (stackControl P ι) w (stackPaths P ι w) where
  link q s c := q.1 = c.state ∧ q.2 = c.stack.head? ∧ s.1 = below c.stack
  start := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  stop := by rintro ⟨q, y⟩ _ _ ⟨rfl, _⟩; rfl
  sound := by
    rintro ⟨q, y⟩ ⟨l, r⟩ c n a p d s ⟨rfl, rfl, rfl⟩ hn _ h
    obtain ⟨z, v, ht, rfl, hv, hs, hy, hl, hd⟩ := stack_sound h
    refine ⟨⟨z.state, Turing.moveInputPos c.inputPos (if z.consume then .pos else .zero), v⟩,
      ⟨z, ?_, hv, rfl, rfl⟩, ⟨hs, hy, hl⟩, ?_, hd⟩
    · rw [stack_read hn]; exact ht
    · exact emitted_pos (List.length_map ι) hn (by split <;> simp)
  complete := by
    rintro ⟨q, y⟩ ⟨l, r⟩ c c' n ⟨rfl, rfl, rfl⟩ hn _ ⟨z, ht, hv, hs, hp⟩
    rw [stack_read hn] at ht
    obtain ⟨d, r', h⟩ := stack_complete r ht hv
    refine ⟨_, _, _, _, h, ⟨hs.symm, rfl, rfl⟩, ?_, emit_ne⟩
    change c'.inputPos.val = _
    rw [hp]
    exact emitted_pos (List.length_map ι) hn (by split <;> simp)

-- Relate the two finite stacks to the infinite work tape, allowing any number
-- of explicit outer blanks. The current cell belongs to the finite control.
private def TapeView (f : ℤ → Option Γ) (k : ℤ) (y : Option Γ) (s : Sides (Option Γ)) :=
  f k = y ∧ (∀ n : ℕ, f (k - n - 1) = s.1[n]?.join) ∧
    (∀ n : ℕ, f (k + n + 1) = s.2[n]?.join)

private def motion (x : Option Γ) (d : SignType)
    (m : Option (Bool × Option Γ × Option Γ)) (y : Option Γ) : Prop :=
  match d with
  | .zero => m = none ∧ y = x
  | .pos => m = some (true, x, y)
  | .neg => m = some (false, x, y)

private theorem tape_right {f g : ℤ → Option Γ} {k y l r x}
    (h : TapeView f k y (l, r)) (hx : g k = x) (hu : ∀ j, j ≠ k → g j = f j) :
    TapeView g (k + 1) (r.headD none) (x :: l, r.tail) := by
  obtain ⟨_, hl, hr⟩ := h
  constructor
  · rw [hu _ (by omega)]
    simpa using (hr 0).trans (show r[0]?.join = r.headD none by cases r <;> rfl)
  constructor
  · intro n
    cases n with
    | zero => simpa using hx
    | succ n =>
      rw [show k + 1 - (↑(n + 1) : ℤ) - 1 = k - n - 1 by omega, hu _ (by omega)]
      exact hl n
  · intro n
    rw [show k + 1 + n + 1 = k + (↑(n + 1) : ℤ) + 1 by omega, hu _ (by omega)]
    simpa using hr (n + 1)

private theorem tape_left {f g : ℤ → Option Γ} {k y l r x}
    (h : TapeView f k y (l, r)) (hx : g k = x) (hu : ∀ j, j ≠ k → g j = f j) :
    TapeView g (k - 1) (l.headD none) (l.tail, x :: r) := by
  obtain ⟨_, hl, hr⟩ := h
  constructor
  · rw [hu _ (by omega)]
    simpa using (hl 0).trans (show l[0]?.join = l.headD none by cases l <;> rfl)
  constructor
  · intro n
    rw [show k - 1 - n - 1 = k - (↑(n + 1) : ℤ) - 1 by omega, hu _ (by omega)]
    simpa using hl (n + 1)
  · intro n
    cases n with
    | zero => simpa using hx
    | succ n =>
      rw [show k - 1 + (↑(n + 1) : ℤ) + 1 = k + n + 1 by omega, hu _ (by omega)]
      exact hr n

private theorem tape_stay {f g : ℤ → Option Γ} {k y s x}
    (h : TapeView f k y s) (hx : g k = x) (hu : ∀ j, j ≠ k → g j = f j) :
    TapeView g k x s := by
  exact ⟨hx, fun n => (hu _ (by omega)).trans (h.2.1 n),
    fun n => (hu _ (by omega)).trans (h.2.2 n)⟩

private abbrev Act (Γ Q : Type*) := Turing.Action 1 Γ Q

private def idle : Act Γ Q := ⟨.zero, fun _ => (none, .zero), none, none⟩

private def allowed (T : TapeAcceptor Γ Q) (q : Option Q) (i y : Option Γ) (z : Act Γ Q) :=
  match q with
  | none => z = idle
  | some q => T.Tr q i (fun _ => y) z

private theorem allowed_oneWay {T : TapeAcceptor Γ Q} {q i y z} (h : allowed T q i y z) :
    z.inputTape ≠ .neg := by
  cases q with
  | none => change z = idle at h; subst z; simp [idle]
  | some q => exact T.oneWay _ _ _ _ h

private theorem tape_step {T : TapeAcceptor Γ Q} {w : List Γ} {c c' : Turing.Cfg 1 Γ Q w} :
    T.toMultiTapeNTM.Step c c' ↔
      ∃ z, allowed T c.state c.inputSymbol (c.workTapeSymbols 0) z ∧ c' = z.apply c := by
  have h : (fun _ : Fin 1 => c.workTapeSymbols 0) = c.workTapeSymbols :=
    funext fun i => congrArg c.workTapeSymbols (Subsingleton.elim _ _)
  rw [Turing.MultiTapeNTM.Step]
  cases he : c.state with
  | none =>
    have hi : (idle (Γ := Γ) (Q := Q)).apply c = c := by
      apply Turing.Cfg.ext <;> simp [idle, Turing.Action.apply, he]
    simp [allowed, hi]
  | some q => simp only [allowed, h]

private def inked (z : Act Γ Q) (y : Option Γ) := (z.workTapes 0).1.getD y

private def tapeControl (T : TapeAcceptor Γ Q) (ι : A ↪ Γ) :
    Control A (Option Γ) (Option Q × Option Γ) where
  blank := none
  initial := (some T.q₀, none)
  final q := ∃ p ∈ T.accept, q.1 = some p
  tr q i a m p := ∃ z : Act Γ Q, allowed T q.1 (i.map ι) q.2 z ∧ a = emit i z.inputTape ∧
    p.1 = z.state ∧ motion (inked z q.2) (z.workTapes 0).2 m p.2

private def tapePaths (T : TapeAcceptor Γ Q) (ι : A ↪ Γ) (w : List A) :
    Paths (Turing.Cfg 1 Γ Q (w.map ι)) where
  rel := T.toMultiTapeNTM.stepRel (w.map ι)
  initial := T.toMultiTapeNTM.initCfg (w.map ι)
  final c := ∃ p ∈ T.accept, c.state = some p
  input c := c.inputPos.val
  work c := c.workTapePos 0

private def tapeLink {w : List Γ} (q : Option Q × Option Γ) (s : Sides (Option Γ))
    (c : Turing.Cfg 1 Γ Q w) := q.1 = c.state ∧ TapeView (c.workTapes 0) (c.workTapePos 0) q.2 s

private theorem tape_read {ι : A ↪ Γ} {w : List A} {n : ℕ} {c : Turing.Cfg 1 Γ Q (w.map ι)}
    (hn : c.inputPos.val = n + 1) (hle : n ≤ w.length) : c.inputSymbol = w[n]?.map ι := by
  rcases hle.eq_or_lt with rfl | h
  · rw [Turing.inputSymbol_eq_none_of_boundary (.inr (by simp [hn]) :
        c.inputPos.val = 0 ∨ c.inputPos.val = (w.map ι).length + 1)]
    simp
  · rw [Turing.inputSymbolInner n (by omega : c.inputPos.val = 1 + n) (by simpa),
      List.getElem?_eq_getElem h, List.getElem_map, Option.map_some]

private theorem write_effect {w : List Γ} {c : Turing.Cfg 1 Γ Q w} {q s}
    (h : tapeLink q s c) (z : Act Γ Q) :
    (z.apply c).workTapes 0 (c.workTapePos 0) = inked z q.2 ∧
      ∀ j, j ≠ c.workTapePos 0 → (z.apply c).workTapes 0 j = c.workTapes 0 j := by
  cases he : (z.workTapes 0).1 with
  | none => simp [Turing.Action.apply, he, inked, h.2.1]
  | some a =>
    constructor
    · simp [Turing.Action.apply, he, inked]
    · intro j hj
      simp [Turing.Action.apply, he, hj]

private theorem tape_sound {T : TapeAcceptor Γ Q} {ι : A ↪ Γ} {i a : Option A}
    {w : List Γ} {c : Turing.Cfg 1 Γ Q w} {q s p d s'} (hl : tapeLink q s c)
    (h : Change ((tapeControl T ι).atLetter i) q a p s d s') :
    ∃ z, allowed T q.1 (i.map ι) q.2 z ∧ a = emit i z.inputTape ∧
      tapeLink p s' (z.apply c) ∧ (z.apply c).workTapePos 0 - c.workTapePos 0 = delta d := by
  cases h with
  | stay ht =>
    obtain ⟨z, hz, rfl, hp, hm⟩ := ht
    obtain ⟨hx, hu⟩ := write_effect hl z
    refine ⟨z, hz, rfl, ⟨hp, ?_⟩, ?_⟩
    · cases he : (z.workTapes 0).2 <;> simp [motion, he] at hm
      simpa [Turing.Action.apply_workTapePos, he, hm] using tape_stay hl.2 hx hu
    · cases he : (z.workTapes 0).2 <;>
        simp [motion, he, delta, Turing.Action.apply_workTapePos] at hm ⊢
  | @move b l r x ht =>
    obtain ⟨z, hz, rfl, hp, hm⟩ := ht
    obtain ⟨hx, hu⟩ := write_effect hl z
    refine ⟨z, hz, rfl, ?_⟩
    cases he : (z.workTapes 0).2 <;>
      simp only [motion, he, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq, false_and] at hm
    · obtain ⟨rfl, rfl, hy⟩ := hm
      refine ⟨⟨hp, ?_⟩, by simp [Turing.Action.apply_workTapePos, he, delta]⟩
      rw [← hy]
      simpa [Turing.Action.apply_workTapePos, he, faces, Control.atLetter, tapeControl,
        sub_eq_add_neg] using tape_left (l := r) (r := l) hl.2 hx hu
    · obtain ⟨rfl, rfl, hy⟩ := hm
      refine ⟨⟨hp, ?_⟩, by simp [Turing.Action.apply_workTapePos, he, delta]⟩
      rw [← hy]
      simpa [Turing.Action.apply_workTapePos, he, faces, Control.atLetter, tapeControl]
        using tape_right (l := l) (r := r) hl.2 hx hu

private theorem tape_complete {T : TapeAcceptor Γ Q} {ι : A ↪ Γ} {i : Option A}
    {w : List Γ} {c : Turing.Cfg 1 Γ Q w} {q s z} (hl : tapeLink q s c)
    (h : allowed T q.1 (i.map ι) q.2 z) :
    ∃ p d s', Change ((tapeControl T ι).atLetter i) q (emit i z.inputTape) p s d s' ∧
      tapeLink p s' (z.apply c) := by
  obtain ⟨l, r⟩ := s
  obtain ⟨hx, hu⟩ := write_effect hl z
  cases he : (z.workTapes 0).2 with
  | zero =>
    refine ⟨(z.state, inked z q.2), _, _, .stay ⟨_, h, rfl, rfl, ?_⟩, rfl, ?_⟩
    · simp [motion, he]
    · simpa [Turing.Action.apply_workTapePos, he] using tape_stay hl.2 hx hu
  | pos =>
    refine ⟨(z.state, r.headD none), _, _,
      .move (b := true) (l := l) (r := r) (x := inked z q.2) ⟨_, h, rfl, rfl, ?_⟩, rfl, ?_⟩
    · rw [he]; rfl
    · simpa [Turing.Action.apply_workTapePos, he, faces] using tape_right hl.2 hx hu
  | neg =>
    refine ⟨(z.state, l.headD none), _, _,
      .move (b := false) (l := r) (r := l) (x := inked z q.2) ⟨_, h, rfl, rfl, ?_⟩, rfl, ?_⟩
    · rw [he]; rfl
    · simpa [Turing.Action.apply_workTapePos, he, faces, sub_eq_add_neg] using tape_left hl.2 hx hu

private def tapeSimulation (T : TapeAcceptor Γ Q) (ι : A ↪ Γ) (w : List A) :
    Simulation (tapeControl T ι) w (tapePaths T ι w) where
  link := tapeLink
  start := ⟨⟨rfl, rfl, fun n => by simp [tapePaths, Turing.Cfg.init],
    fun n => by simp [tapePaths, Turing.Cfg.init]⟩, rfl⟩
  stop := by
    intro q s c h
    change (∃ p ∈ T.accept, q.1 = some p) ↔ ∃ p ∈ T.accept, c.state = some p
    rw [h.1]
  sound := by
    intro q s c n a p d s' hl hn hle h
    obtain ⟨z, hz, rfl, hl', hd⟩ := tape_sound hl h
    refine ⟨z.apply c, tape_step.mpr ⟨_, ?_, rfl⟩, hl',
      emitted_pos (List.length_map ι) hn (allowed_oneWay hz), hd⟩
    rw [tape_read hn hle, ← hl.1, Turing.Cfg.workTapeSymbols, hl.2.1]
    exact hz
  complete := by
    intro q s c c' n hl hn hle h
    obtain ⟨z, hz, rfl⟩ := (tape_step (T := T)).mp h
    rw [tape_read hn hle, ← hl.1, Turing.Cfg.workTapeSymbols, hl.2.1] at hz
    obtain ⟨p, d, s', h, h'⟩ := tape_complete hl hz
    exact ⟨_, p, d, s', h, h', emitted_pos (List.length_map ι) hn (allowed_oneWay hz), emit_ne⟩

private theorem count_machine {α Γ Q : Type*} [Finite α] [Finite Γ] [Finite Q]
    (ι : α ↪ Γ) (M : Machine Γ Q) (hu : M.IsUnambiguous ι) (hb : M.IsReversalBounded ι)
    (R : Language α) (hR : R.IsRegular) : Cslib.Language.IsCountingRegular (M.language ι ⊓ R) := by
  obtain ⟨Z, _, D, rfl⟩ := hR
  obtain ⟨r, hr⟩ := hb
  cases M with
  | pushdown P =>
    have he : (Machine.pushdown P).language ι =
        {w | ∃ p, Success (stackPaths P ι w) w p} := by
      ext w
      rw [Machine.language]
      change (∃ p : P.Computation (w.map ι),
        p.val.last.inputPos.val = (w.map ι).length + 1 ∧ p.val.last.state ∈ P.accept) ↔ _
      simp only [List.length_map]
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p.val, p.property, hp⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨⟨p, hp⟩, h⟩
    rw [he]
    refine count_paths (N := r) D _ (stackPaths P ι) (stackSimulation P ι) ?_ ?_
    · intro w p q hp hq
      have hs := hu w ⟨p, hp.1⟩ ⟨q, hq.1⟩
      change (p.last.inputPos.val = (w.map ι).length + 1 ∧ p.last.state ∈ P.accept) →
        (q.last.inputPos.val = (w.map ι).length + 1 ∧ q.last.state ∈ P.accept) → _ at hs
      simp only [List.length_map] at hs
      exact congrArg Subtype.val (hs hp.2 hq.2)
    · intro w p hp
      exact hr w ⟨p, hp⟩
  | turing T =>
    have he : (Machine.turing T).language ι =
        {w | ∃ p, Success (tapePaths T ι w) w p} := by
      ext w
      rw [Machine.language]
      change (∃ p : T.toMultiTapeNTM.ComputationPath (w.map ι),
        p.last.inputPos.val = (w.map ι).length + 1 ∧ ∃ q ∈ T.accept, p.last.state = some q) ↔ _
      simp only [List.length_map]
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p.toRunPath, p.head_eq, hp⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨⟨p, hp⟩, h⟩
    rw [he]
    refine count_paths (N := r) D _ (tapePaths T ι) (tapeSimulation T ι) ?_ ?_
    · intro w p q hp hq
      have hs := hu w ⟨p, hp.1⟩ ⟨q, hq.1⟩
      change (p.last.inputPos.val = (w.map ι).length + 1 ∧ ∃ s ∈ T.accept, p.last.state = some s) →
        (q.last.inputPos.val = (w.map ι).length + 1 ∧
          ∃ s ∈ T.accept, q.last.state = some s) → _ at hs
      simp only [List.length_map] at hs
      exact congrArg Turing.MultiTapeNTM.ComputationPath.toRunPath (hs hp.2 hq.2)
    · intro w p hp
      exact hr w ⟨p, hp⟩

/-- Languages of unambiguous nondeterministic machines with one-way read-only input and a
reversal-bounded two-way worktape are strongly counting-regular. This includes unambiguous
reversal-bounded pushdown automata. For each intersection with a regular language, the
regular witness can use exactly one more alphabet symbol than the input language.

Finite input alphabets, work alphabets and state sets are the source's finite-machine
convention. Accepting computations consume the input and halt; no normal-form or running-time
assumption is imposed. Stationary work-head steps and stack replacements do not count as
reversals.

Source: O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of
languages", Theoretical Computer Science 777 (2019), 356–378,
doi:10.1016/j.tcs.2018.11.021; arXiv:1903.03504v1, Section 2 (definitions),
Theorem 6 and Corollary 7 in Section 3. -/
public theorem unambiguous_reversal_bounded_strongly_counting_regular
    {α Γ Q : Type*} [Fintype α] [Finite Γ] [Finite Q]
    (ι : α ↪ Γ) (M : Machine Γ Q)
    (unambiguous : M.IsUnambiguous ι) (reversalBounded : M.IsReversalBounded ι) :
    ∀ R : Language α, R.IsRegular →
      ∃ S : Language (Fin (Fintype.card α + 1)), S.IsRegular ∧
        ∀ n : ℕ, Cslib.Language.countAtLength (M.language ι ⊓ R) n =
          Cslib.Language.countAtLength S n :=
  fun R hR => (count_machine ι M unambiguous reversalBounded R hR).exists_regular_succ

end Cslib.CountingRegularWanted
