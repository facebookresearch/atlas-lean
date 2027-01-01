/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Program
public import CSLibExt.Computability.Complexity.Classes

/-! # Programs with a quadratic clock -/

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open _root_.Turing Relation
open Cslib.Complexity.Classes

/-! ### Machines over an arbitrary finite tape alphabet -/

-- The symbol under the input head at a position.
def symAt (x : List Bool) (p : Fin (x.length + 2)) : Option Bool :=
  (⟨none, p, fun _ _ ↦ none, fun _ ↦ 0, []⟩ : Cfg 0 Bool Unit x).inputSymbol

-- A nondeterministic machine with tapes `J` over the alphabet `Γ`, which emits `true` exactly
-- when it halts.
structure Machine (J Γ S : Type) where
  -- the initial state
  start : S
  -- the transitions: state, input symbol and symbols read; input move, symbols written with
  -- head moves, and next state
  Tr : S → Option Bool → (J → Γ) → SignType → (J → Γ × SignType) → Option S → Prop

-- A configuration of a `Machine` on `x`, its tapes given relative to their heads.
structure MCfg (J Γ S : Type) (x : List Bool) where
  -- the state
  state : Option S
  -- the input position
  pos : Fin (x.length + 2)
  -- the tapes
  store : Store J Γ

variable {J Γ S : Type} {x : List Bool}

-- One step of a machine that has not halted.
def Machine.Step (M : Machine J Γ S) (c c' : MCfg J Γ S x) : Prop :=
  ∃ q d a q', c.state = some q ∧ M.Tr q (symAt x c.pos) (fun j ↦ c.store j 0) d a q' ∧
    c' = ⟨q', moveInputPos c.pos d, fun j ↦ put (a j) (c.store j)⟩

-- The initial configuration.
def Machine.init [Inhabited Γ] (M : Machine J Γ S) (x : List Bool) : MCfg J Γ S x :=
  ⟨some M.start, 1, fun _ _ ↦ default⟩

section Binary

variable {k m : ℕ} (e : J × Fin m ≃ Fin k) (enc : Γ ↪ (Fin m → Option Bool))

-- The binary machine that stores each cell of each tape in one cell of each of `m` tapes.
def Machine.binary (M : Machine J Γ S) : MultiTapeNTM k Bool S where
  q₀ := M.start
  Tr q a w act := ∃ r : J → Γ, (∀ j i, w (e (j, i)) = enc (r j) i) ∧ ∃ d b q', M.Tr q a r d b q' ∧
    act = ⟨d, fun l ↦ (some (enc (b (e.symm l).1).1 (e.symm l).2), (b (e.symm l).1).2),
      if q' = none then some true else none, q'⟩

-- The binary configurations that stand for a configuration.
structure Rep (c : MCfg J Γ S x) (c' : Cfg k Bool S x) : Prop where
  state : c'.state = c.state
  pos : c'.inputPos = c.pos
  output : c'.output = if c.state = none then [true] else []
  tapes : ∀ j i z, c'.workTapes (e (j, i)) (c'.workTapePos (e (j, i)) + z) = enc (c.store j z) i

variable {e enc} {M : Machine J Γ S} {c : MCfg J Γ S x} {c' : Cfg k Bool S x}

theorem Rep.inputSymbol (h : Rep e enc c c') : c'.inputSymbol = symAt x c.pos := by
  simp only [Cfg.inputSymbol, symAt, h.pos]

theorem Rep.symbols (h : Rep e enc c c') (j : J) (i : Fin m) :
    c'.workTapeSymbols (e (j, i)) = enc (c.store j 0) i := by
  simpa [Cfg.workTapeSymbols] using h.tapes j i 0

theorem Rep.apply (h : Rep e enc c c') (hq : c.state ≠ none) (d : SignType)
    (b : J → Γ × SignType) (q' : Option S) :
    Rep e enc ⟨q', moveInputPos c.pos d, fun j ↦ put (b j) (c.store j)⟩
      (Action.apply ⟨d, fun l ↦ (some (enc (b (e.symm l).1).1 (e.symm l).2), (b (e.symm l).1).2),
        if q' = none then some true else none, q'⟩ c') where
  state := rfl
  pos := by simp [Action.apply, h.pos]
  output := by
    simp only [Action.apply, h.output, hq, ↓reduceIte, List.nil_append]
    split_ifs <;> rfl
  tapes j i z := by
    simp only [Action.apply, Equiv.symm_apply_apply, put]
    by_cases hz : z + ((b j).2 : ℤ) = 0
    · have : c'.workTapePos (e (j, i)) + ((b j).2 : ℤ) + z = c'.workTapePos (e (j, i)) := by
        omega
      rw [this, hz]
      simp
    · have : c'.workTapePos (e (j, i)) + ((b j).2 : ℤ) + z =
          c'.workTapePos (e (j, i)) + (z + ((b j).2 : ℤ)) := by omega
      rw [this, Function.update_of_ne (by omega), Function.update_of_ne hz, h.tapes]

theorem Rep.step_of (h : Rep e enc c c') {d : MCfg J Γ S x} (hs : M.Step c d) :
    ∃ d', (M.binary e enc).Step c' d' ∧ Rep e enc d d' := by
  obtain ⟨q, i, a, q', hq, hT, rfl⟩ := hs
  refine ⟨_, ?_, h.apply (by simp [hq]) i a q'⟩
  simp only [MultiTapeNTM.Step, h.state, hq]
  exact ⟨_, ⟨_, h.symbols, i, a, q', by rwa [h.inputSymbol], rfl⟩, rfl⟩

theorem Rep.of_step (h : Rep e enc c c') (hc : c.state ≠ none) {d' : Cfg k Bool S x}
    (hs : (M.binary e enc).Step c' d') : ∃ d, M.Step c d ∧ Rep e enc d d' := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  simp only [MultiTapeNTM.Step, h.state, hq] at hs
  obtain ⟨_, ⟨r, hr, i, a, q', hT, rfl⟩, rfl⟩ := hs
  have hr' : r = fun j ↦ c.store j 0 := by
    funext j
    exact enc.injective (funext fun i ↦ (hr j i).symm.trans (h.symbols j i))
  subst hr'
  exact ⟨_, ⟨q, i, a, q', hq, by rwa [← h.inputSymbol], rfl⟩, h.apply hc i a q'⟩

variable [Inhabited Γ]

theorem Rep.init (he : enc default = fun _ ↦ none) :
    Rep e enc (M.init x) ((M.binary e enc).initCfg x) where
  state := rfl
  pos := rfl
  output := by simp [Machine.init]
  tapes j i z := by simp [Machine.init, he]

theorem exists_path_iff (he : enc default = fun _ ↦ none) :
    (∃ p : (M.binary e enc).ComputationPath x, p.last.Halted ∧ p.last.output = [true]) ↔
      ∃ d, ReflTransGen M.Step (M.init x) d ∧ d.state = none := by
  constructor
  · rintro ⟨⟨p, hp⟩, hh, -⟩
    suffices H : ∀ p : (M.binary e enc).RunPath x, p.head = (M.binary e enc).initCfg x →
        ∃ d, ReflTransGen M.Step (M.init x) d ∧ Rep e enc d p.last by
      obtain ⟨d, hd, hr⟩ := H p hp
      exact ⟨d, hd, hr.state.symm.trans hh⟩
    intro p hp
    induction p using RelSeries.inductionOn' with
    | singleton c => exact ⟨_, .refl, (show c = _ from hp) ▸ Rep.init he⟩
    | snoc p c hc ih =>
      obtain ⟨d, hd, hr⟩ := ih (by simpa using hp)
      rw [RelSeries.last_snoc]
      by_cases hq : d.state = none
      · have : c = p.last := (MultiTapeNTM.step_of_halt (hr.state.trans hq)).mp hc
        exact ⟨d, hd, this ▸ hr⟩
      · obtain ⟨d', hs, hr'⟩ := hr.of_step hq hc
        exact ⟨d', hd.tail hs, hr'⟩
  · rintro ⟨d, hd, hq⟩
    suffices H : ∃ p : (M.binary e enc).RunPath x, p.head = (M.binary e enc).initCfg x ∧
        Rep e enc d p.last by
      obtain ⟨p, hp, hr⟩ := H
      exact ⟨⟨p, hp⟩, hr.state.trans hq, by rw [hr.output, ite_eq_left hq]⟩
    clear hq
    induction hd with
    | refl => exact ⟨RelSeries.singleton _ _, rfl, Rep.init he⟩
    | tail _ hs ih =>
      obtain ⟨p, hp, hr⟩ := ih
      obtain ⟨d', hs', hr'⟩ := hr.step_of hs
      exact ⟨p.snoc d' hs', by simpa using hp, by simpa using hr'⟩

theorem runsInTime_of_fuel (he : enc default = fun _ ↦ none) (F : MCfg J Γ S x → ℕ → Prop)
    {N : ℕ} (h0 : F (M.init x) N)
    (hF : ∀ c c' n, F c n → M.Step c c' → c'.state ≠ none → ∃ n' < n, F c' n') :
    (M.binary e enc).RunsInTime x (N + 1) := by
  rintro ⟨p, hp⟩ hl
  suffices H : ∀ p : (M.binary e enc).RunPath x, p.head = (M.binary e enc).initCfg x →
      p.last.Halted ∨ ∃ d n, Rep e enc d p.last ∧ F d n ∧ d.state ≠ none ∧ n + p.length ≤ N by
    rcases H p hp with h | ⟨d, n, -, -, -, h⟩
    · exact h
    · have : N + 1 ≤ p.length := hl
      omega
  intro p hp
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    refine Or.inr ⟨_, N, (show c = _ from hp) ▸ Rep.init he, h0, by simp [Machine.init], ?_⟩
    exact le_rfl
  | snoc p c hc ih =>
    rw [RelSeries.last_snoc]
    rcases ih (by simpa using hp) with h | ⟨d, n, hr, hd, hq, hn⟩
    · left
      rw [(MultiTapeNTM.step_of_halt h).mp hc]
      exact h
    · obtain ⟨d', hs, hr'⟩ := hr.of_step hq hc
      by_cases hq' : d'.state = none
      · exact Or.inl (hr'.state.trans hq')
      · obtain ⟨n', hn', hd'⟩ := hF _ _ _ hd hs hq'
        refine Or.inr ⟨d', n', hr', hd', hq', ?_⟩
        rw [RelSeries.snoc_length]
        omega

end Binary

theorem exists_encoding (Γ : Type) [Finite Γ] [Inhabited Γ] :
    ∃ (m : ℕ) (enc : Γ ↪ (Fin m → Option Bool)), enc default = fun _ ↦ none := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  refine ⟨m, ⟨fun g i ↦ if g ≠ default ∧ e g = i then some true else none, fun g h hgh ↦ ?_⟩, ?_⟩
  · by_contra hne
    by_cases hg : g = default
    · have := congrFun hgh (e h)
      simp [hg, show h ≠ default from fun h' ↦ hne (hg.trans h'.symm)] at this
    · have := congrFun hgh (e g)
      simp only [ne_eq, hg, not_false_eq_true, and_self, ↓reduceIte] at this
      split_ifs at this with h'
      exact hne (e.injective h'.2).symm
  · funext i
    change (if (default : Γ) ≠ default ∧ _ then some true else none) = none
    simp

-- A language is in `NTIME t` if a `Machine` accepts it and every run is short.
theorem mem_NTIME_of_machine [Finite J] [Finite Γ] [Inhabited Γ] [Finite S] (M : Machine J Γ S)
    {L : Set (List Bool)} {t : ℕ → ℕ} (c₁ c₂ : ℕ)
    (hL : ∀ x, x ∈ L ↔ ∃ d, ReflTransGen M.Step (M.init x) d ∧ d.state = none)
    (F : ∀ x, MCfg J Γ S x → ℕ → Prop) (h0 : ∀ x, F x (M.init x) (c₁ * t x.length + c₂))
    (hF : ∀ x c c' n, F x c n → M.Step c c' → c'.state ≠ none → ∃ n' < n, F x c' n') :
    L ∈ NTIME t := by
  obtain ⟨m, enc, he⟩ := exists_encoding Γ
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (J × Fin m)
  refine ⟨c₁, c₂ + 1, k, S, inferInstance, M.binary e enc, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact runsInTime_of_fuel he (F x) (h0 x) (hF x)
  · rw [hL, exists_path_iff he]

/-! ### Running a program against a quadratic clock -/

-- Tapes with a run of `true` in the cells `lo, …, hi - 1`.
def seg {Γ : Type} [Inhabited Γ] (mk : Γ) (lo hi : ℤ) : ℤ → Γ :=
  fun z ↦ if lo ≤ z ∧ z < hi then mk else default

theorem put_seg {Γ : Type} [Inhabited Γ] (mk : Γ) (lo hi : ℤ) (d : SignType) :
    put (seg mk lo hi 0, d) (seg mk lo hi) = seg mk (lo - (d : ℤ)) (hi - (d : ℤ)) := by
  rw [put_self]
  funext z
  simp only [seg]
  congr 1
  simp only [eq_iff_iff]
  omega

theorem put_seg_mark {Γ : Type} [Inhabited Γ] (mk : Γ) (lo : ℤ) (h : lo ≤ 0) :
    put (mk, 1) (seg mk lo 0) = seg mk (lo - 1) 0 := by
  funext z
  simp only [put, seg, SignType.coe_one, Function.update_apply]
  split_ifs <;> first | rfl | omega

-- The control states of the clocked machine: copy the input, go back, run the program.
inductive CState (Q : Type)
  | copy
  | back
  | run (q : Q) (d : Bool)

theorem finite_cstate (Q : Type) [Finite Q] : Finite (CState Q) :=
  Finite.of_injective (β := Option (Option (Q × Bool)))
    (fun | .copy => none | .back => some none | .run q d => some (some (q, d)))
    (by rintro (_ | _ | ⟨q, d⟩) (_ | _ | ⟨q', d'⟩) h <;> simp_all)

-- The direction of the second clock head.
def dir (d : Bool) : SignType := bif d then 1 else -1

section Clocked

variable {ι : Type} [DecidableEq ι] [Inhabited Γ] {Q : Type}

-- The transitions of the clocked machine for a program with automaton `A`. The tapes `inr false`
-- and `inr true` are the clock: the head of the second sweeps back and forth over `|x|` marks, and
-- the head of the first moves right each time the second turns.
inductive ClockTr (inp : ι) (ob : Bool → Γ) (A : DFA (Letter ι Γ) Q) :
    CState Q → Option Bool → (ι ⊕ Bool → Γ) → SignType → (ι ⊕ Bool → Γ × SignType) →
      Option (CState Q) → Prop
  | copy (b : Bool) (r : ι ⊕ Bool → Γ) : ClockTr inp ob A .copy (some b) r 1
      (Sum.elim (fun i ↦ if i = inp then (ob b, 1) else (r (.inl i), 0)) fun _ ↦ (ob true, 1))
      (some .copy)
  | turn (r : ι ⊕ Bool → Γ) : ClockTr inp ob A .copy none r 0
      (Sum.elim (fun i ↦ (r (.inl i), if i = inp then -1 else 0)) fun j ↦ (r (.inr j), -1))
      (some .back)
  | back (a : Option Bool) (r : ι ⊕ Bool → Γ) (h : r (.inr false) = ob true) :
      ClockTr inp ob A .back a r 0
      (Sum.elim (fun i ↦ (r (.inl i), if i = inp then -1 else 0)) fun j ↦ (r (.inr j), -1))
      (some .back)
  | start (a : Option Bool) (r : ι ⊕ Bool → Γ) (h : r (.inr false) = default) :
      ClockTr inp ob A .back a r 0
      (Sum.elim (fun i ↦ (r (.inl i), if i = inp then 1 else 0)) fun j ↦ (r (.inr j), 1))
      (some (.run A.start true))
  | halt (q : Q) (d : Bool) (a : Option Bool) (r : ι ⊕ Bool → Γ) (h : q ∈ A.accept) :
      ClockTr inp ob A (.run q d) a r 0 (fun j ↦ (r j, 0)) none
  | tick (q : Q) (d : Bool) (a : Option Bool) (r : ι ⊕ Bool → Γ) (ℓ : Letter ι Γ)
      (b : ι → Γ × SignType) (hb : ℓ (fun i ↦ r (.inl i)) = some b) (h : r (.inr true) = ob true) :
      ClockTr inp ob A (.run q d) a r 0
      (Sum.elim b fun j ↦ (r (.inr j), bif j then dir d else 0)) (some (.run (A.step q ℓ) d))
  | flip (q : Q) (d : Bool) (a : Option Bool) (r : ι ⊕ Bool → Γ) (ℓ : Letter ι Γ)
      (b : ι → Γ × SignType) (hb : ℓ (fun i ↦ r (.inl i)) = some b)
      (h : r (.inr true) = default) (h' : r (.inr false) = ob true) :
      ClockTr inp ob A (.run q d) a r 0
      (Sum.elim b fun j ↦ (r (.inr j), bif j then dir (!d) else 1)) (some (.run (A.step q ℓ) (!d)))

-- The clocked machine.
def clocked (inp : ι) (ob : Bool → Γ) (A : DFA (Letter ι Γ) Q) :
    Machine (ι ⊕ Bool) Γ (CState Q) where
  start := .copy
  Tr := ClockTr inp ob A

-- The store with the word `x` on tape `inp` and all other tapes blank.
@[expose] public def initStore (inp : ι) (ob : Bool → Γ) (x : List Bool) : Store ι Γ :=
  fun i ↦ if i = inp then tp [] (x.map ob) else fun _ ↦ default

-- A store together with the two clock tapes.
def withClock (s : Store ι Γ) (c₁ c₂ : ℤ → Γ) : Store (ι ⊕ Bool) Γ :=
  Sum.elim s fun j ↦ bif j then c₂ else c₁

variable (inp : ι) (ob : Bool → Γ) (A : DFA (Letter ι Γ) Q) (x : List Bool)

-- The configuration after copying `j` letters.
def copyCfg (j : ℕ) (hj : j ≤ x.length) : MCfg (ι ⊕ Bool) Γ (CState Q) x where
  state := some .copy
  pos := ⟨j + 1, by omega⟩
  store := withClock (fun i ↦ if i = inp then fun z ↦ tp [] ((x.take j).map ob) (z + j)
    else fun _ ↦ default) (seg (ob true) (-j) 0) (seg (ob true) (-j) 0)

-- The configuration on the way back, with the heads at cell `p`.
def backCfg (p : ℤ) : MCfg (ι ⊕ Bool) Γ (CState Q) x where
  state := some .back
  pos := ⟨x.length + 1, by omega⟩
  store := withClock (fun i ↦ if i = inp then fun z ↦ tp [] (x.map ob) (z + p)
    else fun _ ↦ default) (seg (ob true) (-p) (x.length - p)) (seg (ob true) (-p) (x.length - p))

-- The configurations of the main phase: `a` more turns of the second clock head, which has `u`
-- marks ahead of it.
def runCfg (q : Q) (d : Bool) (a u : ℕ) (s : Store ι Γ) : MCfg (ι ⊕ Bool) Γ (CState Q) x where
  state := some (.run q d)
  pos := ⟨x.length + 1, by omega⟩
  store := withClock s (seg (ob true) (a - x.length) a)
    (bif d then seg (ob true) (u - x.length) u else seg (ob true) (1 - u) (x.length + 1 - u))

-- The number of steps that the clock allows on inputs of length `n`.
@[expose] public def clockBound (n : ℕ) : ℕ := n * (n + 1) + n

-- A bound for the number of steps to come before halting.
inductive Fuel : MCfg (ι ⊕ Bool) Γ (CState Q) x → ℕ → Prop
  | copy (j : ℕ) (hj : j ≤ x.length) :
      Fuel (copyCfg inp ob x j hj) (2 * x.length + 2 - j + clockBound x.length)
  | back (p : ℕ) (hp : p ≤ x.length) : Fuel (backCfg inp ob x (p - 1)) (p + 1 + clockBound x.length)
  | run (q : Q) (d : Bool) (a u : ℕ) (ha : a ≤ x.length) (hu : u ≤ x.length) (s : Store ι Γ) :
      Fuel (runCfg ob x q d a u s) (a * (x.length + 1) + u)

variable {inp ob A x}

omit [DecidableEq ι] [Inhabited Γ] in
theorem put_withClock (s : Store ι Γ) (c₁ c₂ : ℤ → Γ) (b : ι → Γ × SignType)
    (b' : Bool → Γ × SignType) :
    (fun j ↦ put (Sum.elim b b' j) (withClock s c₁ c₂ j)) =
      withClock (fun i ↦ put (b i) (s i)) (put (b' false) c₁) (put (b' true) c₂) := by
  funext j
  rcases j with i | _ | _ <;> rfl

theorem symAt_inner {j : ℕ} (hj : j < x.length) :
    symAt x ⟨j + 1, by omega⟩ = some x[j] :=
  inputSymbolInner j (by simp [add_comm]) hj

theorem symAt_end : symAt x ⟨x.length + 1, by omega⟩ = none :=
  inputSymbol_eq_none_of_boundary (Or.inr rfl)

theorem step_copy {j : ℕ} (hj : j < x.length) {c : MCfg (ι ⊕ Bool) Γ (CState Q) x} :
    (clocked inp ob A).Step (copyCfg inp ob x j hj.le) c ↔ c = copyCfg inp ob x (j + 1) hj := by
  have key : (⟨some .copy, moveInputPos (⟨j + 1, by omega⟩ : Fin (x.length + 2)) 1, fun i ↦
      put (Sum.elim (fun i ↦ if i = inp then (ob x[j], 1)
        else ((copyCfg (Q := Q) inp ob x j hj.le).store (.inl i) 0, 0)) (fun _ ↦ (ob true, 1)) i)
        ((copyCfg (Q := Q) inp ob x j hj.le).store i)⟩ : MCfg (ι ⊕ Bool) Γ (CState Q) x) =
      copyCfg inp ob x (j + 1) hj := by
    have hp : moveInputPos (⟨j + 1, by omega⟩ : Fin (x.length + 2)) 1 = ⟨j + 1 + 1, by omega⟩ :=
      moveInputPos_pos_of_ne_right ⟨j + 1, by omega⟩ (by simp; omega)
    simp only [copyCfg, hp, put_withClock]
    congr 1
    congr 1
    · funext i
      by_cases hi : i = inp
      · subst hi
        funext z
        simp only [↓reduceIte, put, SignType.coe_one, List.take_add_one,
          List.getElem?_eq_getElem hj, Option.toList_some, List.map_append, List.map_cons,
          List.map_nil]
        by_cases hz : z + 1 = 0
        · obtain rfl : z = -1 := by omega
          have : (-1 : ℤ) + ((j + 1 : ℕ) : ℤ) = (j : ℕ) := by omega
          rw [this]
          simp [tp, List.getD_eq_getElem?_getD, hj.le]
        · rw [Function.update_of_ne hz]
          have : z + 1 + (j : ℤ) = z + ((j + 1 : ℕ) : ℤ) := by omega
          rw [this]
          rcases h : z + ((j + 1 : ℕ) : ℤ) with n | n
          · have hn : n ≠ j := by rintro rfl; simp only [Int.ofNat_eq_natCast] at h; omega
            simp only [tp, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map,
              List.length_take]
            split_ifs with h1
            · rfl
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · rfl
      · simp only [withClock, Sum.elim_inl, hi, ↓reduceIte]
        exact put_same (fun _ ↦ default)
    · rw [put_seg_mark _ _ (by omega)]
      congr 1
      push_cast
      omega
    · rw [put_seg_mark _ _ (by omega)]
      congr 1
      push_cast
      omega
  constructor
  · rintro ⟨q, d, a, q', hq, hT, rfl⟩
    obtain rfl : CState.copy = q := Option.some.inj hq
    change ClockTr inp ob A .copy (symAt x ⟨j + 1, by omega⟩) _ d a q' at hT
    rw [symAt_inner hj] at hT
    cases hT
    exact key
  · rintro rfl
    refine ⟨.copy, 1, _, _, rfl, ?_, key.symm⟩
    change ClockTr inp ob A .copy (symAt x ⟨j + 1, by omega⟩) _ _ _ _
    rw [symAt_inner hj]
    exact .copy _ _

theorem move_back (p : ℤ) (d : SignType) :
    (fun j ↦ put (Sum.elim (fun i ↦ ((backCfg (Q := Q) inp ob x p).store (.inl i) 0,
      if i = inp then d else 0)) (fun j ↦ ((backCfg (Q := Q) inp ob x p).store (.inr j) 0, d)) j)
      ((backCfg (Q := Q) inp ob x p).store j)) = (backCfg (Q := Q) inp ob x (p + d)).store := by
  simp only [backCfg, put_withClock]
  congr 1
  · funext i
    by_cases hi : i = inp
    · subst hi
      simp only [withClock, Sum.elim_inl, ↓reduceIte]
      refine (put_self (fun z ↦ tp [] (x.map ob) (z + p)) d).trans ?_
      funext z
      congr 1
      omega
    · simp only [withClock, Sum.elim_inl, hi, ↓reduceIte]
      exact put_same (fun _ ↦ default)
  · simp only [withClock, Sum.elim_inr, Bool.cond_false, put_seg]
    congr 1 <;> omega
  · simp only [withClock, Sum.elim_inr, Bool.cond_true, put_seg]
    congr 1 <;> omega

theorem copyCfg_end : (copyCfg (Q := Q) inp ob x x.length le_rfl).store =
    (backCfg (Q := Q) inp ob x x.length).store := by
  simp only [copyCfg, backCfg, List.take_length, sub_self]

theorem step_turn {c : MCfg (ι ⊕ Bool) Γ (CState Q) x} :
    (clocked inp ob A).Step (copyCfg inp ob x x.length le_rfl) c ↔
      c = backCfg inp ob x (x.length - 1) := by
  have key : (⟨some .back, moveInputPos (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) 0, fun j ↦
      put (Sum.elim (fun i ↦ ((copyCfg (Q := Q) inp ob x x.length le_rfl).store (.inl i) 0,
        if i = inp then -1 else 0))
        (fun j ↦ ((copyCfg (Q := Q) inp ob x x.length le_rfl).store (.inr j) 0, -1)) j)
        ((copyCfg (Q := Q) inp ob x x.length le_rfl).store j)⟩ :
        MCfg (ι ⊕ Bool) Γ (CState Q) x) = backCfg inp ob x (x.length - 1) := by
    rw [copyCfg_end, move_back, moveInputPos_zero]
    rfl
  constructor
  · rintro ⟨q, d, a, q', hq, hT, rfl⟩
    obtain rfl : CState.copy = q := Option.some.inj hq
    change ClockTr inp ob A .copy (symAt x ⟨x.length + 1, by omega⟩) _ d a q' at hT
    rw [symAt_end] at hT
    cases hT
    exact key
  · rintro rfl
    refine ⟨.copy, 0, _, _, rfl, ?_, key.symm⟩
    change ClockTr inp ob A .copy (symAt x ⟨x.length + 1, by omega⟩) _ _ _ _
    rw [symAt_end]
    exact .turn _

theorem step_back (hob : ob true ≠ default) {p : ℕ} (hp : p < x.length)
    {c : MCfg (ι ⊕ Bool) Γ (CState Q) x} :
    (clocked inp ob A).Step (backCfg inp ob x p) c ↔ c = backCfg inp ob x (p - 1) := by
  have hm : (backCfg (Q := Q) inp ob x p).store (.inr false) 0 = ob true := by
    simp only [backCfg, withClock, Sum.elim_inr, Bool.cond_false, seg]
    rw [ite_eq_left (by omega)]
  have key : (⟨some .back, moveInputPos (backCfg (Q := Q) inp ob x p).pos 0, fun j ↦
      put (Sum.elim (fun i ↦ ((backCfg (Q := Q) inp ob x p).store (.inl i) 0,
        if i = inp then -1 else 0))
        (fun j ↦ ((backCfg (Q := Q) inp ob x p).store (.inr j) 0, -1)) j)
        ((backCfg (Q := Q) inp ob x p).store j)⟩ :
        MCfg (ι ⊕ Bool) Γ (CState Q) x) = backCfg inp ob x (p - 1) := by
    rw [move_back, moveInputPos_zero]
    rfl
  constructor
  · rintro ⟨q, d, a, q', hq, hT, rfl⟩
    obtain rfl : CState.back = q := Option.some.inj hq
    change ClockTr inp ob A .back _ _ d a q' at hT
    cases hT with
    | back _ _ h => exact key
    | start _ _ h => exact absurd (hm.symm.trans h) hob
  · rintro rfl
    exact ⟨.back, 0, _, _, rfl, .back _ _ hm, key.symm⟩

theorem step_start (hob : ob true ≠ default) {c : MCfg (ι ⊕ Bool) Γ (CState Q) x} :
    (clocked inp ob A).Step (backCfg inp ob x (-1)) c ↔
      c = runCfg ob x A.start true x.length x.length (initStore inp ob x) := by
  have hm : (backCfg (Q := Q) inp ob x (-1)).store (.inr false) 0 = default := by
    simp only [backCfg, withClock, Sum.elim_inr, Bool.cond_false, seg]
    rw [ite_eq_right (by omega)]
  have key : (⟨some (.run A.start true), moveInputPos (backCfg (Q := Q) inp ob x (-1)).pos 0,
      fun j ↦ put (Sum.elim (fun i ↦ ((backCfg (Q := Q) inp ob x (-1)).store (.inl i) 0,
        if i = inp then 1 else 0))
        (fun j ↦ ((backCfg (Q := Q) inp ob x (-1)).store (.inr j) 0, 1)) j)
        ((backCfg (Q := Q) inp ob x (-1)).store j)⟩ :
        MCfg (ι ⊕ Bool) Γ (CState Q) x) =
      runCfg ob x A.start true x.length x.length (initStore inp ob x) := by
    rw [move_back, moveInputPos_zero]
    simp only [backCfg, runCfg, SignType.coe_one, Int.reduceNeg, neg_add_cancel, neg_zero, sub_zero,
      sub_self, add_zero, Bool.cond_true]
    rfl
  constructor
  · rintro ⟨q, d, a, q', hq, hT, rfl⟩
    obtain rfl : CState.back = q := Option.some.inj hq
    change ClockTr inp ob A .back _ _ d a q' at hT
    cases hT with
    | back _ _ h => exact absurd (h.symm.trans hm) hob
    | start _ _ h => exact key
  · rintro rfl
    exact ⟨.back, 0, _, _, rfl, .start _ _ hm, key.symm⟩

-- A configuration from which the machine can halt.
def Halts (M : Machine J Γ S) (c : MCfg J Γ S x) : Prop :=
  ∃ d, ReflTransGen M.Step c d ∧ d.state = none

omit [Inhabited Γ] in
theorem halts_of_step {M : Machine J Γ S} {c c' : MCfg J Γ S x} (hc : c.state ≠ none)
    (h : ∀ d, M.Step c d ↔ d = c') : Halts M c ↔ Halts M c' := by
  constructor
  · rintro ⟨d, hd, hq⟩
    rcases hd.cases_head with rfl | ⟨e, he, hd⟩
    · exact absurd hq hc
    · exact ⟨d, (h e).mp he ▸ hd, hq⟩
  · rintro ⟨d, hd, hq⟩
    exact ⟨d, .head ((h c').mpr rfl) hd, hq⟩

theorem init_eq : (clocked inp ob A).init x = copyCfg inp ob x 0 (Nat.zero_le _) := by
  simp only [Machine.init, copyCfg, clocked]
  congr 1
  funext j z
  rcases j with i | _ | _
  · simp only [withClock, Sum.elim_inl]
    split_ifs
    · simp [tp_nil]
    · rfl
  · simp only [withClock, Sum.elim_inr, Bool.cond_false, seg]
    rw [ite_eq_right (by omega)]
  · simp only [withClock, Sum.elim_inr, Bool.cond_true, seg]
    rw [ite_eq_right (by omega)]

theorem halts_init (hob : ob true ≠ default) :
    Halts (clocked inp ob A) ((clocked inp ob A).init x) ↔
      Halts (clocked inp ob A)
        (runCfg ob x A.start true x.length x.length (initStore inp ob x)) := by
  have h1 : ∀ j (hj : j ≤ x.length), Halts (clocked inp ob A) (copyCfg inp ob x 0 (Nat.zero_le _)) ↔
      Halts (clocked inp ob A) (copyCfg inp ob x j hj) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ Iff.rfl
    | succ j ih =>
      exact fun hj ↦ (ih (by omega)).trans (halts_of_step (by simp [copyCfg]) fun _ ↦ step_copy hj)
  have h2 : ∀ p : ℕ, p ≤ x.length → (Halts (clocked inp ob A) (backCfg inp ob x (p - 1)) ↔
      Halts (clocked inp ob A) (backCfg inp ob x (-1))) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      intro hp
      rw [← ih (by omega), show ((p + 1 : ℕ) : ℤ) - 1 = p by omega]
      exact halts_of_step (by simp [backCfg]) fun _ ↦ step_back hob (by omega)
  rw [init_eq, h1 _ le_rfl, halts_of_step (by simp [copyCfg]) fun _ ↦ step_turn, h2 _ le_rfl]
  exact halts_of_step (by simp [backCfg]) fun _ ↦ step_start hob

-- The second clock tape, with `u` marks ahead of the head in direction `d`.
def sweep (mk : Γ) (n : ℕ) (d : Bool) (u : ℕ) : ℤ → Γ :=
  bif d then seg mk (u - n) u else seg mk (1 - u) (n + 1 - u)

theorem sweep_succ (mk : Γ) {n u : ℕ} (d : Bool) (hu : u < n) : sweep mk n d (u + 1) 0 = mk := by
  cases d <;> simp only [sweep, Bool.cond_false, Bool.cond_true, seg] <;>
    rw [ite_eq_left (by omega)]

theorem sweep_zero (mk : Γ) (n : ℕ) (d : Bool) : sweep mk n d 0 0 = default := by
  cases d <;> simp only [sweep, Bool.cond_false, Bool.cond_true, seg] <;>
    rw [ite_eq_right (by omega)]

theorem put_sweep_succ (mk : Γ) (n u : ℕ) (d : Bool) :
    put (sweep mk n d (u + 1) 0, dir d) (sweep mk n d (u + 1)) = sweep mk n d u := by
  cases d <;> simp only [sweep, Bool.cond_false, Bool.cond_true, dir, put_seg] <;> congr 1 <;>
    simp only [SignType.coe_one, SignType.coe_neg_one] <;> omega

theorem put_sweep_zero (mk : Γ) (n : ℕ) (d : Bool) :
    put (sweep mk n d 0 0, dir (!d)) (sweep mk n d 0) = sweep mk n (!d) n := by
  cases d <;> simp only [sweep, Bool.not_false, Bool.not_true, Bool.cond_false, Bool.cond_true, dir,
    put_seg] <;> congr 1 <;> simp only [SignType.coe_one, SignType.coe_neg_one] <;> omega

omit [DecidableEq ι] in
theorem runCfg_store (q : Q) (d : Bool) (a u : ℕ) (s : Store ι Γ) : (runCfg ob x q d a u s).store =
    withClock s (seg (ob true) (a - x.length) a) (sweep (ob true) x.length d u) := rfl

theorem step_run {q : Q} {d : Bool} {a u : ℕ} {s : Store ι Γ} (ha : a ≤ x.length)
    (hu : u ≤ x.length) (hob : ob true ≠ default) {c : MCfg (ι ⊕ Bool) Γ (CState Q) x} :
    (clocked inp ob A).Step (runCfg ob x q d a u s) c ↔
      (q ∈ A.accept ∧ c = ⟨none, (runCfg (Q := Q) ob x q d a u s).pos,
        (runCfg (Q := Q) ob x q d a u s).store⟩) ∨
      ∃ ℓ s', fire ℓ s = some s' ∧
        ((∃ v, u = v + 1 ∧ c = runCfg ob x (A.step q ℓ) d a v s') ∨
          ∃ b, u = 0 ∧ a = b + 1 ∧ c = runCfg ob x (A.step q ℓ) (!d) b x.length s') := by
  have hrun : ∀ (b : ι → Γ × SignType) (g : Bool → SignType),
      (fun j ↦ put (Sum.elim b (fun j ↦ ((runCfg (Q := Q) ob x q d a u s).store (.inr j) 0, g j)) j)
        ((runCfg (Q := Q) ob x q d a u s).store j)) =
      withClock (fun i ↦ put (b i) (s i))
        (seg (ob true) (a - x.length - (g false : ℤ)) (a - (g false : ℤ)))
        (put (sweep (ob true) x.length d u 0, g true) (sweep (ob true) x.length d u)) := by
    intro b g
    rw [runCfg_store, put_withClock]
    congr 1
    exact put_seg _ _ _ _
  have h1 : (runCfg (Q := Q) ob x q d a u s).store (.inr true) 0 =
    sweep (ob true) x.length d u 0 := rfl
  have h2 : (runCfg (Q := Q) ob x q d a u s).store (.inr false) 0 =
    seg (ob true) (a - x.length) a 0 := rfl
  constructor
  · rintro ⟨q₁, d₁, a₁, q', hq, hT, rfl⟩
    obtain rfl : CState.run q d = q₁ := Option.some.inj hq
    change ClockTr inp ob A (.run q d) _ _ d₁ a₁ q' at hT
    cases hT with
    | halt _ _ _ _ h =>
      refine Or.inl ⟨h, ?_⟩
      rw [put_id, moveInputPos_zero]
    | tick _ _ _ _ ℓ b hb h =>
      refine Or.inr ⟨ℓ, fun i ↦ put (b i) (s i), by simp only [fire]; exact hb ▸ rfl, Or.inl ?_⟩
      cases u with
      | zero => exact absurd ((sweep_zero _ _ _).symm.trans (h1.symm.trans h)).symm hob
      | succ v =>
        refine ⟨v, rfl, ?_⟩
        rw [hrun, moveInputPos_zero]
        simp only [Bool.cond_false, Bool.cond_true, put_sweep_succ, SignType.coe_zero, sub_zero]
        rfl
    | flip _ _ _ _ ℓ b hb h h' =>
      refine Or.inr ⟨ℓ, fun i ↦ put (b i) (s i), by simp only [fire]; exact hb ▸ rfl, Or.inr ?_⟩
      cases u with
      | succ v =>
        exact absurd ((sweep_succ _ _ (by omega)).symm.trans (h1.symm.trans h)) hob
      | zero =>
        cases a with
        | zero =>
          have h3 : seg (ob true) ((0 : ℕ) - x.length) (0 : ℕ) 0 = default := by
            rw [seg, ite_eq_right (by omega)]
          exact absurd (h3.symm.trans (h2.symm.trans h')).symm hob
        | succ b =>
          refine ⟨b, rfl, rfl, ?_⟩
          rw [hrun, moveInputPos_zero]
          simp only [Bool.cond_false, Bool.cond_true, put_sweep_zero, SignType.coe_one]
          rw [show ((b + 1 : ℕ) : ℤ) - x.length - 1 = b - x.length by omega,
            show ((b + 1 : ℕ) : ℤ) - 1 = b by omega]
          rfl
  · rintro (⟨hq, rfl⟩ | ⟨ℓ, s', hf, h⟩)
    · refine ⟨_, 0, _, _, rfl, .halt q d _ _ hq, ?_⟩
      rw [put_id, moveInputPos_zero]
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
      rcases h with ⟨v, rfl, rfl⟩ | ⟨b', rfl, rfl, rfl⟩
      · refine ⟨_, 0, _, _, rfl, .tick q d _ _ ℓ b hb (h1.trans (sweep_succ _ _ (by omega))), ?_⟩
        rw [hrun, moveInputPos_zero]
        simp only [Bool.cond_false, Bool.cond_true, put_sweep_succ, SignType.coe_zero, sub_zero]
        rfl
      · refine ⟨_, 0, _, _, rfl, .flip q d _ _ ℓ b hb (h1.trans (sweep_zero _ _ _)) ?_, ?_⟩
        · rw [h2, seg, ite_eq_left (by omega)]
        · rw [hrun, moveInputPos_zero]
          simp only [Bool.cond_false, Bool.cond_true, put_sweep_zero, SignType.coe_one]
          rw [show ((b' + 1 : ℕ) : ℤ) - x.length - 1 = b' - x.length by omega,
            show ((b' + 1 : ℕ) : ℤ) - 1 = b' by omega]
          rfl

theorem halts_run_iff {q : Q} {d : Bool} {a u : ℕ} {s : Store ι Γ} (ha : a ≤ x.length)
    (hu : u ≤ x.length) (hob : ob true ≠ default) :
    Halts (clocked inp ob A) (runCfg ob x q d a u s) ↔
      ∃ w, A.evalFrom q w ∈ A.accept ∧ w.length ≤ a * (x.length + 1) + u ∧ (exec w s).isSome := by
  constructor
  · rintro ⟨e, he, hq⟩
    generalize hc : runCfg ob x q d a u s = c at he
    induction he using ReflTransGen.head_induction_on generalizing q d a u s with
    | refl => subst hc; exact absurd hq (by simp [runCfg])
    | head hs _ ih =>
      subst hc
      rcases (step_run ha hu hob).mp hs with ⟨hq', -⟩ |
        ⟨ℓ, s', hf, ⟨v, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl⟩⟩
      · exact ⟨[], hq', Nat.zero_le _, rfl⟩
      · obtain ⟨w, h1, h2, h3⟩ := ih ha (by omega) rfl
        exact ⟨ℓ :: w, h1, by simp only [List.length_cons]; omega, by simpa [exec, hf] using h3⟩
      · obtain ⟨w, h1, h2, h3⟩ := ih (by omega) le_rfl rfl
        refine ⟨ℓ :: w, h1, ?_, by simpa [exec, hf] using h3⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  · rintro ⟨w, h1, h2, h3⟩
    induction w generalizing q d a u s with
    | nil => exact ⟨_, .single ((step_run ha hu hob).mpr (Or.inl ⟨h1, rfl⟩)), rfl⟩
    | cons ℓ w ih =>
      rw [exec, Option.isSome_bind] at h3
      obtain ⟨s', hf⟩ : ∃ s', fire ℓ s = some s' := by
        cases h : fire ℓ s with
        | none => simp [h] at h3
        | some s' => exact ⟨s', rfl⟩
      have h3' : (exec w s').isSome := by simpa [hf] using h3
      simp only [List.length_cons] at h2
      cases u with
      | succ v =>
        obtain ⟨e, he, hq⟩ := ih (d := d) (a := a) (u := v) ha (by omega) h1 (by omega) h3'
        exact ⟨e, .head ((step_run ha hu hob).mpr
          (Or.inr ⟨ℓ, s', hf, Or.inl ⟨v, rfl, rfl⟩⟩)) he, hq⟩
      | zero =>
        cases a with
        | zero => simp at h2
        | succ b =>
          obtain ⟨e, he, hq⟩ := ih (d := !d) (a := b) (u := x.length) (by omega) le_rfl h1
            (by simp only [Nat.add_mul, Nat.one_mul] at h2; omega) h3'
          exact ⟨e, .head ((step_run ha hu hob).mpr
            (Or.inr ⟨ℓ, s', hf, Or.inr ⟨b, rfl, rfl, rfl⟩⟩)) he, hq⟩

theorem fuel_step (hob : ob true ≠ default) {c c' : MCfg (ι ⊕ Bool) Γ (CState Q) x} {n : ℕ}
    (hF : Fuel inp ob x c n) (hs : (clocked inp ob A).Step c c') (hq : c'.state ≠ none) :
    ∃ n' < n, Fuel inp ob x c' n' := by
  cases hF with
  | copy j hj =>
    by_cases h : j = x.length
    · subst h
      rw [step_turn] at hs
      subst hs
      exact ⟨_, by omega, .back x.length le_rfl⟩
    · rw [step_copy (by omega)] at hs
      subst hs
      exact ⟨_, by omega, .copy (j + 1) (by omega)⟩
  | back p hp =>
    cases p with
    | zero =>
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by omega, step_start hob] at hs
      subst hs
      exact ⟨_, by simp only [clockBound]; omega, .run _ _ _ _ le_rfl le_rfl _⟩
    | succ p =>
      rw [show ((p + 1 : ℕ) : ℤ) - 1 = p by omega, step_back hob (by omega)] at hs
      subst hs
      exact ⟨_, by omega, .back p (by omega)⟩
  | run q d a u ha hu s =>
    rcases (step_run ha hu hob).mp hs with ⟨-, rfl⟩ |
      ⟨ℓ, s', hf, ⟨v, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl⟩⟩
    · exact absurd rfl hq
    · exact ⟨_, by omega, .run _ _ a v ha (by omega) _⟩
    · refine ⟨_, ?_, .run _ _ b x.length (by omega) le_rfl _⟩
      simp only [Nat.add_mul, Nat.one_mul]
      omega

end Clocked

-- For a regular program `P` over finitely many tapes with a finite alphabet, the words `x` for
-- which some word of `P` with at most `clockBound |x|` letters can be executed with `x` on tape
-- `inp` form a language in `NTIME (n ^ 2)`.
public theorem mem_NTIME_of_program {ι : Type} [DecidableEq ι] [Finite ι] [Finite Γ] [Inhabited Γ]
    (inp : ι) (ob : Bool → Γ) (hob : ob true ≠ default) {P : Language (Letter ι Γ)}
    (hP : P.IsRegular) :
    {x | ∃ s, RunIn P (clockBound x.length) (initStore inp ob x) s} ∈ NTIME (fun n ↦ n ^ 2) := by
  obtain ⟨Q, hQ, A, rfl⟩ := hP
  have := finite_cstate Q
  refine mem_NTIME_of_machine (clocked inp ob A) 5 2 (fun x ↦ ?_)
    (fun x c n ↦ ∃ m ≤ n, Fuel inp ob x c m) (fun x ↦ ?_) fun x c c' n ⟨m, hm, hF⟩ hs hq ↦ ?_
  · refine Iff.trans ?_ (halts_init hob).symm
    rw [halts_run_iff le_rfl le_rfl hob]
    constructor
    · rintro ⟨s, w, hw, hl, he⟩
      exact ⟨w, hw, hl, by simp [he]⟩
    · rintro ⟨w, hw, hl, he⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp he
      exact ⟨s, w, hw, hl, hs⟩
  · refine ⟨_, ?_, init_eq (inp := inp) (ob := ob) (A := A) ▸ Fuel.copy 0 (Nat.zero_le _)⟩
    have := Nat.le_self_pow two_ne_zero x.length
    simp only [clockBound, Nat.sub_zero]
    nlinarith
  · obtain ⟨m', hm', hF'⟩ := fuel_step hob hF hs hq
    exact ⟨m', by omega, m', le_rfl, hF'⟩

end Cslib.Complexity.NondetTimeHierarchy.Internal
