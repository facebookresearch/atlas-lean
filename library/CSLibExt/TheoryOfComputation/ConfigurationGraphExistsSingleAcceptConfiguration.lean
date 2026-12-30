/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.ConfigurationGraph

/-!
# A single accepting configuration for a space-bounded machine

The main result, `Cslib.Complexity.ConfigurationGraph.exists_single_acceptConfiguration`, modifies a
nondeterministic multi-tape Turing machine `M` over the boolean alphabet that decides a language in
time `t` and in space `S`. The modified machine decides the same language in some time bound and in
space `c * S n + c`, is deterministic when `M` is, accepts exactly when it ends in the accepting
configuration `Cslib.Complexity.ConfigurationGraph.acceptConfiguration`, and accepts an input
exactly when the input's configuration graph has a path from the start configuration to the
accepting configuration.

## The modified machine

The machine has two work tapes for each work tape of `M`: a copy of that tape and a marker tape,
whose heads move together.

* The first step writes `false` on cell `0` of every marker tape.
* The simulation performs the actions of `M`, except that it writes `true` on every scanned blank
  cell of a marker tape and that it emits nothing: the state distinguishes whether `M`'s output is
  empty, `[true]`, or another nonempty list. So the marked cells of a tape are those visited before
  the current step, and they form an interval containing cell `0`.
* When `M` halts with an output other than `[true]`, the machine moves its input head right and
  halts, so its input head is not on position `0`.
* When `M` halts with output `[true]`, one step marks the scanned cells and moves the input head
  left so it is not on the right-end blank. Then four sweeps of all the tapes clean them: right
  to the first cell without a mark, left to cell `0` while erasing, left to the first cell without a
  mark, and right to cell `0` while erasing, which also erases cell `0`. Then the input head moves
  left to position `0`, and the machine emits `true` and halts.

The heads leave the marked intervals by at most one cell, so the machine visits at most
`2 * S n + 4 * k` cells, where `k` is the number of work tapes of `M`. The cleaning phase ends
within a number of steps that depends only on `k`, `S n` and `n`. The proof does not use the
hypothesis that `S n` is at least `log₂ n`.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
  (space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ConfigurationGraph

open _root_.Turing

/-! ### Output summaries -/

/-- What the simulation remembers of an output word: `none` for the empty word, `some b` for the
one-bit word `[b]` and `some false` for every longer word. -/
private def code : List Bool → Option Bool
  | [] => none
  | [b] => some b
  | _ :: _ :: _ => some false

/-- The summary `code` after one more optional output symbol. -/
private def codeStep : Option Bool → Option Bool → Option Bool
  | o, none => o
  | none, some b => some b
  | some _, some _ => some false

private theorem code_append (l : List Bool) (a : Option Bool) :
    code (l ++ a.toList) = codeStep (code l) a := by
  rcases a with _ | a
  · cases h : code l <;> simp [codeStep, h]
  · rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> rfl

private theorem code_eq_some_true {l : List Bool} : code l = some true ↔ l = [true] := by
  rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> simp [code]

/-! ### The modified machine -/

/-- The states of the modified machine: `init` marks cell `0`, `sim q o` simulates state `q` of the
given machine after an output with summary `o`, `scan j` is the `j`-th cleaning sweep and `inp`
moves the input head to position `0`. -/
private inductive St (Q : Type) : Type
  | init
  | sim (q : Option Q) (o : Option Bool)
  | scan (j : Fin 4)
  | inp

private theorem finite_St (Q : Type) [Finite Q] : Finite (St Q) := by
  refine Finite.of_surjective
    (fun s : Unit ⊕ (Option Q × Option Bool) ⊕ Fin 4 ⊕ Unit => match s with
      | .inl _ => St.init
      | .inr (.inl (q, o)) => St.sim q o
      | .inr (.inr (.inl j)) => St.scan j
      | .inr (.inr (.inr _)) => St.inp) ?_
  rintro (_ | ⟨q, o⟩ | j | _)
  exacts [⟨.inl (), rfl⟩, ⟨.inr (.inl (q, o)), rfl⟩, ⟨.inr (.inr (.inl j)), rfl⟩,
    ⟨.inr (.inr (.inr ())), rfl⟩]

/-- Mark a scanned cell of a marker tape with `true` unless it already has a mark. -/
private def mark (s : Option Bool) : Option (Option Bool) :=
  if s = none then some (some true) else none

/-- The mark on which the `j`-th sweep stops. -/
private def stopSym : Fin 4 → Option Bool := ![none, some false, none, some false]
/-- What the `j`-th sweep writes before each move. -/
private def moveW : Fin 4 → Option (Option Bool) := ![none, some none, none, some none]
/-- The direction of the `j`-th sweep. -/
private def moveD : Fin 4 → SignType := ![1, -1, -1, 1]
/-- What is written at the end of the `j`-th sweep. -/
private def exitW : Fin 4 → Option (Option Bool) := ![none, none, none, some none]
/-- The head move at the end of the `j`-th sweep. -/
private def exitD : Fin 4 → SignType := ![-1, 0, 1, 0]
/-- The state after the `j`-th sweep. -/
private def next {Q : Type} : Fin 4 → St Q := ![.scan 1, .scan 2, .scan 3, .inp]

variable {k : ℕ} {State : Type*} {Q : Type} {x : List Bool}

/-- The tape of the modified machine that holds the `i`-th tape of the given machine. -/
private def simT (i : Fin k) : Fin (k + k) := i.castAdd k

/-- The tape of the modified machine that marks the cells visited on the `i`-th tape. -/
private def mrkT (i : Fin k) : Fin (k + k) := i.natAdd k

@[elab_as_elim] private theorem forall_tape {P : Fin (k + k) → Prop} (h₁ : ∀ i, P (simT i))
    (h₂ : ∀ i, P (mrkT i)) (j : Fin (k + k)) : P j :=
  Fin.addCases h₁ h₂ j

/-- The actions on the `k` simulated tapes and the `k` marker tapes. -/
private def both (f g : Fin k → Option (Option Bool) × SignType) :
    Fin (k + k) → Option (Option Bool) × SignType :=
  Fin.addCases (motive := fun _ => Option (Option Bool) × SignType) f g

@[simp] private theorem both_left (f g : Fin k → Option (Option Bool) × SignType) (i : Fin k) :
    both f g (simT i) = f i := Fin.addCases_left i

@[simp] private theorem both_right (f g : Fin k → Option (Option Bool) × SignType) (i : Fin k) :
    both f g (mrkT i) = g i := Fin.addCases_right i

/-- The action of the modified machine that simulates the action `a`. -/
private def simAct (e : State → Q) (o : Option Bool) (τ : Fin (k + k) → Option Bool)
    (a : Action k Bool State) : Action (k + k) Bool (St Q) where
  inputTape := a.inputTape
  workTapes := both a.workTapes fun i => (mark (τ (mrkT i)), (a.workTapes i).2)
  output := none
  state := some (.sim (a.state.map e) (codeStep o a.output))

/-- The actions of the modified machine outside the simulation, where `s₀` is the state in which
the simulation starts. -/
private def det (s₀ : St Q) :
    St Q → Option Bool → (Fin (k + k) → Option Bool) → Action (k + k) Bool (St Q)
  | .init, _, _ => ⟨0, both (fun _ => (none, 0)) fun _ => (some (some false), 0), none, some s₀⟩
  | .sim _ o, _, τ =>
    if o = some true then
      ⟨-1, both (fun _ => (none, 0)) fun i => (mark (τ (mrkT i)), 0), none, some (.scan 0)⟩
    else ⟨1, fun _ => (none, 0), none, none⟩
  | .scan j, _, τ =>
    if ∀ i : Fin k, τ (mrkT i) = stopSym j then
      ⟨0, fun _ => (exitW j, exitD j), none, some (next j)⟩
    else
      let f : Fin k → Option (Option Bool) × SignType := fun i =>
        if τ (mrkT i) = stopSym j then (none, 0) else (moveW j, moveD j)
      ⟨0, both f f, none, some (.scan j)⟩
  | .inp, σ, _ =>
    if σ = none then ⟨0, fun _ => (none, 0), some true, none⟩
    else ⟨-1, fun _ => (none, 0), none, some .inp⟩

/-- The modified machine. -/
private def mach (M : MultiTapeNTM k Bool State) (e : State ≃ Q) :
    MultiTapeNTM (k + k) Bool (St Q) where
  q₀ := .init
  Tr s σ τ b := match s with
    | .sim (some q) o =>
      ∃ a, M.Tr (e.symm q) σ (fun i => τ (simT i)) a ∧ b = simAct e o τ a
    | s => b = det (.sim (some (e M.q₀)) none) s σ τ

private theorem mach_isDeterministic {M : MultiTapeNTM k Bool State} (e : State ≃ Q)
    (hM : M.IsDeterministic) : (mach M e).IsDeterministic := by
  rintro (_ | ⟨_ | q, o⟩ | j | _) σ τ
  · exact ⟨_, rfl, fun _ h => h⟩
  · exact ⟨_, rfl, fun _ h => h⟩
  · obtain ⟨a, ha, hu⟩ := hM (e.symm q) σ fun i => τ (simT i)
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨a', ha', rfl⟩
    rw [hu a' ha']
  · exact ⟨_, rfl, fun _ h => h⟩
  · exact ⟨_, rfl, fun _ h => h⟩

/-! ### One pair of tapes -/

/-- The tape `f` after writing `o`, if it is a symbol or a blank, on cell `p`. -/
private def wr (f : ℤ → Option Bool) (p : ℤ) : Option (Option Bool) → ℤ → Option Bool
  | none => f
  | some s => Function.update f p s

/-- The marker tape `u` has the mark `false` on cell `0` and the mark `true` on the other cells of
the interval `[A, B]`, which contains `0`; outside this interval, `u` and `w` are blank. -/
private structure Full (u w : ℤ → Option Bool) (A B : ℤ) : Prop where
  left : A ≤ 0
  right : 0 ≤ B
  zero : u 0 = some false
  inside : ∀ z, A ≤ z → z ≤ B → z ≠ 0 → u z = some true
  outside : ∀ z, z < A ∨ B < z → u z = none ∧ w z = none

private theorem Full.eq_none_iff {u w : ℤ → Option Bool} {A B z : ℤ} (h : Full u w A B) :
    u z = none ↔ z < A ∨ B < z := by
  refine ⟨fun hz => ?_, fun hz => (h.outside z hz).1⟩
  by_contra hc
  rcases eq_or_ne z 0 with rfl | h0
  · simp [h.zero] at hz
  · simp [h.inside z (by omega) (by omega) h0] at hz

private theorem Full.eq_false_iff {u w : ℤ → Option Bool} {A B z : ℤ} (h : Full u w A B) :
    u z = some false ↔ z = 0 := by
  refine ⟨fun hz => ?_, fun hz => hz ▸ h.zero⟩
  by_contra h0
  by_cases hc : z < A ∨ B < z
  · simp [(h.outside z hc).1] at hz
  · simp [h.inside z (by omega) (by omega) h0] at hz

/-- Marking a cell next to the marked interval extends the interval by this cell. -/
private theorem Full.mark {u w w' : ℤ → Option Bool} {A B p : ℤ} (h : Full u w A B)
    (hA : A - 1 ≤ p) (hB : p ≤ B + 1) (hw : ∀ z, z ≠ p → w' z = w z) :
    Full (wr u p (mark (u p))) w' (min A p) (max B p) := by
  have hl := h.left
  have hr := h.right
  by_cases hp : u p = none
  · have hp' := h.eq_none_iff.mp hp
    have h0 : p ≠ 0 := by omega
    simp only [ConfigurationGraph.mark, hp, ite_true, wr]
    refine ⟨by omega, by omega, by rw [Function.update_of_ne h0.symm, h.zero], fun z h1 h2 h3 => ?_,
      fun z hz => ?_⟩
    · by_cases hzp : z = p
      · simp [hzp]
      · rw [Function.update_of_ne hzp, h.inside z (by omega) (by omega) h3]
    · have hzp : z ≠ p := by omega
      rw [Function.update_of_ne hzp, hw z hzp]
      exact h.outside z (by omega)
  · have hp' := mt h.eq_none_iff.mpr hp
    simp only [ConfigurationGraph.mark, hp, ite_false, wr]
    rw [min_eq_left (by omega), max_eq_left (by omega)]
    exact ⟨hl, hr, h.zero, h.inside, fun z hz => by
      rw [hw z (by omega)]
      exact h.outside z hz⟩

/-- Erasing the last cell of the marked interval. -/
private theorem Full.eraseRight {u w : ℤ → Option Bool} {A p : ℤ} (h : Full u w A p) (hp : 0 < p) :
    Full (wr u p (some none)) (wr w p (some none)) A (p - 1) := by
  have hl := h.left
  refine ⟨hl, by omega, by rw [wr, Function.update_of_ne hp.ne, h.zero], fun z h1 h2 h3 => ?_,
    fun z hz => ?_⟩
  · rw [wr, Function.update_of_ne (by omega), h.inside z h1 (by omega) h3]
  · by_cases hzp : z = p
    · simp [wr, hzp]
    · rw [wr, wr, Function.update_of_ne hzp, Function.update_of_ne hzp]
      exact h.outside z (by omega)

/-- Erasing the first cell of the marked interval. -/
private theorem Full.eraseLeft {u w : ℤ → Option Bool} {p B : ℤ} (h : Full u w p B) (hp : p < 0) :
    Full (wr u p (some none)) (wr w p (some none)) (p + 1) B := by
  have hr := h.right
  refine ⟨by omega, hr, by rw [wr, Function.update_of_ne hp.ne', h.zero], fun z h1 h2 h3 => ?_,
    fun z hz => ?_⟩
  · rw [wr, Function.update_of_ne (by omega), h.inside z (by omega) h2 h3]
  · by_cases hzp : z = p
    · simp [wr, hzp]
    · rw [wr, wr, Function.update_of_ne hzp, Function.update_of_ne hzp]
      exact h.outside z (by omega)

/-- Erasing the only marked cell. -/
private theorem Full.eraseZero {u w : ℤ → Option Bool} (h : Full u w 0 0) :
    wr u 0 (some none) = (fun _ => none) ∧ wr w 0 (some none) = fun _ => none := by
  constructor <;> funext z <;> by_cases hz : z = 0
  · simp [wr, hz]
  · rw [wr, Function.update_of_ne hz, (h.outside z (by omega)).1]
  · simp [wr, hz]
  · rw [wr, Function.update_of_ne hz, (h.outside z (by omega)).2]

/-- A tape `w` with marker tape `u` and both heads on cell `p` during a sweep, `d` moves before the
sweep ends on this tape. The first sweep moves right over the marked interval to the first blank;
the second moves left to cell `0`, erasing; the third moves left to the first blank; the fourth
moves right to cell `0`, erasing. Under `0 ≤ hi`, all marks lie in `[lo, hi]`. -/
private def TInv (lo hi : ℤ) (u w : ℤ → Option Bool) (p : ℤ) (d : ℕ) : Fin 4 → Prop
  | 0 => ∃ A B, lo ≤ A ∧ B ≤ hi ∧ Full u w A B ∧ A ≤ p ∧ p + d = B + 1
  | 1 => ∃ A, lo ≤ A ∧ p ≤ hi ∧ Full u w A p ∧ p = d
  | 2 => ∃ A, lo ≤ A ∧ Full u w A 0 ∧ p ≤ 0 ∧ p = A - 1 + d
  | 3 => lo ≤ p ∧ Full u w p 0 ∧ p + d = 0

private theorem TInv.bounds {lo hi : ℤ} {u w : ℤ → Option Bool} {p : ℤ} {d : ℕ} {j : Fin 4}
    (hhi : 0 ≤ hi) (h : TInv lo hi u w p d j) :
    lo - 1 ≤ p ∧ p ≤ hi + 1 ∧ (d : ℤ) ≤ hi - lo + 2 := by
  fin_cases j
  · obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
    have := h3.left
    have := h3.right
    omega
  · obtain ⟨A, h1, h2, h3, h4⟩ := h
    have := h3.left
    have := h3.right
    omega
  · obtain ⟨A, h1, h3, h4, h5⟩ := h
    have := h3.left
    omega
  · obtain ⟨h1, h3, h4⟩ := h
    have := h3.left
    omega

/-- A move of a sweep brings it one step closer to its end. -/
private theorem TInv.move {lo hi : ℤ} {u w : ℤ → Option Bool} {p : ℤ} {d : ℕ} {j : Fin 4}
    (h : TInv lo hi u w p d j) (hs : u p ≠ stopSym j) :
    ∃ d', d = d' + 1 ∧
      TInv lo hi (wr u p (moveW j)) (wr w p (moveW j)) (p + ((moveD j : SignType) : ℤ)) d' j := by
  fin_cases j
  · obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
    have hs' := mt h3.eq_none_iff.mpr hs
    refine ⟨d - 1, by omega, A, B, h1, h2, h3, ?_⟩
    simp [moveD]
    omega
  · obtain ⟨A, h1, h2, h3, h4⟩ := h
    have hs' := mt h3.eq_false_iff.mpr hs
    refine ⟨d - 1, by omega, A, h1, ?_⟩
    simp only [moveD, moveW]
    refine ⟨by simp; omega, h3.eraseRight (by omega), by simp; omega⟩
  · obtain ⟨A, h1, h3, h4, h5⟩ := h
    have hs' := mt h3.eq_none_iff.mpr hs
    refine ⟨d - 1, by omega, A, h1, h3, ?_⟩
    simp [moveD]
    omega
  · obtain ⟨h1, h3, h4⟩ := h
    have hs' := mt h3.eq_false_iff.mpr hs
    refine ⟨d - 1, by omega, ?_⟩
    simp only [moveD, moveW]
    refine ⟨by simp; omega, h3.eraseLeft (by omega), by simp; omega⟩

private theorem TInv.stop {lo hi : ℤ} {u w : ℤ → Option Bool} {p : ℤ} {d : ℕ} {j : Fin 4}
    (h : TInv lo hi u w p d j) (hs : u p = stopSym j) : d = 0 := by
  fin_cases j
  · obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
    have hs' := h3.eq_none_iff.mp hs
    omega
  · obtain ⟨A, h1, h2, h3, h4⟩ := h
    have hs' := h3.eq_false_iff.mp hs
    omega
  · obtain ⟨A, h1, h3, h4, h5⟩ := h
    have hs' := h3.eq_none_iff.mp hs
    omega
  · obtain ⟨h1, h3, h4⟩ := h
    have hs' := h3.eq_false_iff.mp hs
    omega

/-- The end of one of the first three sweeps starts the next sweep. -/
private theorem TInv.exit {lo hi : ℤ} {u w : ℤ → Option Bool} {p : ℤ} {d : ℕ} (j : Fin 3)
    (h : TInv lo hi u w p d j.castSucc) (hs : u p = stopSym j.castSucc) :
    ∃ d', TInv lo hi (wr u p (exitW j.castSucc)) (wr w p (exitW j.castSucc))
      (p + ((exitD j.castSucc : SignType) : ℤ)) d' j.succ := by
  have hd := h.stop hs
  fin_cases j
  · obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
    have := h3.right
    have hp : p + (((-1 : SignType)) : ℤ) = B := by simp; omega
    exact ⟨B.toNat, A, h1, by rw [show exitD _ = -1 from rfl, hp]; exact h2,
      by rw [show exitD _ = -1 from rfl, hp]; exact h3,
      by rw [show exitD _ = -1 from rfl, hp]; omega⟩
  · obtain ⟨A, h1, h2, h3, h4⟩ := h
    have := h3.left
    obtain rfl : p = 0 := by omega
    exact ⟨(1 - A).toNat, A, h1, h3, by simp [exitD], by simp [exitD]; omega⟩
  · obtain ⟨A, h1, h3, h4, h5⟩ := h
    have := h3.left
    have hp : p + (((1 : SignType)) : ℤ) = A := by simp; omega
    exact ⟨(-A).toNat, by rw [show exitD _ = 1 from rfl, hp]; exact h1,
      by rw [show exitD _ = 1 from rfl, hp]; exact h3,
      by rw [show exitD _ = 1 from rfl, hp]; omega⟩

/-- The end of the fourth sweep leaves both tapes blank, with the heads on cell `0`. -/
private theorem TInv.done {lo hi : ℤ} {u w : ℤ → Option Bool} {p : ℤ} {d : ℕ}
    (h : TInv lo hi u w p d 3) (hs : u p = stopSym 3) :
    p = 0 ∧ wr u p (exitW 3) = (fun _ => none) ∧ wr w p (exitW 3) = fun _ => none := by
  obtain ⟨h1, h3, h4⟩ := h
  obtain rfl : p = 0 := h3.eq_false_iff.mp hs
  exact ⟨rfl, h3.eraseZero⟩

/-! ### Steps of the modified machine -/

private theorem signType_bounds (s : SignType) : -1 ≤ (s : ℤ) ∧ (s : ℤ) ≤ 1 := by
  cases s <;> simp

private theorem apply_workTapes_eq {l : ℕ} {S : Type*} (a : Action l Bool S) (c : Cfg l Bool S x)
    (i : Fin l) :
    (a.apply c).workTapes i = wr (c.workTapes i) (c.workTapePos i) (a.workTapes i).1 := by
  simp only [Action.apply]
  cases (a.workTapes i).1 <;> rfl

private theorem step_mach_iff {M : MultiTapeNTM k Bool State} {e : State ≃ Q}
    {c c' : Cfg (k + k) Bool (St Q) x} {s : St Q} (hs : c.state = some s)
    (hne : ∀ q o, s ≠ .sim (some q) o) :
    (mach M e).Step c c' ↔
      c' = (det (.sim (some (e M.q₀)) none) s c.inputSymbol c.workTapeSymbols).apply c := by
  rw [MultiTapeNTM.Step, hs]
  rcases s with _ | ⟨_ | q, o⟩ | j | _
  · exact ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨_, rfl, h⟩⟩
  · exact ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨_, rfl, h⟩⟩
  · exact absurd rfl (hne q o)
  · exact ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨_, rfl, h⟩⟩
  · exact ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨_, rfl, h⟩⟩

/-- The configuration `c` of the modified machine simulates the configuration `m` of the given
machine, with the cells of `[lo i, hi i]` marked on the `i`-th marker tape. -/
private structure SimInv (e : State ≃ Q) (m : Cfg k Bool State x) (lo hi : Fin k → ℤ)
    (c : Cfg (k + k) Bool (St Q) x) : Prop where
  state : c.state = some (.sim (m.state.map e) (code m.output))
  inputPos : c.inputPos = m.inputPos
  tape : ∀ i : Fin k, c.workTapes (simT i) = m.workTapes i
  pos : ∀ i : Fin k, c.workTapePos (simT i) = m.workTapePos i
  pos' : ∀ i : Fin k, c.workTapePos (mrkT i) = m.workTapePos i
  full : ∀ i : Fin k, Full (c.workTapes (mrkT i)) (m.workTapes i) (lo i) (hi i)
  near : ∀ i, lo i - 1 ≤ m.workTapePos i ∧ m.workTapePos i ≤ hi i + 1
  output : c.output = []

private theorem SimInv.inputSymbol {e : State ≃ Q} {m : Cfg k Bool State x} {lo hi : Fin k → ℤ}
    {c : Cfg (k + k) Bool (St Q) x} (h : SimInv e m lo hi c) : c.inputSymbol = m.inputSymbol := by
  simp only [Cfg.inputSymbol, h.inputPos]

private theorem SimInv.workTapeSymbols {e : State ≃ Q} {m : Cfg k Bool State x}
    {lo hi : Fin k → ℤ} {c : Cfg (k + k) Bool (St Q) x} (h : SimInv e m lo hi c) :
    (fun i : Fin k => c.workTapeSymbols (simT i)) = m.workTapeSymbols := by
  funext i
  simp only [Cfg.workTapeSymbols, h.tape, h.pos]

/-- The first step marks the cells `0` and starts the simulation. -/
private theorem simInv_init (M : MultiTapeNTM k Bool State) (e : State ≃ Q)
    (σ : Option Bool) (τ : Fin (k + k) → Option Bool) :
    SimInv e (M.initCfg x) (fun _ => 0) (fun _ => 0)
      ((det (.sim (some (e M.q₀)) none) .init σ τ).apply ((mach M e).initCfg x)) where
  state := rfl
  inputPos := by simp [det, mach]
  tape i := by rw [apply_workTapes_eq]; simp [det, wr]
  pos i := by simp [det]
  pos' i := by simp [det]
  full i := by
    rw [apply_workTapes_eq]
    simp only [det, both_right, MultiTapeNTM.initCfg, Cfg.init, wr]
    refine ⟨le_rfl, le_rfl, by simp, fun z h1 h2 h3 => absurd (le_antisymm h2 h1) h3,
      fun z hz => ⟨Function.update_of_ne (by omega) _ _, rfl⟩⟩
  near i := by simp
  output := rfl

/-- The modified machine simulates an action of the given machine. -/
private theorem SimInv.apply {e : State ≃ Q} {m : Cfg k Bool State x} {lo hi : Fin k → ℤ}
    {c : Cfg (k + k) Bool (St Q) x} (h : SimInv e m lo hi c) (a : Action k Bool State) :
    SimInv e (a.apply m) (fun i => min (lo i) (m.workTapePos i))
      (fun i => max (hi i) (m.workTapePos i))
      ((simAct e (code m.output) c.workTapeSymbols a).apply c) where
  state := by simp [simAct, code_append]
  inputPos := by simp [simAct, h.inputPos]
  tape i := by
    rw [apply_workTapes_eq, apply_workTapes_eq, h.tape, h.pos]
    simp [simAct]
  pos i := by simp [simAct, h.pos]
  pos' i := by simp [simAct, h.pos']
  full i := by
    rw [apply_workTapes_eq, apply_workTapes_eq, h.pos']
    simp only [simAct, both_right, Cfg.workTapeSymbols, h.pos']
    refine (h.full i).mark (h.near i).1 (h.near i).2 fun z hz => ?_
    rcases (a.workTapes i).1 with _ | s
    · rfl
    · exact Function.update_of_ne hz _ _
  near i := by
    have h1 := signType_bounds (a.workTapes i).2
    have h2 := h.near i
    simp only [Action.apply_workTapePos]
    omega
  output := by simp [simAct, h.output]

/-- The configuration `c` is in the `j`-th cleaning sweep, `d i` moves before the sweep ends on the
`i`-th pair of tapes. -/
private structure ScanInv (lo hi : Fin k → ℤ) (d : Fin k → ℕ) (j : Fin 4)
    (c : Cfg (k + k) Bool (St Q) x) : Prop where
  state : c.state = some (.scan j)
  pos : ∀ i : Fin k, c.workTapePos (simT i) = c.workTapePos (mrkT i)
  tape : ∀ i : Fin k, TInv (lo i) (hi i) (c.workTapes (mrkT i)) (c.workTapes (simT i))
    (c.workTapePos (mrkT i)) (d i) j
  output : c.output = []
  inputPos : c.inputPos.val ≤ x.length

/-- The configuration `c` has blank work tapes and the work heads on the cells `0`, and moves the
input head to position `0`. -/
private structure InpInv (c : Cfg (k + k) Bool (St Q) x) : Prop where
  state : c.state = some .inp
  tape : c.workTapes = fun _ _ => none
  pos : c.workTapePos = fun _ => 0
  output : c.output = []
  inputPos : c.inputPos.val ≤ x.length

/-- The configuration `c` is the accepting configuration with output `[true]`. -/
private structure Acc (c : Cfg (k + k) Bool (St Q) x) : Prop where
  core : c.core = acceptConfiguration (k + k) Bool (St Q) x.length
  output : c.output = [true]

/-- The configuration `c` is halted without output and with the input head off position `0`. -/
private structure Rej (c : Cfg (k + k) Bool (St Q) x) : Prop where
  state : c.state = none
  output : c.output = []
  inputPos : c.inputPos ≠ 0

/-- When the given machine halts with an output other than `[true]`, the modified machine halts. -/
private theorem SimInv.reject {e : State ≃ Q} {m : Cfg k Bool State x} {lo hi : Fin k → ℤ}
    {c : Cfg (k + k) Bool (St Q) x} (h : SimInv e m lo hi c) (hm : m.output ≠ [true])
    (s₀ : St Q) (σ : Option Bool) (τ : Fin (k + k) → Option Bool) :
    Rej ((det s₀ (.sim none (code m.output)) σ τ).apply c) := by
  have ho := mt code_eq_some_true.mp hm
  simp only [det, ho, ite_false]
  refine ⟨rfl, by simp [h.output], fun h0 => ?_⟩
  have h1 := val_moveInputPos_eq c.inputPos 1
  have h2 : moveInputPos c.inputPos 1 = 0 := h0
  rw [h2] at h1
  simp at h1
  omega

/-- When the given machine halts with output `[true]`, the first cleaning sweep starts. -/
private theorem SimInv.accept {e : State ≃ Q} {m : Cfg k Bool State x} {lo hi : Fin k → ℤ}
    {c : Cfg (k + k) Bool (St Q) x} (h : SimInv e m lo hi c) (hm : m.output = [true])
    (s₀ : St Q) (σ : Option Bool) :
    ∃ d, ScanInv (fun i => min (lo i) (m.workTapePos i)) (fun i => max (hi i) (m.workTapePos i)) d 0
      ((det s₀ (.sim none (code m.output)) σ c.workTapeSymbols).apply c) := by
  have ho := code_eq_some_true.mpr hm
  simp only [det, ho, ite_true]
  refine ⟨fun i => (max (hi i) (m.workTapePos i) + 1 - m.workTapePos i).toNat, rfl, fun i => ?_,
    fun i => ⟨min (lo i) (m.workTapePos i), max (hi i) (m.workTapePos i), le_rfl, le_rfl, ?_, ?_⟩,
    by simp [h.output], ?_⟩
  · simp [h.pos, h.pos']
  · rw [apply_workTapes_eq, apply_workTapes_eq, h.pos', h.pos, h.tape]
    simp only [both_left, both_right, Cfg.workTapeSymbols, h.pos']
    exact (h.full i).mark (h.near i).1 (h.near i).2 fun _ _ => rfl
  · simp only [Action.apply_workTapePos, both_right, h.pos', SignType.coe_zero]
    omega
  · have h1 := val_moveInputPos_eq c.inputPos (-1)
    have h2 := c.inputPos.isLt
    change (moveInputPos c.inputPos (-1)).val ≤ x.length
    simp at h1
    omega

/-- The configuration `c` is in the cleaning phase of an accepting computation, which halts within
the given number of steps. -/
private inductive Clean (lo hi : Fin k → ℤ) (W : ℕ) (c : Cfg (k + k) Bool (St Q) x) : ℕ → Prop
  | scan (j : Fin 4) (d : Fin k → ℕ) (h : ScanInv lo hi d j c) :
    Clean lo hi W c ((3 - j.val) * (k * W + 1) + ∑ i, d i + (x.length + 2))
  | inp (h : InpInv c) : Clean lo hi W c (c.inputPos.val + 1)

private theorem InpInv.step {c : Cfg (k + k) Bool (St Q) x} (h : InpInv c) (s₀ : St Q)
    (τ : Fin (k + k) → Option Bool) :
    Acc ((det s₀ .inp c.inputSymbol τ).apply c) ∨
      InpInv ((det s₀ .inp c.inputSymbol τ).apply c) ∧
        ((det s₀ .inp c.inputSymbol τ).apply c).inputPos.val < c.inputPos.val := by
  by_cases hσ : c.inputSymbol = none
  · have h0 : c.inputPos = 0 := by
      by_contra h0
      have h1 : c.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
      have h2 := h.inputPos
      rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega)] at hσ
      simp at hσ
    left
    simp only [det, hσ, ite_true]
    refine ⟨?_, by simp [h.output]⟩
    simp only [Cfg.core, Cfg.storage, acceptConfiguration, Action.apply, h.tape, h.pos, h0,
      moveInputPos_zero, SignType.coe_zero, add_zero]
  · have h1 : c.inputPos.val ≠ 0 := fun h1 => hσ (inputSymbol_eq_none_of_boundary (.inl h1))
    have h2 := val_moveInputPos_eq c.inputPos (-1)
    have h3 := h.inputPos
    simp at h2
    right
    simp only [det, hσ, ite_false]
    have h4 : (moveInputPos c.inputPos (-1)).val < c.inputPos.val := by omega
    refine ⟨⟨rfl, ?_, ?_, by simp [h.output], h4.le.trans h3⟩, h4⟩
    · simp [h.tape]
    · simp [h.pos]

private theorem ScanInv.step {lo hi : Fin k → ℤ} {d : Fin k → ℕ} {j : Fin 4}
    {c : Cfg (k + k) Bool (St Q) x} (h : ScanInv lo hi d j c) (s₀ : St Q) (σ : Option Bool)
    (hs : ¬∀ i : Fin k, c.workTapeSymbols (mrkT i) = stopSym j) :
    ∃ d', ∑ i, d' i < ∑ i, d i ∧
      ScanInv lo hi d' j ((det s₀ (.scan j) σ c.workTapeSymbols).apply c) := by
  simp only [det, hs, ite_false]
  have ht : ∀ i : Fin k, ∃ d', d' ≤ d i ∧
      (c.workTapeSymbols (mrkT i) ≠ stopSym j → d' < d i) ∧
      let f := if c.workTapeSymbols (mrkT i) = stopSym j then (none, 0) else (moveW j, moveD j)
      TInv (lo i) (hi i) (wr (c.workTapes (mrkT i)) (c.workTapePos (mrkT i)) f.1)
        (wr (c.workTapes (simT i)) (c.workTapePos (mrkT i)) f.1)
        (c.workTapePos (mrkT i) + (f.2 : ℤ)) d' j := by
    intro i
    by_cases hi : c.workTapeSymbols (mrkT i) = stopSym j
    · exact ⟨d i, le_rfl, fun h => absurd hi h, by simpa [hi, wr] using h.tape i⟩
    · obtain ⟨d', hd, hd'⟩ := (h.tape i).move hi
      exact ⟨d', by omega, fun _ => by omega, by simpa only [hi, ite_false] using hd'⟩
  choose d' hd1 hd2 hd3 using ht
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hs
  refine ⟨d', Finset.sum_lt_sum (fun i _ => hd1 i) ⟨i₀, Finset.mem_univ _, hd2 i₀ hi₀⟩, rfl,
    fun i => by simp [h.pos], fun i => ?_, by simp [h.output], ?_⟩
  · rw [apply_workTapes_eq, apply_workTapes_eq, h.pos]
    simpa only [both_left, both_right, Action.apply_workTapePos] using hd3 i
  · simpa using h.inputPos

private theorem ScanInv.exit {lo hi : Fin k → ℤ} {d : Fin k → ℕ} (j : Fin 3)
    {c : Cfg (k + k) Bool (St Q) x} (h : ScanInv lo hi d j.castSucc c) (s₀ : St Q)
    (σ : Option Bool)
    (hs : ∀ i : Fin k, c.workTapeSymbols (mrkT i) = stopSym j.castSucc) :
    ∃ d', ScanInv lo hi d' j.succ ((det s₀ (.scan j.castSucc) σ c.workTapeSymbols).apply c) := by
  simp only [det, hs, implies_true, ite_true]
  choose d' hd' using fun i => (h.tape i).exit j (hs i)
  refine ⟨d', by fin_cases j <;> rfl, fun i => by simp [h.pos], fun i => ?_, by simp [h.output],
    by simpa using h.inputPos⟩
  rw [apply_workTapes_eq, apply_workTapes_eq, h.pos]
  exact hd' i

private theorem ScanInv.done {lo hi : Fin k → ℤ} {d : Fin k → ℕ}
    {c : Cfg (k + k) Bool (St Q) x} (h : ScanInv lo hi d 3 c) (s₀ : St Q) (σ : Option Bool)
    (hs : ∀ i : Fin k, c.workTapeSymbols (mrkT i) = stopSym 3) :
    InpInv ((det s₀ (.scan 3) σ c.workTapeSymbols).apply c) := by
  simp only [det, hs, implies_true, ite_true]
  have hd := fun i => (h.tape i).done (hs i)
  refine ⟨rfl, funext fun i => ?_, funext fun i => ?_, by simp [h.output],
    by simpa using h.inputPos⟩
  · rw [apply_workTapes_eq]
    refine forall_tape (fun i => ?_) (fun i => ?_) i
    · rw [h.pos]
      exact (hd i).2.2
    · exact (hd i).2.1
  · refine forall_tape (fun i => ?_) (fun i => ?_) i
    · simp [h.pos, (hd i).1, exitD]
    · simp [(hd i).1, exitD]

/-- A step of the cleaning phase accepts or decreases the bound on the number of steps left. -/
private theorem Clean.step {lo hi : Fin k → ℤ} {W r : ℕ} {c : Cfg (k + k) Bool (St Q) x}
    (hhi : ∀ i, 0 ≤ hi i) (hW : ∀ i, hi i - lo i + 2 ≤ W) (h : Clean lo hi W c r) (s₀ : St Q) :
    ∃ s, c.state = some s ∧ (∀ q o, s ≠ .sim (some q) o) ∧
      (Acc ((det s₀ s c.inputSymbol c.workTapeSymbols).apply c) ∨
        ∃ r' < r, Clean lo hi W ((det s₀ s c.inputSymbol c.workTapeSymbols).apply c) r') := by
  rcases h with ⟨j, d, h⟩ | h
  · refine ⟨_, h.state, by simp, .inr ?_⟩
    by_cases hs : ∀ i : Fin k, c.workTapeSymbols (mrkT i) = stopSym j
    · induction j using Fin.lastCases with
      | last =>
        have h' : InpInv ((det s₀ (.scan (Fin.last 3)) c.inputSymbol c.workTapeSymbols).apply c) :=
          h.done s₀ c.inputSymbol hs
        exact ⟨_, by have := h'.inputPos; omega, .inp h'⟩
      | cast j =>
        obtain ⟨d', h'⟩ := h.exit j s₀ c.inputSymbol hs
        refine ⟨_, ?_, .scan j.succ d' h'⟩
        have hd : ∑ i, d' i ≤ k * W := by
          calc ∑ i, d' i ≤ ∑ _i : Fin k, W := Finset.sum_le_sum fun i _ => by
                have := ((h'.tape i).bounds (hhi i)).2.2
                have := hW i
                omega
            _ = k * W := by simp
        have hj : 3 - j.castSucc.val = (3 - j.succ.val) + 1 := by
          have := j.isLt
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        rw [hj, Nat.add_mul]
        omega
    · obtain ⟨d', hd, h'⟩ := h.step s₀ c.inputSymbol hs
      exact ⟨_, by omega, .scan j d' h'⟩
  · refine ⟨_, h.state, by simp, ?_⟩
    rcases h.step s₀ c.workTapeSymbols with h' | ⟨h', hlt⟩
    · exact .inl h'
    · exact .inr ⟨_, by omega, .inp h'⟩

/-! ### Computation paths -/

section Paths

variable {l : ℕ} {S : Type*} {N : MultiTapeNTM l Bool S}

/-- The computation path `p` with one more step. -/
private def extend (p : N.ComputationPath x) (c : Cfg l Bool S x) (h : N.Step p.last c) :
    N.ComputationPath x :=
  ⟨p.toRunPath.snoc c h, by rw [RelSeries.head_snoc]; exact p.head_eq⟩

private theorem extend_last (p : N.ComputationPath x) (c : Cfg l Bool S x) (h : N.Step p.last c) :
    (extend p c h).last = c :=
  RelSeries.last_snoc p.toRunPath c h

private theorem extend_time (p : N.ComputationPath x) (c : Cfg l Bool S x) (h : N.Step p.last c) :
    (extend p c h).time = p.time + 1 := rfl

/-- The path `p` visits the interval `[lo i, hi i]`, which contains `0`, on the `i`-th tape. -/
private def Visits (p : N.ComputationPath x) (lo hi : Fin l → ℤ) : Prop :=
  ∀ i, lo i ≤ 0 ∧ 0 ≤ hi i ∧
    Finset.Icc (lo i) (hi i) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i

/-- The path also visits the intervals extended by adjacent positions of its last heads. -/
private theorem Visits.grow {p : N.ComputationPath x} {lo hi : Fin l → ℤ} (h : Visits p lo hi)
    (hn : ∀ i, lo i - 1 ≤ p.last.workTapePos i ∧ p.last.workTapePos i ≤ hi i + 1) :
    Visits p (fun i => min (lo i) (p.last.workTapePos i))
      (fun i => max (hi i) (p.last.workTapePos i)) := by
  intro i
  obtain ⟨h1, h2, h3⟩ := h i
  have h4 := hn i
  refine ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _), fun z hz => ?_⟩
  simp only [Finset.mem_Icc] at hz
  by_cases hzp : z = p.last.workTapePos i
  · exact (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mpr ⟨_, RelSeries.last_mem _, hzp.symm⟩
  · exact h3 (Finset.mem_Icc.mpr (by omega))

private theorem Visits.extend {p : N.ComputationPath x} {lo hi : Fin l → ℤ} (h : Visits p lo hi)
    (c : Cfg l Bool S x) (hc : N.Step p.last c) :
    Visits (extend p c hc) lo hi := fun i => by
  refine ⟨(h i).1, (h i).2.1, (h i).2.2.trans ?_⟩
  exact (Finset.subset_insert _ _).trans
    (MultiTapeNTM.RunPath.visitedByTapeHead_snoc p.toRunPath c hc i).ge

/-- The intervals have at most as many cells in total as the path visits. -/
private theorem Visits.sum_card_le {p : N.ComputationPath x} {lo hi : Fin l → ℤ}
    (h : Visits p lo hi) : ∑ i, (Finset.Icc (lo i) (hi i)).card ≤ p.space :=
  Finset.sum_le_sum fun i _ => Finset.card_le_card (h i).2.2

private theorem Visits.width {p : N.ComputationPath x} {lo hi : Fin l → ℤ} (h : Visits p lo hi)
    {s : ℕ} (hs : p.space ≤ s) (i : Fin l) : hi i - lo i + 2 ≤ ((s + 1 : ℕ) : ℤ) := by
  have h1 := (Finset.single_le_sum (f := fun i => (Finset.Icc (lo i) (hi i)).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (h.sum_card_le.trans hs)
  have h2 := h i
  simp only [Int.card_Icc] at h1
  omega

end Paths

/-- On each pair of tapes, the heads of `c` are on cells of the interval `[lo i, hi i]` or on cells
next to it. -/
private def Near (lo hi : Fin k → ℤ) (c : Cfg (k + k) Bool (St Q) x) : Prop :=
  ∀ i : Fin k, (lo i - 1 ≤ c.workTapePos (simT i) ∧ c.workTapePos (simT i) ≤ hi i + 1) ∧
    lo i - 1 ≤ c.workTapePos (mrkT i) ∧ c.workTapePos (mrkT i) ≤ hi i + 1

/-- A bound on the number of steps of the cleaning phase. -/
private def cleanBound (k W n : ℕ) : ℕ := 4 * (k * W + 1) + (n + 2)

/-- The configuration `c` of the modified machine after `n` steps corresponds to the computation
path `q` of the given machine (combined with `Visits` for the `[lo i, hi i]` bounds). -/
private inductive Phase (M : MultiTapeNTM k Bool State) (e : State ≃ Q) (T W : ℕ)
    (q : M.ComputationPath x) (lo hi : Fin k → ℤ) (n : ℕ) (c : Cfg (k + k) Bool (St Q) x) : Prop
  | init (hc : c = (mach M e).initCfg x) (hn : n = 0) (ht : q.time ≤ T)
    (h : ∀ σ τ, SimInv e q.last lo hi
      ((det (.sim (some (e M.q₀)) none) .init σ τ).apply c))
  | sim (h : SimInv e q.last lo hi c) (hn : n ≤ q.time + 1) (ht : q.time ≤ T)
  | clean (r : ℕ) (hq : q.last.Halted) (ho : q.last.output = [true]) (h : Clean lo hi W c r)
    (hn : n + r ≤ T + 2 + cleanBound k W x.length)
  | acc (hq : q.last.Halted) (ho : q.last.output = [true]) (h : Acc c)
  | rej (hq : q.last.Halted) (ho : q.last.output ≠ [true]) (h : Rej c) (hp : Near lo hi c)

private theorem Acc.halted {c : Cfg (k + k) Bool (St Q) x} (h : Acc c) : c.Halted :=
  congrArg (fun C => C.2.state) h.core

private theorem Clean.pos {lo hi : Fin k → ℤ} {W r : ℕ} {c : Cfg (k + k) Bool (St Q) x}
    (h : Clean lo hi W c r) : 0 < r := by
  rcases h with ⟨j, d, h⟩ | h <;> omega

private theorem Clean.not_halted {lo hi : Fin k → ℤ} {W r : ℕ} {c : Cfg (k + k) Bool (St Q) x}
    (h : Clean lo hi W c r) : ¬c.Halted := by
  rcases h with ⟨j, d, h⟩ | h <;> simp [Cfg.Halted, h.state]

private theorem Phase.near {M : MultiTapeNTM k Bool State} {e : State ≃ Q} {T W : ℕ}
    {q : M.ComputationPath x} {lo hi : Fin k → ℤ} {n : ℕ} {c : Cfg (k + k) Bool (St Q) x}
    (hV : Visits q lo hi) (h : Phase M e T W q lo hi n c) : Near lo hi c := by
  have h0 : (c.workTapePos = fun _ => 0) → Near lo hi c := fun hc i => by
    have := hV i
    simp only [hc]
    omega
  rcases h with ⟨rfl, -, -, -⟩ | ⟨h, -, -⟩ | ⟨r, -, -, h, -⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩
  · exact h0 rfl
  · intro i
    rw [h.pos, h.pos']
    exact ⟨h.near i, h.near i⟩
  · rcases h with ⟨j, d, h⟩ | h
    · intro i
      rw [h.pos]
      have := (h.tape i).bounds (hV i).2.1
      omega
    · exact h0 h.pos
  · exact h0 (congrArg (fun C => C.2.workTapePos) h.core)
  · exact h

/-- After the time bound, the modified machine is halted. -/
private theorem Phase.halted_of_le {M : MultiTapeNTM k Bool State} {e : State ≃ Q} {T W : ℕ}
    {q : M.ComputationPath x} {lo hi : Fin k → ℤ} {n : ℕ} {c : Cfg (k + k) Bool (St Q) x}
    (h : Phase M e T W q lo hi n c) (hn : T + 2 + cleanBound k W x.length ≤ n) : c.Halted := by
  rcases h with ⟨-, h1, -, -⟩ | ⟨-, h1, h2⟩ | ⟨r, -, -, h, h1⟩ | ⟨-, -, h⟩ | ⟨-, -, h, -⟩
  · omega
  · omega
  · have := h.pos
    omega
  · exact h.halted
  · exact h.state

/-- A halted configuration of the modified machine is the accepting configuration with output
`[true]` if the simulated path `q` outputs `[true]`, and is halted elsewhere otherwise. -/
private theorem Phase.of_halted {M : MultiTapeNTM k Bool State} {e : State ≃ Q} {T W : ℕ}
    {q : M.ComputationPath x} {lo hi : Fin k → ℤ} {n : ℕ} {c : Cfg (k + k) Bool (St Q) x}
    (h : Phase M e T W q lo hi n c) (hc : c.Halted) :
    q.last.Halted ∧ (q.last.output = [true] ∧ Acc c ∨ q.last.output ≠ [true] ∧ Rej c) := by
  rcases h with ⟨rfl, -, -, -⟩ | ⟨h, -, -⟩ | ⟨r, -, -, h, -⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h, -⟩
  · simp [Cfg.Halted] at hc
  · simp [Cfg.Halted, h.state] at hc
  · exact absurd hc h.not_halted
  · exact ⟨h1, .inl ⟨h2, h⟩⟩
  · exact ⟨h1, .inr ⟨h2, h⟩⟩

/-- A step of the simulation. -/
private theorem SimInv.extend {M : MultiTapeNTM k Bool State} {e : State ≃ Q} {T : ℕ}
    (hT : ∀ q : M.ComputationPath x, T ≤ q.time → q.last.Halted) {q : M.ComputationPath x}
    {lo hi : Fin k → ℤ} {c : Cfg (k + k) Bool (St Q) x} (hV : Visits q lo hi)
    (h : SimInv e q.last lo hi c) {s : State} (hs : q.last.state = some s) {a : Action k Bool State}
    (ha : M.Tr s q.last.inputSymbol q.last.workTapeSymbols a) :
    ∃ (q' : M.ComputationPath x) (lo' hi' : Fin k → ℤ), q'.last = a.apply q.last ∧
      (∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i) ∧ Visits q' lo' hi' ∧
      SimInv e q'.last lo' hi'
        ((simAct e (code q.last.output) c.workTapeSymbols a).apply c) ∧
      q'.time = q.time + 1 ∧ q'.time ≤ T := by
  have hstep : M.Step q.last (a.apply q.last) := by
    rw [MultiTapeNTM.Step, hs]
    exact ⟨a, ha, rfl⟩
  have ht : ¬T ≤ q.time := fun ht => by simp [hT q ht] at hs
  refine ⟨ConfigurationGraph.extend q _ hstep, fun i => min (lo i) (q.last.workTapePos i),
    fun i => max (hi i) (q.last.workTapePos i), extend_last _ _ _,
    fun i => ⟨min_le_left _ _, le_max_left _ _⟩, (hV.grow h.near).extend _ hstep, ?_, rfl, ?_⟩
  · rw [extend_last]
    exact h.apply a
  · rw [extend_time]
    omega

/-- Either the given machine is running and is being simulated, or the modified machine has exactly
one next configuration, which corresponds to the same computation path of the given machine. -/
private theorem Phase.next {M : MultiTapeNTM k Bool State} {e : State ≃ Q} {T s : ℕ}
    {q : M.ComputationPath x} (hs : q.space ≤ s) {lo hi : Fin k → ℤ} {n : ℕ}
    {c : Cfg (k + k) Bool (St Q) x} (hV : Visits q lo hi) (h : Phase M e T (s + 1) q lo hi n c) :
    ((∃ s, q.last.state = some s) ∧ SimInv e q.last lo hi c ∧ n ≤ q.time + 1) ∨
    ∃ c', (∀ c'', (mach M e).Step c c'' ↔ c'' = c') ∧ ∃ lo' hi' : Fin k → ℤ,
      (∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i) ∧ Visits q lo' hi' ∧
        Phase M e T (s + 1) q lo' hi' (n + 1) c' := by
  have hstay : c.Halted → ∀ c'', (mach M e).Step c c'' ↔ c'' = c := fun h c'' =>
    MultiTapeNTM.step_of_halt h
  rcases h with ⟨rfl, hn, ht, h⟩ | ⟨h, hn, ht⟩ | ⟨r, hq, ho, h, hn⟩ | ⟨hq, ho, h⟩ | ⟨hq, ho, h, hp⟩
  · exact .inr ⟨_, fun c'' => step_mach_iff (s := .init) rfl (by simp), lo, hi,
      fun i => ⟨le_rfl, le_rfl⟩, hV, .sim (h _ _) (by omega) ht⟩
  · rcases hq : q.last.state with _ | s'
    · right
      have hstate : c.state = some (.sim none (code q.last.output)) := by
        rw [h.state, hq]
        rfl
      have hV' := hV.grow h.near
      refine ⟨_, fun c'' => step_mach_iff hstate (by simp),
        fun i => min (lo i) (q.last.workTapePos i), fun i => max (hi i) (q.last.workTapePos i),
        fun i => ⟨min_le_left _ _, le_max_left _ _⟩, hV', ?_⟩
      by_cases ho : q.last.output = [true]
      · obtain ⟨d, hd⟩ := h.accept ho (.sim (some (e M.q₀)) none) c.inputSymbol
        refine .clean _ hq ho (.scan 0 d hd) ?_
        have hd' : ∑ i, d i ≤ k * (s + 1) := by
          calc ∑ i, d i ≤ ∑ _i : Fin k, (s + 1) := Finset.sum_le_sum fun i _ => by
                have h1 := ((hd.tape i).bounds (hV' i).2.1).2.2
                exact_mod_cast h1.trans (hV'.width hs i)
            _ = k * (s + 1) := by simp
        simp only [cleanBound, Fin.val_zero]
        omega
      · refine .rej hq ho (h.reject ho _ _ _) fun i => ?_
        have hc := code_eq_some_true.not.mpr ho
        have h1 := h.near i
        simp only [det, hc, ite_false, Action.apply_workTapePos, h.pos, h.pos', SignType.coe_zero]
        omega
    · exact .inl ⟨⟨s', rfl⟩, h, hn⟩
  · obtain ⟨t, ht, hne, h'⟩ := h.step (fun i => (hV i).2.1) (fun i => hV.width hs i)
      (.sim (some (e M.q₀)) none)
    refine .inr ⟨_, fun c'' => step_mach_iff ht hne, lo, hi, fun i => ⟨le_rfl, le_rfl⟩, hV, ?_⟩
    rcases h' with h' | ⟨r', hr, h'⟩
    · exact .acc hq ho h'
    · exact .clean r' hq ho h' (by omega)
  · exact .inr ⟨c, hstay h.halted, lo, hi, fun i => ⟨le_rfl, le_rfl⟩, hV, .acc hq ho h⟩
  · exact .inr ⟨c, hstay h.state, lo, hi, fun i => ⟨le_rfl, le_rfl⟩, hV, .rej hq ho h hp⟩

/-- The computation path of the given machine without steps corresponds to the start. -/
private theorem phase_init (M : MultiTapeNTM k Bool State) (e : State ≃ Q) (T W : ℕ) :
    ∃ q : M.ComputationPath x, q.last = M.initCfg x ∧ q.time = 0 ∧
      Visits q (fun _ => 0) (fun _ => 0) ∧
      Phase M e T W q (fun _ => 0) (fun _ => 0) 0 ((mach M e).initCfg x) := by
  refine ⟨⟨RelSeries.singleton _ (M.initCfg x), rfl⟩, rfl, rfl, fun i => ⟨le_rfl, le_rfl, ?_⟩,
    .init rfl rfl (Nat.zero_le _) fun σ τ => simInv_init M e σ τ⟩
  intro z hz
  obtain rfl : z = 0 := by simpa using hz
  exact (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mpr ⟨_, RelSeries.head_mem _, rfl⟩

/-- Every computation path of the modified machine corresponds to one of the given machine. -/
private theorem exists_phase {M : MultiTapeNTM k Bool State} {e : State ≃ Q} {T s : ℕ}
    (hT : ∀ q : M.ComputationPath x, T ≤ q.time → q.last.Halted)
    (hs : ∀ q : M.ComputationPath x, q.space ≤ s) (p : (mach M e).RunPath x)
    (hp : p.head = (mach M e).initCfg x) :
    ∃ (q : M.ComputationPath x) (lo hi : Fin k → ℤ), Visits q lo hi ∧
      (∀ c ∈ p, Near lo hi c) ∧ Phase M e T (s + 1) q lo hi p.length p.last := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    obtain rfl : c = _ := hp
    obtain ⟨q, -, -, hV, h⟩ := phase_init (x := x) M e T (s + 1)
    refine ⟨q, _, _, hV, fun c hc => ?_, h⟩
    obtain ⟨i, rfl⟩ := hc
    exact h.near hV
  | snoc p c hc ih =>
    obtain ⟨q, lo, hi, hV, hnear, h⟩ := ih (by simpa using hp)
    have hmono : ∀ {lo' hi' : Fin k → ℤ}, (∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i) →
        ∀ c ∈ p, Near lo' hi' c := fun hle c hc i => by
      have := hnear c hc i
      have := hle i
      omega
    suffices hsuff : ∃ (q : M.ComputationPath x) (lo' hi' : Fin k → ℤ),
        (∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i) ∧ Visits q lo' hi' ∧
          Phase M e T (s + 1) q lo' hi' (p.length + 1) c by
      obtain ⟨q', lo', hi', hle, hV', h'⟩ := hsuff
      refine ⟨q', lo', hi', hV', fun c' hc' => ?_, by simpa using h'⟩
      rcases RelSeries.mem_snoc.mp hc' with hc' | rfl
      · exact hmono hle c' hc'
      · exact h'.near hV'
    rcases h.next (hs q) hV with ⟨⟨s', hs'⟩, h, hn⟩ | ⟨c', hc', lo', hi', hle, hV', h'⟩
    · have hstate : p.last.state = some (.sim (some (e s')) (code q.last.output)) := by
        rw [h.state, hs']
        rfl
      have hstep : (mach M e).Step p.last c := hc
      rw [MultiTapeNTM.Step, hstate] at hstep
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hstep
      rw [h.inputSymbol, h.workTapeSymbols, e.symm_apply_apply] at ha
      obtain ⟨q', lo', hi', -, hle, hV', h', ht, ht'⟩ := h.extend hT hV hs' ha
      exact ⟨q', lo', hi', hle, hV', .sim h' (by omega) ht'⟩
    · obtain rfl := (hc' c).mp hc
      exact ⟨q, lo', hi', hle, hV', h'⟩

/-- Every computation of the given machine up to its halting step is simulated. -/
private theorem exists_sim {M : MultiTapeNTM k Bool State} (e : State ≃ Q) {T : ℕ}
    (hT : ∀ q : M.ComputationPath x, T ≤ q.time → q.last.Halted)
    (r : RelSeries (M.runningStepRel x)) (hr : r.head = M.initCfg x) :
    ∃ (p : (mach M e).ComputationPath x) (q : M.ComputationPath x) (lo hi : Fin k → ℤ),
      q.last = r.last ∧ Visits q lo hi ∧ SimInv e q.last lo hi p.last ∧ p.time ≤ q.time + 1 ∧
        q.time ≤ T := by
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    obtain rfl : c = _ := hr
    obtain ⟨q, hq, ht, hV, h⟩ := phase_init (x := x) M e T 0
    obtain ⟨p, hp, hpt⟩ : ∃ p : (mach M e).ComputationPath x,
        p.last = (mach M e).initCfg x ∧ p.time = 0 := ⟨⟨RelSeries.singleton _ _, rfl⟩, rfl, rfl⟩
    have hstep := (step_mach_iff (M := M) (e := e) (c := p.last) (s := .init) (by rw [hp]; rfl)
      (by simp)).mpr rfl
    refine ⟨extend p _ hstep, q, _, _, hq, hV, ?_, by rw [extend_time, hpt, ht], by omega⟩
    rw [extend_last, hq, hp]
    exact simInv_init M e _ _
  | snoc r c hc ih =>
    obtain ⟨p, q, lo, hi, hq, hV, h, hn, ht⟩ := ih (by simpa using hr)
    obtain ⟨hrun, hstep⟩ := hc
    rw [← hq] at hrun hstep
    obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp hrun
    rw [MultiTapeNTM.Step, hs'] at hstep
    obtain ⟨a, ha, rfl⟩ := hstep
    obtain ⟨q', lo', hi', hq', -, hV', h', ht1, ht2⟩ := h.extend hT hV hs' ha
    have hstate : p.last.state = some (.sim (some (e s')) (code q.last.output)) := by
      rw [h.state, hs']
      rfl
    have hstep : (mach M e).Step p.last
        ((simAct e (code q.last.output) p.last.workTapeSymbols a).apply p.last) := by
      rw [MultiTapeNTM.Step, hstate]
      refine ⟨_, ⟨a, ?_, rfl⟩, rfl⟩
      rwa [h.inputSymbol, h.workTapeSymbols, e.symm_apply_apply]
    refine ⟨extend p _ hstep, q', lo', hi', by rw [hq', RelSeries.last_snoc], hV', ?_, ?_, ht2⟩
    · rwa [extend_last]
    · rw [extend_time]
      omega

/-- Once the given machine has halted, the modified machine halts as well. -/
private theorem exists_halted {M : MultiTapeNTM k Bool State} {e : State ≃ Q} {T s : ℕ}
    {q : M.ComputationPath x} (hs : q.space ≤ s) (hq : q.last.Halted) (f : ℕ)
    (p : (mach M e).ComputationPath x) (lo hi : Fin k → ℤ) (hV : Visits q lo hi)
    (h : Phase M e T (s + 1) q lo hi p.time p.last)
    (hf : T + 2 + cleanBound k (s + 1) x.length ≤ p.time + f) :
    ∃ (p : (mach M e).ComputationPath x) (lo hi : Fin k → ℤ),
      Phase M e T (s + 1) q lo hi p.time p.last ∧ p.last.Halted := by
  induction f generalizing p lo hi with
  | zero => exact ⟨p, lo, hi, h, h.halted_of_le hf⟩
  | succ f ih =>
    rcases h.next hs hV with ⟨⟨s', hs'⟩, -, -⟩ | ⟨c', hc', lo', hi', -, hV', h'⟩
    · simp [Cfg.Halted, hs'] at hq
    · have hstep := (hc' c').mpr rfl
      exact ih (extend p c' hstep) lo' hi' hV' (by rwa [extend_last]) (by rw [extend_time]; omega)

/-! ### The theorem -/

/-- What the modified machine does on one input. -/
private theorem mach_spec {M : MultiTapeNTM k Bool State} (e : State ≃ Q) {T s : ℕ}
    (hT : ∀ q : M.ComputationPath x, T ≤ q.time → q.last.Halted)
    (hs : ∀ q : M.ComputationPath x, q.space ≤ s) :
    (∀ p : (mach M e).ComputationPath x,
      (T + 2 + cleanBound k (s + 1) x.length ≤ p.time → p.last.Halted) ∧
      p.space ≤ 2 * s + 4 * k ∧
      (p.last.Halted ∧ p.last.output = [true] ↔
        p.last.core = acceptConfiguration (k + k) Bool (St Q) x.length)) ∧
    ((∃ q : M.ComputationPath x, q.last.Halted ∧ q.last.output = [true]) ↔
      ∃ p : (mach M e).ComputationPath x, p.last.Halted ∧ p.last.output = [true]) := by
  refine ⟨fun p => ?_, ?_, ?_⟩
  · obtain ⟨q, lo, hi, hV, hnear, h⟩ := exists_phase hT hs p.toRunPath p.head_eq
    refine ⟨h.halted_of_le, ?_, ?_⟩
    · -- the heads stay in the intervals extended by one cell on both sides
      let w : Fin (k + k) → Finset ℤ := Fin.addCases (fun i => Finset.Icc (lo i - 1) (hi i + 1))
        fun i => Finset.Icc (lo i - 1) (hi i + 1)
      have hw : ∀ c ∈ p.toRunPath, ∀ i, c.workTapePos i ∈ w i := fun c hc i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [w, Fin.addCases_left, Finset.mem_Icc]
          exact (hnear c hc i).1
        · simp only [w, Fin.addCases_right, Finset.mem_Icc]
          exact (hnear c hc i).2
      have hcard : ∀ i, (Finset.Icc (lo i - 1) (hi i + 1)).card =
          (Finset.Icc (lo i) (hi i)).card + 2 := fun i => by
        have := hV i
        simp only [Int.card_Icc]
        omega
      calc p.space ≤ ∑ i, (w i).card := MultiTapeNTM.RunPath.space_le_sum_card _ hw
        _ = 2 * ∑ i, (Finset.Icc (lo i) (hi i)).card + 4 * k := by
            simp only [Fin.sum_univ_add, w, Fin.addCases_left, Fin.addCases_right, hcard,
              Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
            ring
        _ ≤ 2 * s + 4 * k := by
            have := hV.sum_card_le.trans (hs q)
            omega
    · constructor
      · rintro ⟨h1, h2⟩
        rcases (h.of_halted h1).2 with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact h'.core
        · simp [h'.output] at h2
      · intro h1
        have hhalt : p.last.Halted := congrArg (fun C => C.2.state) h1
        rcases (h.of_halted hhalt).2 with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact ⟨hhalt, h'.output⟩
        · exact absurd (congrArg Prod.fst h1) h'.inputPos
  · rintro ⟨q₀, hq, ho⟩
    obtain ⟨r, hr, hrl, -, -⟩ := MultiTapeNTM.RunPath.exists_running q₀.toRunPath hq
    obtain ⟨p, q, lo, hi, hql, hV, h, hn, ht⟩ := exists_sim e hT r (hr.trans q₀.head_eq)
    have hlast : q.last = q₀.last := hql.trans hrl
    rw [← hlast] at hq ho
    obtain ⟨p', lo', hi', h', hp'⟩ :=
      exists_halted (hs q) hq _ p lo hi hV (.sim h hn ht) (Nat.le_add_left _ _)
    rcases (h'.of_halted hp').2 with ⟨-, h''⟩ | ⟨h'', -⟩
    · exact ⟨p', hp', h''.output⟩
    · exact absurd ho h''
  · rintro ⟨p, hp, ho⟩
    obtain ⟨q, lo, hi, -, -, h⟩ := exists_phase hT hs p.toRunPath p.head_eq
    obtain ⟨hq, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := h.of_halted hp
    · exact ⟨q, hq, h1⟩
    · simp [h1.output] at ho

/-- A computation in space `B` up to its halting step gives a directed path in the configuration
graph for the space bound `B`. -/
private theorem reflTransGen_of_running {l : ℕ} {S : Type*} {N : MultiTapeNTM l Bool S}
    {B : ℕ → ℕ} (hB : ∀ p : N.ComputationPath x, p.space ≤ B x.length)
    (r : RelSeries (N.runningStepRel x)) (hr : r.head = N.initCfg x) :
    ∃ p : N.ComputationPath x, p.last = r.last ∧
      ∃ C₀ C₁ : Vertex l Bool S x.length (B x.length), C₀.1 = startConfiguration N x ∧
        C₁.1 = r.last.core ∧ Relation.ReflTransGen (configGraph N B x).Adj C₀ C₁ := by
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    obtain rfl : c = _ := hr
    let p : N.ComputationPath x := ⟨RelSeries.singleton _ (N.initCfg x), rfl⟩
    let C : Vertex l Bool S x.length (B x.length) :=
      ⟨p.last.core, (usesAtMost_core_last p).mono (hB p)⟩
    exact ⟨p, rfl, C, C, rfl, rfl, .refl⟩
  | snoc r c hc ih =>
    obtain ⟨p, hp, C₀, C₁, h0, h1, h⟩ := ih (by simpa using hr)
    have hstep : N.Step p.last c := hp ▸ hc.2
    have huses := (usesAtMost_core_last (extend p c hstep)).mono (hB _)
    rw [extend_last] at huses
    refine ⟨extend p c hstep, by rw [extend_last, RelSeries.last_snoc], C₀, ⟨c.core, huses⟩, h0,
      by rw [RelSeries.last_snoc], h.tail ⟨r.last, c, h1.symm, rfl, hc⟩⟩

open Cslib.Complexity.Classes

set_option linter.unusedVariables false in
/-- **A single accepting configuration.** Let $M$ be a nondeterministic multi-tape Turing machine
over the boolean alphabet with finitely many states, and let $t, S : \mathbb{N} \to \mathbb{N}$ and
a set $L$ of bitstrings be such that:

* $M$ decides $L$ in time $t$ and in space $S$: for every input $x$, every computation path of $M$
  on $x$ with at least $t(|x|)$ steps ends in a halted configuration, every computation path of $M$
  on $x$ visits at most $S(|x|)$ work-tape cells in total, and $x \in L$ if and only if some
  computation path of $M$ on $x$ ends in a halted configuration with output $[\mathrm{true}]$;
* $S(n) \ge \log_2 n$ for every $n \ge 1$, that is, $\lceil \log_2 n \rceil \le S(n)$ since $S(n)$
  is a natural number; there is no condition at $n = 0$.

Then there are a nondeterministic multi-tape Turing machine $M'$ over the boolean alphabet with
finitely many states, $t' : \mathbb{N} \to \mathbb{N}$ and $c \in \mathbb{N}$ such that:

* if the transition relation of $M$ relates every state and tuple of read symbols to exactly one
  action, so does that of $M'$;
* $M'$ decides $L$ in time $t'$ and in space $n \mapsto c S(n) + c$, in the sense above;
* for every input $x$, a computation path of $M'$ on $x$ ends in a halted configuration with output
  $[\mathrm{true}]$ if and only if its last configuration, without the output tape, is the
  accepting configuration $C_{\mathrm{accept}}$: the halting state, the input head on position $0$,
  every work tape blank and every work head on cell $0$;
* for every input $x$, $x \in L$ if and only if the configuration graph $G_{M',x}$ of $M'$ for the
  space bound $n \mapsto c S(n) + c$ has vertices $C_0$ and $C_1$, where $C_0$ is the start
  configuration $C^x_{\mathrm{start}}$ of $M'$ and $C_1$ is $C_{\mathrm{accept}}$, and a directed
  path from $C_0$ to $C_1$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 modifies $M$ only to erase its work tapes before halting, and takes as vertices the
configurations reachable from $C^x_{\mathrm{start}}$. The source does not prove that the modified
machine can also move its heads to their leftmost cells, that it is deterministic when $M$ is, that
it decides $L$ in time $t'$ and in space $c S(n) + c$, or the statement for the configuration graph
whose vertices are all the configurations that use at most $c S(n) + c$ work-tape cells. -/
public theorem exists_single_acceptConfiguration
    {k : ℕ} {State : Type*} [Finite State] (M : Turing.MultiTapeNTM k Bool State)
    (t S : ℕ → ℕ) (L : Set (List Bool)) (ht : NTMDecidesInTime M t L)
    (hS : NTMDecidesInSpace M S L) (hlog : ∀ n, Nat.clog 2 n ≤ S n) :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State') (M' : Turing.MultiTapeNTM k' Bool State')
      (t' : ℕ → ℕ) (c : ℕ),
      (M.IsDeterministic → M'.IsDeterministic) ∧ NTMDecidesInTime M' t' L ∧
      NTMDecidesInSpace M' (fun n => c * S n + c) L ∧
      (∀ (x : List Bool) (p : M'.ComputationPath x),
        p.last.Halted ∧ p.last.output = [true] ↔
          p.last.core = acceptConfiguration k' Bool State' x.length) ∧
      ∀ x : List Bool, x ∈ L ↔
        ∃ C₀ C₁ : Vertex k' Bool State' x.length (c * S x.length + c),
          C₀.1 = startConfiguration M' x ∧ C₁.1 = acceptConfiguration k' Bool State' x.length ∧
          Relation.ReflTransGen (configGraph M' (fun n => c * S n + c) x).Adj C₀ C₁ := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin State
  have hspec := fun x => mach_spec e (x := x) (ht.1 x) (hS.1 x)
  -- the constant `4 * k + 2` bounds the space, and `B` is the new space bound
  let B : ℕ → ℕ := fun n => (4 * k + 2) * S n + (4 * k + 2)
  have hB : ∀ (x : List Bool) (p : (mach M e).ComputationPath x), p.space ≤ B x.length := by
    intro x p
    refine ((hspec x).1 p).2.1.trans ?_
    simp only [B, Nat.add_mul]
    have := Nat.zero_le (4 * k * S x.length)
    omega
  have hdec : NTMDecides (mach M e) L := fun x => (ht.2 x).trans (hspec x).2
  refine ⟨k + k, St (Fin m), finite_St _, mach M e,
    fun n => t n + 2 + cleanBound k (S n + 1) n, 4 * k + 2, mach_isDeterministic e,
    ⟨fun x p => ((hspec x).1 p).1, hdec⟩, ⟨hB, hdec⟩, fun x p => ((hspec x).1 p).2.2, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := (hdec x).mp hx
    obtain ⟨r, hr, hrl, -, -⟩ := MultiTapeNTM.RunPath.exists_running p.toRunPath hp.1
    obtain ⟨-, -, C₀, C₁, h0, h1, h⟩ :=
      reflTransGen_of_running (B := B) (hB x) r (hr.trans p.head_eq)
    exact ⟨C₀, C₁, h0, h1.trans ((congrArg Cfg.core hrl).trans (((hspec x).1 p).2.2.mp hp)), h⟩
  · rintro ⟨C₀, C₁, h0, h1, h⟩
    obtain ⟨p, hp⟩ := exists_computationPath_of_reflTransGen h0 h
    exact (hdec x).mpr ⟨p, ((hspec x).1 p).2.2.mpr (hp.trans h1)⟩

end Cslib.Complexity.ConfigurationGraph
