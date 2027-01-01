/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTapeBoundedRun
public import Mathlib.Data.Nat.Size
public import MathlibExt.Data.BitEncoding
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import Mathlib.Data.Fin.Tuple.Basic
import MathlibExt.Data.Nat.BitEncodingLaws

/-!
# Simulations by random-tape machines

Three machines that simulate a given random-tape machine step by step.

## Main definitions

- `RandomTapeTM.firstBits`: the first `n` bits of an optional word, or `0^n` when it has fewer.
- `RandomTapeTM.clockedInput`: the input `1^n 0 1^t 0 x`.

## Main results

- `RandomTapeTM.exists_clocked`: for every random-tape machine there is one that, on the input
  `1^n 0 1^t 0 x`, prints the first `n` bits of what the given machine prints within `t` steps on
  `x`, in at most `4 (n + t) + 8` steps.
- `RandomTapeTM.exists_expanded`: for every random-tape machine that reads `1^n 0 y` there is one
  that reads a word of logarithmic length in place of `1^n` and prints every word that the given
  machine prints, with a quadratic loss of time.
- `RandomTapeTM.exists_sampler`: for every random-tape machine there is one that, on the input
  `1^n 0 1^t 0 y`, draws from its own random bits a number `k` with `m` binary digits, where `m` is
  the number of binary digits of `n`, a program `p` of `k` bits and a random word `w` of `t` bits,
  and prints the first `n` bits of what the given machine prints within `t` steps on `1^k 0 p y`
  with `w` on its random tape, in a number of steps polynomial in `n` and `t`.

The simulating machines copy the numbers in their input to work tapes, and then run the given
machine on its own tapes. A work tape whose head moves with the input head marks the end of the
part of the input that the given machine sees.
-/

@[expose] public section

open _root_.Turing

namespace Cslib.Turing.RandomTapeTM

variable {k s : ℕ}

private theorem stepWith_some {j : ℕ} {S : Type*} {x : List Bool}
    {tr : S → Option Bool → (Fin j → Option Bool) → Action j Bool S} {c : Cfg j Bool S x} {q : S}
    (h : c.state = some q) :
    MultiTapeTM.stepWith tr c = (tr q c.inputSymbol c.workTapeSymbols).apply c := by
  simp [MultiTapeTM.stepWith, h]

/-- The output has at most one letter per step. -/
private theorem length_output_run_le (M : RandomTapeTM k s) (x : List Bool) (r : ℤ → Bool)
    (t : ℕ) : (M.run x r t).output.length ≤ t := by
  induction t with
  | zero => simp [run, loadTape]
  | succ t ih =>
    rw [run_succ]
    cases hq : (M.run x r t).state with
    | none =>
      simp only [MultiTapeTM.stepWith, hq]
      omega
    | some q =>
      rw [stepWith_some hq]
      generalize M.transition q _ _ = a
      have : a.output.toList.length ≤ 1 := by cases a.output <;> simp
      simp only [Action.apply, List.length_append]
      omega

/-! ### Machines with four further tapes

Both constructions below add four work tapes to a machine and simulate it on its own tapes. -/

section FourTapes

variable {S : ℕ} {X : List Bool}

/-- A tape that stays as it is. -/
private abbrev stay : Option (Option Bool) × SignType := (none, 0)

/-- An action: `u` on the tapes of the simulated machine, `a` on the four further tapes. -/
private def act (d : SignType) (u : Fin (k + 1) → Option (Option Bool) × SignType)
    (a : Fin 4 → Option (Option Bool) × SignType) (o : Option Bool) (q : Option (Fin S)) :
    Action (k + 1 + 4) Bool (Fin S) :=
  ⟨d, Fin.append u a, o, q⟩

/-- The machine with four further tapes whose table reads the two groups of tapes separately. -/
private def withFour (q₀ : Fin S)
    (tr : Fin S → Option Bool → (Fin (k + 1) → Option Bool) → (Fin 4 → Option Bool) →
      Action (k + 1 + 4) Bool (Fin S))
    (h : ∀ q a u v, ((tr q a u v).workTapes (Fin.castAdd 4 0)).1 = none) :
    RandomTapeTM (k + 4) S where
  start := q₀
  transition q a v := tr q a (fun j ↦ v (Fin.castAdd 4 j)) fun i ↦ v (Fin.natAdd (k + 1) i)
  readOnly _ _ _ := h _ _ _ _

private theorem act_readOnly {d : SignType} {u : Fin (k + 1) → Option (Option Bool) × SignType}
    {a : Fin 4 → Option (Option Bool) × SignType} {o : Option Bool} {q : Option (Fin S)}
    (hu : (u 0).1 = none) : ((act d u a o q).workTapes (Fin.castAdd 4 0)).1 = none := by
  simpa [act] using hu

/-- The position `i` of the input head, or the last one. -/
private def headAt (X : List Bool) (i : ℕ) : Fin (X.length + 2) := ⟨min i (X.length + 1), by omega⟩

private theorem move_headAt (i : ℕ) : moveInputPos (headAt X i) 1 = headAt X (i + 1) := by
  apply Fin.ext
  have h := val_moveInputPos_eq (headAt X i) 1
  simp only [headAt, SignType.coe_one] at h ⊢
  omega

/-- The configuration with the tapes `T` of the simulated machine and the four further tapes `A`. -/
private def cfg (X : List Bool) (q : Option (Fin S)) (p : Fin (X.length + 2))
    (T : Fin (k + 1) → ℤ → Option Bool) (P : Fin (k + 1) → ℤ) (A : Fin 4 → ℤ → Option Bool)
    (Q : Fin 4 → ℤ) (o : List Bool) : Cfg (k + 1 + 4) Bool (Fin S) X :=
  ⟨q, p, Fin.append T A, Fin.append P Q, o⟩

variable {q q' : Option (Fin S)} {p p' : Fin (X.length + 2)}
  {T T' : Fin (k + 1) → ℤ → Option Bool} {P P' : Fin (k + 1) → ℤ} {A A' : Fin 4 → ℤ → Option Bool}
  {Q Q' : Fin 4 → ℤ} {o o' : List Bool}

private theorem inputSymbol_cfg {i : ℕ} :
    (cfg X q (headAt X (i + 1)) T P A Q o).inputSymbol = X[i]? := by
  by_cases h : i < X.length
  · rw [inputSymbolInner i (by simp [cfg, headAt]; omega) h, List.getElem?_eq_getElem h]
  · rw [inputSymbol_eq_none_of_boundary (Or.inr (by simp [cfg, headAt]; omega)),
      List.getElem?_eq_none (by omega)]

/-- A tape after the optional write `a` in the cell `z`. -/
private def writeTape (a : Option (Option Bool)) (S : ℤ → Option Bool) (z : ℤ) :
    ℤ → Option Bool :=
  match a with
  | none => S
  | some b => Function.update S z b

/-- An action on a configuration, tape by tape. -/
private theorem act_apply {d : SignType} {u : Fin (k + 1) → Option (Option Bool) × SignType}
    {a : Fin 4 → Option (Option Bool) × SignType} {e : Option Bool}
    (hp : moveInputPos p d = p') (hT : ∀ j, writeTape (u j).1 (T j) (P j) = T' j)
    (hP : ∀ j, P j + (u j).2 = P' j) (hA : ∀ j, writeTape (a j).1 (A j) (Q j) = A' j)
    (hQ : ∀ j, Q j + (a j).2 = Q' j) (ho : o ++ e.toList = o') :
    (act d u a e q').apply (cfg X q p T P A Q o) = cfg X q' p' T' P' A' Q' o' := by
  refine Cfg.ext rfl hp (funext fun j ↦ ?_) (funext fun j ↦ ?_) ho <;>
    induction j using Fin.addCases with
    | left j =>
      first
      | simp [act, cfg, ← hP]; done
      | cases h : (u j).1 <;> simp [act, cfg, ← hT, writeTape, h]
    | right j =>
      first
      | simp [act, cfg, ← hQ]; done
      | cases h : (a j).1 <;> simp [act, cfg, ← hA, writeTape, h]

private theorem forall_four {p : Fin 4 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) :
    ∀ j, p j := by
  intro j
  fin_cases j <;> assumption

private theorem step_cfg {q₀ q : Fin S}
    {tr : Fin S → Option Bool → (Fin (k + 1) → Option Bool) → (Fin 4 → Option Bool) →
      Action (k + 1 + 4) Bool (Fin S)}
    {h : ∀ q a u v, ((tr q a u v).workTapes (Fin.castAdd 4 0)).1 = none} :
    MultiTapeTM.stepWith (withFour q₀ tr h).transition (cfg X (some q) p T P A Q o) =
      (tr q (cfg X (some q) p T P A Q o).inputSymbol (fun j ↦ T j (P j)) fun i ↦ A i (Q i)).apply
        (cfg X (some q) p T P A Q o) := by
  rw [stepWith_some (q := q) rfl]
  simp only [withFour]
  congr 2 <;> funext i <;> simp [cfg, Cfg.workTapeSymbols]

private theorem eq_append {α : Type*} {m n : ℕ} {f : Fin (m + n) → α} {u : Fin m → α}
    {v : Fin n → α} (hu : ∀ j, f (Fin.castAdd n j) = u j) (hv : ∀ j, f (Fin.natAdd m j) = v j) :
    f = Fin.append u v := by
  funext j
  induction j using Fin.addCases with
  | left j => rw [hu, Fin.append_left]
  | right j => rw [hv, Fin.append_right]

/-- The start of a machine with four further tapes, in terms of the start of the machine `M`. -/
private theorem init_withFour (M : RandomTapeTM k s) {x : List Bool} (r : ℤ → Bool) {q₀ : Fin S}
    {tr : Fin S → Option Bool → (Fin (k + 1) → Option Bool) → (Fin 4 → Option Bool) →
      Action (k + 1 + 4) Bool (Fin S)}
    {h : ∀ q a u v, ((tr q a u v).workTapes (Fin.castAdd 4 0)).1 = none} :
    loadTape r (.init (withFour q₀ tr h).start X) =
      cfg X (some q₀) (headAt X 1) (M.run x r 0).workTapes (M.run x r 0).workTapePos
        (fun _ _ ↦ none) (fun _ ↦ 0) [] := by
  have hrun : M.run x r 0 = loadTape r (.init M.start x) := rfl
  rw [hrun]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · apply Fin.ext
    simp [loadTape, cfg, headAt]
  · refine eq_append (m := k + 1) (n := 4) (u := (loadTape r (.init M.start x)).workTapes)
      (v := fun _ _ ↦ none) (fun j ↦ ?_) fun j ↦ ?_
    · by_cases hj : j = 0
      · subst hj
        have e₁ : (loadTape r (.init (withFour q₀ tr h).start X)).workTapes
            (0 : Fin (k + 4 + 1)) = fun i ↦ some (r i) := by simp [loadTape]
        have e₂ : (loadTape r (.init M.start x)).workTapes (0 : Fin (k + 1)) =
            fun i ↦ some (r i) := by simp [loadTape]
        exact e₁.trans e₂.symm
      · have hj' : (Fin.castAdd 4 j : Fin (k + 1 + 4)) ≠ (0 : Fin (k + 4 + 1)) := fun h ↦
          hj (Fin.ext (by simpa using congrArg Fin.val h))
        have e₂ : (loadTape r (.init M.start x)).workTapes j = fun _ ↦ none :=
          Function.update_of_ne hj _ _
        exact (Function.update_of_ne hj' _ _).trans e₂.symm
    · have hj' : (Fin.natAdd (k + 1) j : Fin (k + 1 + 4)) ≠ (0 : Fin (k + 4 + 1)) := fun h ↦ by
        have := congrArg Fin.val h
        simp at this
      exact Function.update_of_ne hj' _ _
  · exact eq_append (m := k + 1) (n := 4) (fun _ ↦ rfl) fun _ ↦ rfl

end FourTapes

private theorem iterate_trans {α : Type*} {f : α → α} {a b : ℕ} {x y z : α} (h : f^[a] x = y)
    (h' : f^[b] y = z) : f^[a + b] x = z := by
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

private theorem one_step {α : Type*} {f : α → α} {x y : α} (h : f x = y) : f^[1] x = y := h

/-- The tape with `n` marks on the cells `0, …, n - 1`. -/
private abbrev marks (n : ℕ) : ℤ → Option Bool := tapeOfList (List.replicate n true)

private theorem marks_eq_none_iff {n : ℕ} {z : ℤ} : marks n z = none ↔ z < 0 ∨ (n : ℤ) ≤ z := by
  rw [marks, tapeOfList_eq_none_iff, List.length_replicate]

private theorem update_marks (n : ℕ) :
    Function.update (marks n) (n : ℤ) (some true) = marks (n + 1) := by
  rw [marks, marks, List.replicate_succ', tapeOfList_append_single, List.length_replicate]

private theorem neg_eq : SignType.neg = -1 := rfl

private theorem pos_eq : SignType.pos = 1 := rfl

private theorem zero_eq : SignType.zero = 0 := rfl

/-! ### Clocked simulation -/

/-- **The first bits of a printed word.** For a natural number $n$ and a binary word $z$ with
$|z| \ge n$, the first $n$ letters of $z$. When $z$ has fewer than $n$ letters, or when no word is
given, the value is the fixed word $0^n$.

Source: derived here. -/
def firstBits (n : ℕ) : Option (List Bool) → List Bool
  | some z => if n ≤ z.length then z.take n else List.replicate n false
  | none => List.replicate n false

/-- **Length of the first bits.** For every natural number $n$ and every binary word $z$, or none,
the first $n$ bits of $z$, filled up with zeros, form a word of length $n$.

Source: derived here. -/
@[simp]
theorem length_firstBits (n : ℕ) (z : Option (List Bool)) : (firstBits n z).length = n := by
  rcases z with _ | z
  · simp [firstBits]
  · by_cases h : n ≤ z.length <;> simp [firstBits, h]

/-- **The first bits of a word of the right length.** For every binary word $z$, the first $|z|$
bits of $z$ form $z$ itself.

Source: derived here. -/
theorem firstBits_length_self (z : List Bool) : firstBits z.length (some z) = z := by
  simp [firstBits]

/-- **The input of a clocked simulation.** For natural numbers $n$ and $t$ and a binary word $x$,
the word $1^n 0 1^t 0 x$.

Source: derived here. -/
def clockedInput (n t : ℕ) (x : List Bool) : List Bool :=
  List.replicate n true ++ false :: (List.replicate t true ++ false :: x)

/-- The write on the buffer tape that stands for the output `o`. -/
private def bufferAct (o : Option Bool) : Option (Option Bool) × SignType :=
  match o with
  | none => (none, 0)
  | some b => (some (some b), 1)

/-- One step of the simulated machine in the state `q`. The clock tape is `v 1`, the mark is `v 2`.
At the mark the simulated input head reads a blank and does not move left. -/
private def simulate (M : RandomTapeTM k s) (q : Fin s) (a : Option Bool)
    (u : Fin (k + 1) → Option Bool) (v : Fin 4 → Option Bool) :
    Action (k + 1 + 4) Bool (Fin (s + 9)) :=
  if v 1 = none then act 0 (fun _ ↦ stay) ![stay, stay, stay, stay] none (some (Fin.natAdd s 4))
  else
    let b := M.transition q (if v 2 = none then a else none) u
    let d := if v 2 ≠ none ∧ b.inputTape = -1 then 0 else b.inputTape
    act d b.workTapes
      ![stay, (none, -1), (none, if a = none ∧ d = 1 then 0 else d), bufferAct b.output] none
      (some (b.state.elim (Fin.natAdd s 2) (Fin.castAdd 9)))

/-- The control states: read `1^n`; read `1^t`; leave the end of the buffer; rewind the buffer;
print the `n` cells from the buffer head on; compare the length of the buffer with `n`; move the
head of the first tape back to the end of `1^n`, before printing the buffer or before printing
zeros; print `n` zeros. -/
private def control (M : RandomTapeTM k s) (q : Fin 9) (a : Option Bool) (v : Fin 4 → Option Bool) :
    Action (k + 1 + 4) Bool (Fin (s + 9)) :=
  match q with
  | 0 => if a = some true
      then act 1 (fun _ ↦ stay) ![(some (some true), 1), stay, stay, stay] none
        (some (Fin.natAdd s 0))
      else act 1 (fun _ ↦ stay) ![(none, -1), stay, stay, stay] none (some (Fin.natAdd s 1))
  | 1 => if a = some true
      then act 1 (fun _ ↦ stay) ![stay, (some (some true), 1), stay, stay] none
        (some (Fin.natAdd s 1))
      else act 1 (fun _ ↦ stay) ![stay, (none, -1), (some (some true), 1), stay] none
        (some (Fin.castAdd 9 M.start))
  | 2 => act 0 (fun _ ↦ stay) ![stay, stay, stay, (none, -1)] none (some (Fin.natAdd s 5))
  | 3 => if v 3 = none
      then act 0 (fun _ ↦ stay) ![stay, stay, stay, (none, 1)] none (some (Fin.natAdd s 4))
      else act 0 (fun _ ↦ stay) ![stay, stay, stay, (none, -1)] none (some (Fin.natAdd s 3))
  | 4 => if v 0 = none
      then act 0 (fun _ ↦ stay) ![stay, stay, stay, stay] none none
      else act 0 (fun _ ↦ stay) ![(none, -1), stay, stay, (none, 1)] (some ((v 3).getD false))
        (some (Fin.natAdd s 4))
  | 5 => if v 0 = none
      then act 0 (fun _ ↦ stay) ![(none, 1), stay, stay, stay] none (some (Fin.natAdd s 6))
      else if v 3 = none
      then act 0 (fun _ ↦ stay) ![stay, stay, stay, stay] none (some (Fin.natAdd s 7))
      else act 0 (fun _ ↦ stay) ![(none, -1), stay, stay, (none, -1)] none (some (Fin.natAdd s 5))
  | 6 => if v 0 = none
      then act 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay] none (some (Fin.natAdd s 3))
      else act 0 (fun _ ↦ stay) ![(none, 1), stay, stay, stay] none (some (Fin.natAdd s 6))
  | 7 => if v 0 = none
      then act 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay] none (some (Fin.natAdd s 8))
      else act 0 (fun _ ↦ stay) ![(none, 1), stay, stay, stay] none (some (Fin.natAdd s 7))
  | 8 => if v 0 = none
      then act 0 (fun _ ↦ stay) ![stay, stay, stay, stay] none none
      else act 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay] (some false) (some (Fin.natAdd s 8))

/-- The clocked version of `M`: it copies `1^n` and `1^t` to work tapes, runs `M` on the rest of the
input for at most `t` steps with the output going to a work tape, and prints the first `n` bits of
that output, or `0^n` when there are fewer or the clock runs out. -/
private def clocked (M : RandomTapeTM k s) : RandomTapeTM (k + 4) (s + 9) :=
  withFour (Fin.natAdd s 0)
    (fun q a u v ↦ Fin.addCases (motive := fun _ ↦ Action (k + 1 + 4) Bool (Fin (s + 9)))
      (fun q ↦ simulate M q a u v) (fun q ↦ control M q a v) q)
    fun q a u v ↦ by
      induction q using Fin.addCases with
      | left q =>
        simp only [Fin.addCases_left, simulate]
        split
        · exact act_readOnly rfl
        · exact act_readOnly (M.readOnly ..)
      | right q =>
        simp only [Fin.addCases_right]
        fin_cases q <;> simp only [control] <;> (try split_ifs) <;> exact act_readOnly rfl

section Correctness

variable {M : RandomTapeTM k s} {X : List Bool}

/-- The tape with one mark, on the cell `0`. -/
private def flag : ℤ → Option Bool := Function.update (fun _ ↦ none) 0 (some true)

private theorem flag_eq_none_iff {z : ℤ} : flag z = none ↔ z ≠ 0 := by
  by_cases h : z = 0 <;> simp [flag, h]

private theorem step_control {q : Fin 9} {p : Fin (X.length + 2)}
    {T : Fin (k + 1) → ℤ → Option Bool} {P : Fin (k + 1) → ℤ} {A : Fin 4 → ℤ → Option Bool}
    {Q : Fin 4 → ℤ} {o : List Bool} :
    MultiTapeTM.stepWith (clocked M).transition (cfg X (some (Fin.natAdd s q)) p T P A Q o) =
      (control M q (cfg (k := k) X (some (Fin.natAdd s q)) p T P A Q o).inputSymbol
        fun i ↦ A i (Q i)).apply (cfg X (some (Fin.natAdd s q)) p T P A Q o) :=
  step_cfg.trans (by simp only [Fin.addCases_right])

private theorem step_simulate {q : Fin s} {p : Fin (X.length + 2)}
    {T : Fin (k + 1) → ℤ → Option Bool} {P : Fin (k + 1) → ℤ} {A : Fin 4 → ℤ → Option Bool}
    {Q : Fin 4 → ℤ} {o : List Bool} :
    MultiTapeTM.stepWith (clocked M).transition (cfg X (some (Fin.castAdd 9 q)) p T P A Q o) =
      (simulate M q (cfg (k := k) X (some (Fin.castAdd 9 q)) p T P A Q o).inputSymbol
        (fun j ↦ T j (P j)) fun i ↦ A i (Q i)).apply
          (cfg X (some (Fin.castAdd 9 q)) p T P A Q o) :=
  step_cfg.trans (by simp only [Fin.addCases_left])

variable {T : Fin (k + 1) → ℤ → Option Bool} {P : Fin (k + 1) → ℤ}

/-- Reading `1^n`. -/
private theorem run_readLength {n i : ℕ} (hX : ∀ j < n, X[j]? = some true) (hi : i ≤ n) :
    (MultiTapeTM.stepWith (clocked M).transition)^[i]
        (cfg X (some (Fin.natAdd s 0)) (headAt X 1) T P ![marks 0, marks 0, marks 0, marks 0]
          ![0, 0, 0, 0] []) =
      cfg X (some (Fin.natAdd s 0)) (headAt X (i + 1)) T P ![marks i, marks 0, marks 0, marks 0]
        ![i, 0, 0, 0] [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_control, inputSymbol_cfg, hX i (by omega)]
    exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four (update_marks i) rfl rfl rfl) (forall_four (by simp) rfl rfl rfl) rfl

/-- The end of `1^n`. -/
private theorem step_readLength {n : ℕ} (hX : X[n]? = some false) :
    MultiTapeTM.stepWith (clocked M).transition
        (cfg X (some (Fin.natAdd s 0)) (headAt X (n + 1)) T P ![marks n, marks 0, marks 0, marks 0]
          ![n, 0, 0, 0] []) =
      cfg X (some (Fin.natAdd s 1)) (headAt X (n + 1 + 1)) T P
        ![marks n, marks 0, marks 0, marks 0] ![(n : ℤ) - 1, 0, 0, 0] [] := by
  rw [step_control, inputSymbol_cfg, hX]
  exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four rfl rfl rfl rfl) (forall_four (by simp [sub_eq_add_neg]) rfl rfl rfl) rfl

/-- Reading `1^t`. -/
private theorem run_readClock {n t i : ℕ} (hX : ∀ j < t, X[n + 1 + j]? = some true) (hi : i ≤ t) :
    (MultiTapeTM.stepWith (clocked M).transition)^[i]
        (cfg X (some (Fin.natAdd s 1)) (headAt X (n + 1 + 1)) T P
          ![marks n, marks 0, marks 0, marks 0] ![(n : ℤ) - 1, 0, 0, 0] []) =
      cfg X (some (Fin.natAdd s 1)) (headAt X (n + 1 + i + 1)) T P
        ![marks n, marks i, marks 0, marks 0] ![(n : ℤ) - 1, i, 0, 0] [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_control, inputSymbol_cfg, hX i (by omega)]
    exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl (update_marks i) rfl rfl) (forall_four (by simp) (by simp) rfl rfl) rfl

/-- The end of `1^t`: the left end of the simulated input is marked, and the simulation starts. -/
private theorem step_readClock {n t : ℕ} (hX : X[n + 1 + t]? = some false) :
    MultiTapeTM.stepWith (clocked M).transition
        (cfg X (some (Fin.natAdd s 1)) (headAt X (n + 1 + t + 1)) T P
          ![marks n, marks t, marks 0, marks 0] ![(n : ℤ) - 1, t, 0, 0] []) =
      cfg X (some (Fin.castAdd 9 M.start)) (headAt X (n + 1 + t + 1 + 1)) T P
        ![marks n, marks t, flag, marks 0] ![(n : ℤ) - 1, (t : ℤ) - 1, 1, 0] [] := by
  rw [step_control, inputSymbol_cfg, hX]
  refine act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four rfl rfl ?_ rfl)
    (forall_four (by simp) (by simp [sub_eq_add_neg]) (by simp) rfl) rfl
  simp [writeTape, flag, marks]

/-! The simulation. -/

/-- The clocked machine after `i` simulated steps, when the simulated machine is in the
configuration `c`. The input of the simulated machine starts at the position `m + 1`. -/
private def simCfg (X : List Bool) (m n t i : ℕ) {x : List Bool} (c : Cfg (k + 1) Bool (Fin s) x) :
    Cfg (k + 1 + 4) Bool (Fin (s + 9)) X :=
  cfg X (some (c.state.elim (Fin.natAdd s 2) (Fin.castAdd 9))) (headAt X (m + c.inputPos.val))
    c.workTapes c.workTapePos ![marks n, marks t, flag, tapeOfList c.output]
    ![(n : ℤ) - 1, (t : ℤ) - 1 - i, c.inputPos.val, c.output.length] []

/-- The move of the simulated input head, which stays on the mark at the left end. -/
private theorem move_simulated {m N : ℕ} (hm : X.length = m + N) (p : Fin (N + 2)) (d : SignType) :
    moveInputPos (headAt X (m + p.val)) (if p.val = 0 ∧ d = -1 then 0 else d) =
      headAt X (m + (moveInputPos p d).val) := by
  have hp := p.isLt
  have h1 := val_moveInputPos_eq p d
  have h2 := val_moveInputPos_eq (headAt X (m + p.val)) (if p.val = 0 ∧ d = -1 then 0 else d)
  apply Fin.ext
  simp only [headAt] at h2 ⊢
  cases d <;> simp only [neg_eq, pos_eq, zero_eq, SignType.coe_neg_one, SignType.coe_one,
    SignType.coe_zero] at h1 h2 ⊢
  · simp only [reduceCtorEq, and_false, ite_false, SignType.coe_zero] at h2 ⊢
    omega
  · by_cases h0 : p.val = 0
    · simp only [h0, and_self, ite_true, SignType.coe_zero] at h2 ⊢
      omega
    · simp only [h0, false_and, ite_false, SignType.coe_neg_one] at h2 ⊢
      omega
  · simp only [reduceCtorEq, and_false, ite_false, SignType.coe_one] at h2 ⊢
    omega

/-- The mark tape moves with the simulated input head, which stays on the blank at the right end. -/
private theorem move_mark {N : ℕ} (p : Fin (N + 2)) (d : SignType) :
    (p.val : ℤ) + ((if p.val = N + 1 ∧ (if p.val = 0 ∧ d = -1 then 0 else d) = 1 then 0
      else (if p.val = 0 ∧ d = -1 then 0 else d) : SignType) : ℤ) =
      ((moveInputPos p d).val : ℤ) := by
  have hp := p.isLt
  rw [val_moveInputPos_eq]
  cases d <;> simp only [neg_eq, pos_eq, zero_eq]
  · simp
    omega
  · by_cases h0 : p.val = 0
    · simp [h0]
      omega
    · simp [h0]
      omega
  · by_cases h1 : p.val = N + 1
    · simp [h1]
    · simp [h1]
      omega

private theorem simulate_eq {q : Fin s} {a a' : Option Bool} {u : Fin (k + 1) → Option Bool}
    {v : Fin 4 → Option Bool} {d : SignType} (h1 : v 1 ≠ none)
    (h2 : a' = if v 2 = none then a else none) (hd : d = if v 2 ≠ none ∧
      (M.transition q a' u).inputTape = -1 then 0 else (M.transition q a' u).inputTape) :
    simulate M q a u v = act d (M.transition q a' u).workTapes
      ![stay, (none, -1), (none, if a = none ∧ d = 1 then 0 else d),
        bufferAct (M.transition q a' u).output] none
      (some ((M.transition q a' u).state.elim (Fin.natAdd s 2) (Fin.castAdd 9))) := by
  subst hd h2
  rw [simulate, ite_eq_right h1]

private theorem step_simCfg {m n t i : ℕ} {x : List Bool} {c : Cfg (k + 1) Bool (Fin s) x}
    (hm : X.length = m + x.length) (hm0 : 0 < m) (hX : ∀ j, X[m + j]? = x[j]?) (hi : i < t)
    {q : Fin s} (hq : c.state = some q) :
    MultiTapeTM.stepWith (clocked M).transition (simCfg X m n t i c) =
      simCfg X m n t (i + 1) (MultiTapeTM.stepWith M.transition c) := by
  have hlt := c.inputPos.isLt
  rw [stepWith_some hq, simCfg, hq]
  change MultiTapeTM.stepWith (clocked M).transition (cfg X (some (Fin.castAdd 9 q)) _ _ _ _ _ _) =
    _
  rw [step_simulate]
  have hclock : marks t ((t : ℤ) - 1 - i) ≠ none := by
    rw [Ne, marks_eq_none_iff]
    omega
  have hin : (cfg X (some (Fin.castAdd 9 q)) (headAt X (m + c.inputPos.val)) c.workTapes
      c.workTapePos ![marks n, marks t, flag, tapeOfList c.output]
      ![(n : ℤ) - 1, (t : ℤ) - 1 - i, c.inputPos.val, c.output.length] []).inputSymbol =
        X[m + c.inputPos.val - 1]? := by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show m + 1 + c.inputPos.val = m + c.inputPos.val + 1 by omega, inputSymbol_cfg]
    simp
  have hsym : c.inputSymbol = if flag c.inputPos.val = none then X[m + c.inputPos.val - 1]?
      else none := by
    by_cases h0 : c.inputPos.val = 0
    · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), ite_eq_right (by simp [flag, h0])]
    · rw [ite_eq_left (by simp [flag, h0])]
      rw [show m + c.inputPos.val - 1 = m + (c.inputPos.val - 1) by omega, hX]
      by_cases h1 : c.inputPos.val = x.length + 1
      · rw [inputSymbol_eq_none_of_boundary (Or.inr h1), List.getElem?_eq_none (by omega)]
      · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega),
          List.getElem?_eq_getElem (by omega)]
  have hread : (fun j ↦ c.workTapes j (c.workTapePos j)) = c.workTapeSymbols := rfl
  rw [hin, hread, simulate_eq (v := fun l ↦ (![marks n, marks t, flag, tapeOfList c.output] :
    Fin 4 → ℤ → Option Bool) l ((![(n : ℤ) - 1, (t : ℤ) - 1 - i, c.inputPos.val, c.output.length] :
      Fin 4 → ℤ) l)) hclock hsym rfl]
  generalize M.transition q c.inputSymbol c.workTapeSymbols = b
  have hnone : X[m + c.inputPos.val - 1]? = none ↔ c.inputPos.val = x.length + 1 := by
    rw [List.getElem?_eq_none_iff]
    omega
  have hflag : (![marks n, marks t, flag, tapeOfList c.output] : Fin 4 → ℤ → Option Bool) 2
      ((![(n : ℤ) - 1, (t : ℤ) - 1 - i, c.inputPos.val, c.output.length] : Fin 4 → ℤ) 2) ≠ none ↔
        c.inputPos.val = 0 := by
    change flag c.inputPos.val ≠ none ↔ _
    rw [Ne, flag_eq_none_iff]
    simp
  simp only [hflag, hnone]
  refine act_apply ?_ (fun j ↦ ?_) (fun _ ↦ rfl) (forall_four rfl rfl rfl ?_)
    (forall_four (by simp) ?_ ?_ ?_) rfl
  · exact move_simulated hm c.inputPos b.inputTape
  · cases h : (b.workTapes j).1 <;> simp [writeTape, Action.apply, h]
  · cases h : b.output <;>
      simp [writeTape, bufferAct, Action.apply, h, tapeOfList_append_single]
  · change (t : ℤ) - 1 - i + ((-1 : SignType) : ℤ) = t - 1 - (i + 1 : ℕ)
    simp only [SignType.coe_neg_one]
    push_cast
    ring
  · exact move_mark c.inputPos b.inputTape
  · change (c.output.length : ℤ) + ((bufferAct b.output).2 : ℤ) =
      ((c.output ++ b.output.toList).length : ℤ)
    cases b.output <;> simp [bufferAct]

/-- The simulation up to the step `i`, as long as the simulated machine has not halted before. -/
private theorem run_simCfg {m n t i : ℕ} {x : List Bool} (r : ℤ → Bool)
    (hm : X.length = m + x.length) (hm0 : 0 < m) (hX : ∀ j, X[m + j]? = x[j]?) (hi : i ≤ t)
    (hrun : ∀ j < i, (M.run x r j).state ≠ none) :
    (MultiTapeTM.stepWith (clocked M).transition)^[i] (simCfg X m n t 0 (M.run x r 0)) =
      simCfg X m n t i (M.run x r i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (hrun i (by omega))
    rw [Function.iterate_succ_apply', ih (by omega) fun j hj ↦ hrun j (by omega),
      step_simCfg hm hm0 hX (by omega) hq, run_succ]

variable {p : Fin (X.length + 2)} {a₁ a₂ S : ℤ → Option Bool} {q₀ q₁ q₂ : ℤ} {n : ℕ}

/-- Rewinding the buffer, whose head is `j` cells right of the blank in front of the word. -/
private theorem run_rewind {z : List Bool} {j : ℕ} (hj : j ≤ z.length) :
    (MultiTapeTM.stepWith (clocked M).transition)^[j + 1]
        (cfg X (some (Fin.natAdd s 3)) p T P ![marks n, a₁, a₂, tapeOfList z]
          ![q₀, q₁, q₂, (j : ℤ) - 1] []) =
      cfg X (some (Fin.natAdd s 4)) p T P ![marks n, a₁, a₂, tapeOfList z] ![q₀, q₁, q₂, 0] [] := by
  induction j with
  | zero =>
    rw [Function.iterate_one, step_control]
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) rfl
  | succ j ih =>
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans (ih (by omega)))
    rw [step_control]
    have hz : tapeOfList z (((j + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, tapeOfList_eq_none_iff]
      omega
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl)
      (forall_four (by simp) (by simp) (by simp) (by simp; ring)) rfl

/-- Printing `m` cells of the buffer, from the cell `b` on. -/
private theorem run_print {m : ℕ} (hm : m ≤ n) (b : ℤ) (o : List Bool) :
    (MultiTapeTM.stepWith (clocked M).transition)^[m + 1]
        (cfg X (some (Fin.natAdd s 4)) p T P ![marks n, a₁, a₂, S] ![(m : ℤ) - 1, q₁, q₂, b] o) =
      cfg X none p T P ![marks n, a₁, a₂, S] ![-1, q₁, q₂, b + m]
        (o ++ (List.range m).map fun i : ℕ ↦ (S (b + i)).getD false) := by
  induction m generalizing b o with
  | zero =>
    have hz : marks n (((0 : ℕ) : ℤ) - 1) = none := by
      rw [marks_eq_none_iff]
      omega
    rw [Function.iterate_one, step_control]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)
  | succ m ih =>
    have hz : marks n (((m + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    have hstep : MultiTapeTM.stepWith (clocked M).transition
        (cfg X (some (Fin.natAdd s 4)) p T P ![marks n, a₁, a₂, S]
          ![((m + 1 : ℕ) : ℤ) - 1, q₁, q₂, b] o) =
        cfg X (some (Fin.natAdd s 4)) p T P ![marks n, a₁, a₂, S] ![(m : ℤ) - 1, q₁, q₂, b + 1]
          (o ++ [(S b).getD false]) := by
      rw [step_control]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_four rfl rfl rfl rfl)
        (forall_four (by simp; ring) (by simp) (by simp) (by simp)) rfl
    refine (Function.iterate_succ_apply _ _ _).trans
      ((congrArg _ hstep).trans ((ih (by omega) _ _).trans ?_))
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.cast_zero, add_zero, List.append_assoc,
      List.singleton_append]
    congr 2
    · push_cast
      ring_nf
    · congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring_nf

/-- The step after the simulated machine has halted. -/
private theorem step_halted {m t i : ℕ} {x : List Bool} {c : Cfg (k + 1) Bool (Fin s) x}
    (hc : c.state = none) :
    MultiTapeTM.stepWith (clocked M).transition (simCfg X m n t i c) =
      cfg X (some (Fin.natAdd s 5)) (headAt X (m + c.inputPos.val)) c.workTapes c.workTapePos
        ![marks n, marks t, flag, tapeOfList c.output]
        ![(n : ℤ) - 1, (t : ℤ) - 1 - i, c.inputPos.val, (c.output.length : ℤ) - 1] [] := by
  rw [simCfg, hc]
  refine step_control.trans ?_
  exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four rfl rfl rfl rfl)
    (forall_four (by simp) (by simp) (by simp) (by simp [sub_eq_add_neg])) rfl

/-- The step after the clock has run out. -/
private theorem step_timeout {m t : ℕ} {x : List Bool} {c : Cfg (k + 1) Bool (Fin s) x}
    (hc : c.state ≠ none) :
    MultiTapeTM.stepWith (clocked M).transition (simCfg X m n t t c) =
      cfg X (some (Fin.natAdd s 4)) (headAt X (m + c.inputPos.val)) c.workTapes c.workTapePos
        ![marks n, marks t, flag, tapeOfList c.output]
        ![(n : ℤ) - 1, (t : ℤ) - 1 - t, c.inputPos.val, c.output.length] [] := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hc
  rw [simCfg, hq]
  refine step_simulate.trans ?_
  have hz : marks t ((t : ℤ) - 1 - t) = none := by
    rw [marks_eq_none_iff]
    omega
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
  exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) rfl

variable {q₃ : ℤ}

/-- Comparing the length of the buffer with `n`, `i` steps. -/
private theorem run_cmp {z : List Bool} {i : ℕ} (hi : i ≤ n) (hiz : i ≤ z.length) :
    (MultiTapeTM.stepWith (clocked M).transition)^[i]
        (cfg X (some (Fin.natAdd s 5)) p T P ![marks n, a₁, a₂, tapeOfList z]
          ![(n : ℤ) - 1, q₁, q₂, (z.length : ℤ) - 1] []) =
      cfg X (some (Fin.natAdd s 5)) p T P ![marks n, a₁, a₂, tapeOfList z]
          ![(n : ℤ) - 1 - i, q₁, q₂, (z.length : ℤ) - 1 - i] [] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega) (by omega), step_control]
    have h0 : marks n ((n : ℤ) - 1 - i) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    have h3 : tapeOfList z ((z.length : ℤ) - 1 - i) ≠ none := by
      rw [Ne, tapeOfList_eq_none_iff]
      omega
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _)
      ((ite_eq_right h0).trans (ite_eq_right h3))) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl)
      (forall_four (by simp; ring) (by simp) (by simp) (by simp; ring)) (by simp)

/-- The buffer holds at least `n` bits. -/
private theorem run_cmp_le {z : List Bool} (hn : n ≤ z.length) :
    (MultiTapeTM.stepWith (clocked M).transition)^[n + 1]
        (cfg X (some (Fin.natAdd s 5)) p T P ![marks n, a₁, a₂, tapeOfList z]
          ![(n : ℤ) - 1, q₁, q₂, (z.length : ℤ) - 1] []) =
      cfg X (some (Fin.natAdd s 6)) p T P ![marks n, a₁, a₂, tapeOfList z]
          ![((0 : ℕ) : ℤ), q₁, q₂, ((z.length - n : ℕ) : ℤ) - 1] [] := by
  rw [Function.iterate_succ_apply', run_cmp le_rfl hn, step_control]
  have h0 : marks n ((n : ℤ) - 1 - n) = none := by
    rw [marks_eq_none_iff]
    omega
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left h0)) ?_
  exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four rfl rfl rfl rfl)
    (forall_four (by simp) (by simp) (by simp) (by simp; omega)) (by simp)

/-- The buffer holds fewer than `n` bits. -/
private theorem run_cmp_lt {z : List Bool} (hn : z.length < n) :
    (MultiTapeTM.stepWith (clocked M).transition)^[z.length + 1]
        (cfg X (some (Fin.natAdd s 5)) p T P ![marks n, a₁, a₂, tapeOfList z]
          ![(n : ℤ) - 1, q₁, q₂, (z.length : ℤ) - 1] []) =
      cfg X (some (Fin.natAdd s 7)) p T P ![marks n, a₁, a₂, tapeOfList z]
          ![((n - 1 - z.length : ℕ) : ℤ), q₁, q₂, (z.length : ℤ) - 1 - z.length] [] := by
  rw [Function.iterate_succ_apply', run_cmp hn.le le_rfl, step_control]
  have h0 : marks n ((n : ℤ) - 1 - z.length) ≠ none := by
    rw [Ne, marks_eq_none_iff]
    omega
  have h3 : tapeOfList z ((z.length : ℤ) - 1 - z.length) = none := by
    rw [tapeOfList_eq_none_iff]
    omega
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _)
    ((ite_eq_right h0).trans (ite_eq_left h3))) ?_
  exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four rfl rfl rfl rfl)
    (forall_four (by simp; omega) (by simp) (by simp) (by simp)) (by simp)

/-- Moving the head of the first tape to the end of `1^n`, before printing the buffer. -/
private theorem run_walk {d j : ℕ} (hd : j + d = n) :
    (MultiTapeTM.stepWith (clocked M).transition)^[d + 1]
        (cfg X (some (Fin.natAdd s 6)) p T P ![marks n, a₁, a₂, S] ![(j : ℤ), q₁, q₂, q₃] []) =
      cfg X (some (Fin.natAdd s 3)) p T P ![marks n, a₁, a₂, S] ![(n : ℤ) - 1, q₁, q₂, q₃] [] := by
  induction d generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    have h0 : marks j (j : ℤ) = none := marks_eq_none_iff.2 (Or.inr le_rfl)
    rw [Function.iterate_one, step_control]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left h0)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl)
      (forall_four (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp)) (by simp)
  | succ d ih =>
    have h0 : marks n (j : ℤ) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans
      (ih (j := j + 1) (by omega)))
    rw [step_control]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right h0)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)

/-- Moving the head of the first tape to the end of `1^n`, before printing zeros. -/
private theorem run_walk' {d j : ℕ} (hd : j + d = n) :
    (MultiTapeTM.stepWith (clocked M).transition)^[d + 1]
        (cfg X (some (Fin.natAdd s 7)) p T P ![marks n, a₁, a₂, S] ![(j : ℤ), q₁, q₂, q₃] []) =
      cfg X (some (Fin.natAdd s 8)) p T P ![marks n, a₁, a₂, S] ![(n : ℤ) - 1, q₁, q₂, q₃] [] := by
  induction d generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    have h0 : marks j (j : ℤ) = none := marks_eq_none_iff.2 (Or.inr le_rfl)
    rw [Function.iterate_one, step_control]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left h0)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl)
      (forall_four (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp)) (by simp)
  | succ d ih =>
    have h0 : marks n (j : ℤ) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans
      (ih (j := j + 1) (by omega)))
    rw [step_control]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right h0)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)

/-- Printing `m` zeros. -/
private theorem run_zeros {m : ℕ} (hm : m ≤ n) (o : List Bool) :
    (MultiTapeTM.stepWith (clocked M).transition)^[m + 1]
        (cfg X (some (Fin.natAdd s 8)) p T P ![marks n, a₁, a₂, S] ![(m : ℤ) - 1, q₁, q₂, q₃] o) =
      cfg X none p T P ![marks n, a₁, a₂, S] ![-1, q₁, q₂, q₃] (o ++ List.replicate m false) := by
  induction m generalizing o with
  | zero =>
    have hz : marks n (((0 : ℕ) : ℤ) - 1) = none := by
      rw [marks_eq_none_iff]
      omega
    rw [Function.iterate_one, step_control]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)
  | succ m ih =>
    have hz : marks n (((m + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    have hstep : MultiTapeTM.stepWith (clocked M).transition
        (cfg X (some (Fin.natAdd s 8)) p T P ![marks n, a₁, a₂, S]
          ![((m + 1 : ℕ) : ℤ) - 1, q₁, q₂, q₃] o) =
        cfg X (some (Fin.natAdd s 8)) p T P ![marks n, a₁, a₂, S] ![(m : ℤ) - 1, q₁, q₂, q₃]
          (o ++ [false]) := by
      rw [step_control]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_four rfl rfl rfl rfl)
        (forall_four (by simp; ring) (by simp) (by simp) (by simp)) rfl
    refine (Function.iterate_succ_apply _ _ _).trans
      ((congrArg _ hstep).trans ((ih (by omega) _).trans ?_))
    simp [List.replicate_succ]

end Correctness

/-- The first cells of a tape that holds a word of at least `n` letters. -/
private theorem map_tapeOfList (z : List Bool) {n : ℕ} (hn : n ≤ z.length) :
    ((List.range n).map fun i : ℕ ↦ (tapeOfList z (((0 : ℕ) : ℤ) + i)).getD false) =
      z.take n := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  have hin : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, Nat.cast_zero, zero_add,
    tapeOfList_ofNat]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- The cells of a tape that holds a word, from the end of the word on, read as zeros. -/
private theorem map_tapeOfList_end (z : List Bool) (n : ℕ) :
    ((List.range n).map fun i : ℕ ↦ (tapeOfList z ((z.length : ℤ) + i)).getD false) =
      List.replicate n false := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [← Nat.cast_add, tapeOfList_ofNat, List.getElem?_eq_none (by omega)]
  rfl

private theorem printWithin_of_iterate {N : RandomTapeTM k s} {X w : List Bool} {K T : ℕ}
    {c : Cfg (k + 1) Bool (Fin s) X} (hK : K ≤ T)
    (h : (MultiTapeTM.stepWith N.transition)^[K]
      (loadTape (randomWordTape w) (.init N.start X)) = c) (hc : c.state = none) :
    N.printWithin X w T = some c.output := by
  refine printWithin_mono hK (printWithin_eq_some_iff.2 ?_)
  rw [run_eq_iterate, h]
  exact ⟨hc, rfl⟩

/-- The letters of `1^n 0 1^t 0 x`. -/
private theorem getElem?_clockedInput (n t : ℕ) (x : List Bool) :
    (∀ j < n, (clockedInput n t x)[j]? = some true) ∧ (clockedInput n t x)[n]? = some false ∧
      (∀ j < t, (clockedInput n t x)[n + 1 + j]? = some true) ∧
      (clockedInput n t x)[n + 1 + t]? = some false ∧
      (∀ j, (clockedInput n t x)[n + 1 + t + 1 + j]? = x[j]?) ∧
      (clockedInput n t x).length = n + 1 + t + 1 + x.length := by
  refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · simp [clockedInput, List.getElem?_append_left, hj]
  · simp [clockedInput]
  · rw [clockedInput, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show n + 1 + j - n = j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  · rw [clockedInput, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show n + 1 + t - n = t + 1 by omega, List.getElem?_cons_succ]
    simp
  · rw [clockedInput, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show n + 1 + t + 1 + j - n = t + 1 + j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show t + 1 + j - t = j + 1 by omega, List.getElem?_cons_succ]
  · simp only [clockedInput, List.length_append, List.length_replicate, List.length_cons]
    omega

/-- The clocked machine up to the start of the simulation. -/
private theorem run_start (M : RandomTapeTM k s) (n t : ℕ) (x : List Bool) (r : ℤ → Bool) :
    (clocked M).run (clockedInput n t x) r (n + 1 + t + 1) =
      simCfg (clockedInput n t x) (n + 1 + t + 1) n t 0 (M.run x r 0) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := getElem?_clockedInput n t x
  rw [run_eq_iterate]
  have hinit : loadTape r (.init (clocked M).start (clockedInput n t x)) =
      cfg (clockedInput n t x) (some (Fin.natAdd s 0)) (headAt (clockedInput n t x) 1)
        (M.run x r 0).workTapes (M.run x r 0).workTapePos ![marks 0, marks 0, marks 0, marks 0]
        ![0, 0, 0, 0] [] := by
    refine (init_withFour M r (x := x)).trans ?_
    congr 1
    · exact funext (forall_four (by simp [marks]) (by simp [marks]) (by simp [marks])
        (by simp [marks]))
    · exact funext (forall_four rfl rfl rfl rfl)
  rw [hinit]
  refine iterate_trans (iterate_trans (iterate_trans (run_readLength h1 le_rfl)
    (one_step (step_readLength h2))) (run_readClock h3 le_rfl))
    (one_step ((step_readClock h4).trans ?_))
  have hrun : M.run x r 0 = loadTape r (.init M.start x) := rfl
  rw [hrun]
  simp [simCfg, loadTape, marks]

/-- **Clocked simulation of a random-tape machine.** For every random-tape machine $M$ there is a
random-tape machine $N$ such that, for all natural numbers $n$ and $t$, every input $x$, every
binary word $w$ on the random tape and every time bound $T \ge 4(n + t) + 8$, the machine $N$ prints
within $T$ steps, on the input $1^n 0 1^t 0 x$ and with the same $w$ on its random tape, the word of
length $n$ that is obtained as follows from the run of $M$ on $x$ with $w$ on its random tape: if
$M$ has halted after $t$ steps with an output $z$ of at least $n$ letters, it is the first $n$
letters of $z$; otherwise it is the fixed word $0^n$. The time bound does not depend on the length
of $x$.

Source: derived here. -/
theorem exists_clocked (M : RandomTapeTM k s) :
    ∃ N : RandomTapeTM (k + 4) (s + 9), ∀ (n t : ℕ) (x w : List Bool) (T : ℕ),
      4 * (n + t) + 8 ≤ T →
        N.printWithin (clockedInput n t x) w T = some (firstBits n (M.printWithin x w t)) := by
  refine ⟨clocked M, fun n t x w T hT ↦ ?_⟩
  obtain ⟨-, -, -, -, hX, hlen⟩ := getElem?_clockedInput n t x
  set r := randomWordTape w with hr
  have hstart := run_start M n t x r
  rw [run_eq_iterate] at hstart
  by_cases hhalt : (M.run x r t).Halted
  · -- the simulated machine halts within `t` steps, and the buffer is rewound
    obtain ⟨u, hu, hu', hmin⟩ : ∃ u ≤ t, (M.run x r u).Halted ∧
        ∀ j < u, ¬ (M.run x r j).Halted := by
      classical
      have hex : ∃ u, (M.run x r u).Halted := ⟨t, hhalt⟩
      exact ⟨Nat.find hex, Nat.find_min' hex hhalt, Nat.find_spec hex,
        fun j hj ↦ Nat.find_min hex hj⟩
    have hout : M.printWithin x w t = some (M.run x r u).output :=
      printWithin_mono hu (printWithin_eq_some_iff.2 ⟨hu', rfl⟩)
    have hlen' := M.length_output_run_le x r u
    have hsim := run_simCfg (n := n) r hlen (by omega) hX hu hmin
    have h0 := iterate_trans (iterate_trans hstart hsim) (one_step (step_halted hu'))
    rw [hout]
    set z := (M.run x r u).output with hz
    by_cases hn : n ≤ z.length
    · have hend := iterate_trans (iterate_trans (iterate_trans (iterate_trans h0
        (run_cmp_le hn)) (run_walk (zero_add n))) (run_rewind (Nat.sub_le z.length n)))
        (run_print le_rfl 0 [])
      rw [printWithin_of_iterate (by omega) hend rfl]
      simp only [firstBits, hn, ite_true, List.nil_append]
      exact congrArg some (map_tapeOfList z hn)
    · rw [not_le] at hn
      have hend := iterate_trans (iterate_trans (iterate_trans h0 (run_cmp_lt hn))
        (run_walk' (d := z.length + 1) (by omega))) (run_zeros le_rfl [])
      rw [printWithin_of_iterate (by omega) hend rfl]
      simp only [firstBits, show ¬ n ≤ z.length by omega, ite_false, List.nil_append]
      rfl
  · -- the clock runs out
    have hout : M.printWithin x w t = none := by
      cases h : M.printWithin x w t with
      | none => rfl
      | some z => exact absurd (printWithin_eq_some_iff.1 h).1 hhalt
    have hsim := run_simCfg (n := n) r hlen (by omega) hX le_rfl fun j hj h ↦
      hhalt (by
        rw [show M.run x r t = M.run x r j from
          _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ hj.le h]
        exact h)
    have hend := iterate_trans (iterate_trans (iterate_trans hstart hsim)
      (one_step (step_timeout hhalt))) (run_print le_rfl _ [])
    rw [printWithin_of_iterate (by omega) hend rfl, hout]
    exact congrArg some (map_tapeOfList_end _ n)

/-! ### Expanding a number in the input -/

/-- The digits `d₁, …, d_l` as the self-delimiting word `1 d₁ 1 d₂ ⋯ 1 d_l 0`. -/
private def digitWord : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: digitWord l

/-- The number that is reached from `m` by reading the binary digits `l`, the leading one first. -/
private def readDigits (m : ℕ) : List Bool → ℕ
  | [] => m
  | b :: l => readDigits (2 * m + b.toNat) l

/-- One step of the simulated machine in the state `q`. The tape `v 0` holds `1^n 0`, and the tape
`v 2` holds a `0` on the cell `-1`, which is read while the simulated input head is on this block,
and a `1` on the cell `0`, which is read when that head is on the first cell after the block. -/
private def simulateBlock (M : RandomTapeTM k s) (q : Fin s) (a : Option Bool)
    (u : Fin (k + 1) → Option Bool) (v : Fin 4 → Option Bool) :
    Action (k + 1 + 4) Bool (Fin (s + 6)) :=
  if v 2 = some false then
    let b := M.transition q (v 0) u
    act 0 b.workTapes
      ![(none, if (v 0 = some false ∧ b.inputTape = 1) ∨ (v 0 = none ∧ b.inputTape = -1) then 0
          else b.inputTape), stay,
        (none, if v 0 = some false ∧ b.inputTape = 1 then 1 else 0), stay] b.output
      (b.state.map (Fin.castAdd 6))
  else
    let b := M.transition q a u
    act (if v 2 = some true ∧ b.inputTape = -1 then 0 else b.inputTape) b.workTapes
      ![stay, stay, (none, if a = none ∧ b.inputTape = 1 then 0 else b.inputTape), stay] b.output
      (b.state.map (Fin.castAdd 6))

/-- The control states: skip `1^l 0`; read whether a digit follows; double the number on the first
tape while moving it to the second one (two states); move it back and add the digit; rewind the
first tape. -/
private def controlBlock (M : RandomTapeTM k s) (q : Fin 6) (a : Option Bool)
    (v : Fin 4 → Option Bool) : Action (k + 1 + 4) Bool (Fin (s + 6)) :=
  match q with
  | 0 => if a = some true
      then act 1 (fun _ ↦ stay) ![stay, stay, stay, stay] none (some (Fin.natAdd s 0))
      else act 1 (fun _ ↦ stay) ![stay, stay, stay, stay] none (some (Fin.natAdd s 1))
  | 1 => if a = some true
      then act 1 (fun _ ↦ stay) ![(none, -1), stay, stay, stay] none (some (Fin.natAdd s 2))
      else act 1 (fun _ ↦ stay) ![(some (some false), -1), stay, (some (some true), -1), stay] none
        (some (Fin.natAdd s 5))
  | 2 => if v 0 = none
      then act 0 (fun _ ↦ stay) ![(none, 1), (none, -1), stay, stay] none (some (Fin.natAdd s 4))
      else act 0 (fun _ ↦ stay) ![(some none, -1), (some (some true), 1), stay, stay] none
        (some (Fin.natAdd s 3))
  | 3 => act 0 (fun _ ↦ stay) ![stay, (some (some true), 1), stay, stay] none
        (some (Fin.natAdd s 2))
  | 4 => if v 1 = none
      then act 1 (fun _ ↦ stay) ![if a = some true then (some (some true), 1) else stay, (none, 1),
        stay, stay] none (some (Fin.natAdd s 1))
      else act 0 (fun _ ↦ stay) ![(some (some true), 1), (some none, -1), stay, stay] none
        (some (Fin.natAdd s 4))
  | 5 => if v 0 = none
      then act 0 (fun _ ↦ stay) ![(none, 1), stay, (some (some false), 0), stay] none
        (some (Fin.castAdd 6 M.start))
      else act 0 (fun _ ↦ stay) ![(none, -1), stay, (some (some false), 0), stay] none
        (some (Fin.natAdd s 5))

/-- The machine that reads a number `n` from a self-delimiting word of binary digits, writes `1^n 0`
on a work tape, and runs `M` as if this block stood in front of the rest of the input. -/
private def expanded (M : RandomTapeTM k s) : RandomTapeTM (k + 4) (s + 6) :=
  withFour (Fin.natAdd s 0)
    (fun q a u v ↦ Fin.addCases (motive := fun _ ↦ Action (k + 1 + 4) Bool (Fin (s + 6)))
      (fun q ↦ simulateBlock M q a u v) (fun q ↦ controlBlock M q a v) q)
    fun q a u v ↦ by
      induction q using Fin.addCases with
      | left q =>
        simp only [Fin.addCases_left, simulateBlock]
        split <;> exact act_readOnly (M.readOnly ..)
      | right q =>
        simp only [Fin.addCases_right]
        fin_cases q <;> simp only [controlBlock] <;> (try split_ifs) <;> exact act_readOnly rfl

section Expansion

variable {M : RandomTapeTM k s} {X : List Bool} {T : Fin (k + 1) → ℤ → Option Bool}
  {P : Fin (k + 1) → ℤ} {o : List Bool}

private theorem step_controlBlock {q : Fin 6} {p : Fin (X.length + 2)} {A : Fin 4 → ℤ → Option Bool}
    {Q : Fin 4 → ℤ} :
    MultiTapeTM.stepWith (expanded M).transition (cfg X (some (Fin.natAdd s q)) p T P A Q o) =
      (controlBlock M q (cfg (k := k) X (some (Fin.natAdd s q)) p T P A Q o).inputSymbol
        fun i ↦ A i (Q i)).apply (cfg X (some (Fin.natAdd s q)) p T P A Q o) :=
  step_cfg.trans (by simp only [Fin.addCases_right])

private theorem step_simulateBlock {q : Fin s} {p : Fin (X.length + 2)}
    {A : Fin 4 → ℤ → Option Bool} {Q : Fin 4 → ℤ} :
    MultiTapeTM.stepWith (expanded M).transition (cfg X (some (Fin.castAdd 6 q)) p T P A Q o) =
      (simulateBlock M q (cfg (k := k) X (some (Fin.castAdd 6 q)) p T P A Q o).inputSymbol
        (fun j ↦ T j (P j)) fun i ↦ A i (Q i)).apply
          (cfg X (some (Fin.castAdd 6 q)) p T P A Q o) :=
  step_cfg.trans (by simp only [Fin.addCases_left])

private theorem erase_marks (n : ℕ) : Function.update (marks (n + 1)) (n : ℤ) none = marks n := by
  rw [← update_marks, Function.update_idem]
  exact Function.update_eq_self_iff.2 (marks_eq_none_iff.2 (Or.inr le_rfl)).symm

/-- Skipping `1^l`. -/
private theorem run_skip {l i : ℕ} (hX : ∀ j < l, X[j]? = some true) (hi : i ≤ l)
    {A : Fin 4 → ℤ → Option Bool} {Q : Fin 4 → ℤ} :
    (MultiTapeTM.stepWith (expanded M).transition)^[i]
        (cfg X (some (Fin.natAdd s 0)) (headAt X 1) T P A Q o) =
      cfg X (some (Fin.natAdd s 0)) (headAt X (i + 1)) T P A Q o := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_controlBlock, inputSymbol_cfg,
      hX i (by omega)]
    exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)

private theorem step_skip {l : ℕ} (hX : X[l]? = some false) {A : Fin 4 → ℤ → Option Bool}
    {Q : Fin 4 → ℤ} :
    MultiTapeTM.stepWith (expanded M).transition
        (cfg X (some (Fin.natAdd s 0)) (headAt X (l + 1)) T P A Q o) =
      cfg X (some (Fin.natAdd s 1)) (headAt X (l + 1 + 1)) T P A Q o := by
  rw [step_controlBlock, inputSymbol_cfg, hX]
  exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four rfl rfl rfl rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)

/-- Doubling: `i` marks leave the first tape, and `2 i` marks are added to the second one. -/
private theorem run_double {p : Fin (X.length + 2)} (i c : ℕ) :
    (MultiTapeTM.stepWith (expanded M).transition)^[2 * i]
        (cfg X (some (Fin.natAdd s 2)) p T P ![marks i, marks c, marks 0, marks 0]
          ![(i : ℤ) - 1, c, 0, 0] o) =
      cfg X (some (Fin.natAdd s 2)) p T P ![marks 0, marks (c + 2 * i), marks 0, marks 0]
          ![-1, (c + 2 * i : ℕ), 0, 0] o := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    have h1 : MultiTapeTM.stepWith (expanded M).transition
        (cfg X (some (Fin.natAdd s 2)) p T P ![marks (i + 1), marks c, marks 0, marks 0]
          ![((i + 1 : ℕ) : ℤ) - 1, c, 0, 0] o) =
        cfg X (some (Fin.natAdd s 3)) p T P ![marks i, marks (c + 1), marks 0, marks 0]
          ![(i : ℤ) - 1, (c + 1 : ℕ), 0, 0] o := by
      have hz : marks (i + 1) (((i + 1 : ℕ) : ℤ) - 1) ≠ none := by
        rw [Ne, marks_eq_none_iff]
        omega
      rw [step_controlBlock]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      refine act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_four ?_ (update_marks c) rfl rfl)
        (forall_four (by simp; ring) (by simp) (by simp) (by simp)) (by simp)
      have : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
      change Function.update (marks (i + 1)) (((i + 1 : ℕ) : ℤ) - 1) none = marks i
      rw [this, erase_marks]
    have h2 : MultiTapeTM.stepWith (expanded M).transition
        (cfg X (some (Fin.natAdd s 3)) p T P ![marks i, marks (c + 1), marks 0, marks 0]
          ![(i : ℤ) - 1, (c + 1 : ℕ), 0, 0] o) =
        cfg X (some (Fin.natAdd s 2)) p T P ![marks i, marks (c + 2), marks 0, marks 0]
          ![(i : ℤ) - 1, (c + 2 : ℕ), 0, 0] o := by
      rw [step_controlBlock]
      exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_four rfl (update_marks (c + 1)) rfl rfl)
        (forall_four (by simp) (by simp; ring) (by simp) (by simp)) (by simp)
    have h := iterate_trans (iterate_trans (one_step h1) (one_step h2)) (ih (c + 2))
    rw [show 2 * (i + 1) = 1 + 1 + 2 * i by ring, h,
      show c + 2 + 2 * i = c + (1 + 1 + 2 * i) by ring]

/-- Moving `i` marks back from the second tape to the first one. -/
private theorem run_back {p : Fin (X.length + 2)} (i c : ℕ) :
    (MultiTapeTM.stepWith (expanded M).transition)^[i]
        (cfg X (some (Fin.natAdd s 4)) p T P ![marks c, marks i, marks 0, marks 0]
          ![(c : ℤ), (i : ℤ) - 1, 0, 0] o) =
      cfg X (some (Fin.natAdd s 4)) p T P ![marks (c + i), marks 0, marks 0, marks 0]
          ![(c + i : ℕ), -1, 0, 0] o := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    have h1 : MultiTapeTM.stepWith (expanded M).transition
        (cfg X (some (Fin.natAdd s 4)) p T P ![marks c, marks (i + 1), marks 0, marks 0]
          ![(c : ℤ), ((i + 1 : ℕ) : ℤ) - 1, 0, 0] o) =
        cfg X (some (Fin.natAdd s 4)) p T P ![marks (c + 1), marks i, marks 0, marks 0]
          ![((c + 1 : ℕ) : ℤ), (i : ℤ) - 1, 0, 0] o := by
      have hz : marks (i + 1) (((i + 1 : ℕ) : ℤ) - 1) ≠ none := by
        rw [Ne, marks_eq_none_iff]
        omega
      rw [step_controlBlock]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      refine act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_four (update_marks c) ?_ rfl rfl)
        (forall_four (by simp) (by simp; ring) (by simp) (by simp)) (by simp)
      have : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
      change Function.update (marks (i + 1)) (((i + 1 : ℕ) : ℤ) - 1) none = marks i
      rw [this, erase_marks]
    have h := iterate_trans (one_step h1) (ih (c + 1))
    rw [Nat.add_comm 1 i, show c + 1 + i = c + (i + 1) by ring] at h
    exact h

/-- Reading one digit. -/
private theorem run_digit {j m : ℕ} {b : Bool} (h0 : X[j]? = some true) (h1 : X[j + 1]? = some b) :
    (MultiTapeTM.stepWith (expanded M).transition)^[4 * m + 3]
        (cfg X (some (Fin.natAdd s 1)) (headAt X (j + 1)) T P
          ![marks m, marks 0, marks 0, marks 0] ![(m : ℤ), 0, 0, 0] o) =
      cfg X (some (Fin.natAdd s 1)) (headAt X (j + 2 + 1)) T P
          ![marks (2 * m + b.toNat), marks 0, marks 0, marks 0]
          ![((2 * m + b.toNat : ℕ) : ℤ), 0, 0, 0] o := by
  have e1 : MultiTapeTM.stepWith (expanded M).transition
      (cfg X (some (Fin.natAdd s 1)) (headAt X (j + 1)) T P
        ![marks m, marks 0, marks 0, marks 0] ![(m : ℤ), 0, 0, 0] o) =
      cfg X (some (Fin.natAdd s 2)) (headAt X (j + 1 + 1)) T P
        ![marks m, marks 0, marks 0, marks 0] ![(m : ℤ) - 1, (0 : ℕ), 0, 0] o := by
    rw [step_controlBlock, inputSymbol_cfg, h0]
    exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl)
      (forall_four (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp)) (by simp)
  have e2 : MultiTapeTM.stepWith (expanded M).transition
      (cfg X (some (Fin.natAdd s 2)) (headAt X (j + 1 + 1)) T P
        ![marks 0, marks (0 + 2 * m), marks 0, marks 0] ![-1, (0 + 2 * m : ℕ), 0, 0] o) =
      cfg X (some (Fin.natAdd s 4)) (headAt X (j + 1 + 1)) T P
        ![marks 0, marks (0 + 2 * m), marks 0, marks 0]
          ![((0 : ℕ) : ℤ), ((0 + 2 * m : ℕ) : ℤ) - 1, 0, 0] o := by
    have hz : marks 0 (-1) = none := marks_eq_none_iff.2 (by simp)
    rw [step_controlBlock]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl rfl rfl)
      (forall_four (by simp) (by simp [sub_eq_add_neg]) (by simp) (by simp)) (by simp)
  have e3 : MultiTapeTM.stepWith (expanded M).transition
      (cfg X (some (Fin.natAdd s 4)) (headAt X (j + 1 + 1)) T P
        ![marks (0 + (0 + 2 * m)), marks 0, marks 0, marks 0]
        ![(0 + (0 + 2 * m) : ℕ), -1, 0, 0] o) =
      cfg X (some (Fin.natAdd s 1)) (headAt X (j + 1 + 1 + 1)) T P
        ![marks (2 * m + b.toNat), marks 0, marks 0, marks 0]
          ![((2 * m + b.toNat : ℕ) : ℤ), 0, 0, 0] o := by
    have hz : marks 0 (-1) = none := marks_eq_none_iff.2 (by simp)
    rw [step_controlBlock, inputSymbol_cfg, h1]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    simp only [zero_add]
    cases b with
    | false =>
      exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_four rfl rfl rfl rfl)
        (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)
    | true =>
      exact act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_four (update_marks _) rfl rfl rfl)
        (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)
  have h := iterate_trans (iterate_trans (iterate_trans (iterate_trans (one_step e1)
    (run_double m 0)) (one_step e2)) (run_back _ 0)) (one_step e3)
  rw [show 4 * m + 3 = 1 + 2 * m + 1 + (0 + 2 * m) + 1 by ring]
  exact h

/-- The digit word in front of `y`, letter by letter. -/
private theorem getElem?_digitWord (b : Bool) (l y : List Bool) :
    (digitWord (b :: l) ++ y)[0]? = some true ∧ (digitWord (b :: l) ++ y)[1]? = some b ∧
      ∀ i, (digitWord (b :: l) ++ y)[i + 2]? = (digitWord l ++ y)[i]? :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

private theorem length_digitWord (l : List Bool) : (digitWord l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [digitWord, List.length_cons, ih]
    ring

private theorem le_readDigits (m : ℕ) (l : List Bool) : m ≤ readDigits m l := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons b l ih => exact le_trans (by omega) (ih (2 * m + b.toNat))

/-- Reading all digits. -/
private theorem run_digits {j m : ℕ} (l y : List Bool)
    (hX : ∀ i, X[j + i]? = (digitWord l ++ y)[i]?) :
    ∃ K ≤ l.length * (4 * readDigits m l + 3),
      (MultiTapeTM.stepWith (expanded M).transition)^[K]
          (cfg X (some (Fin.natAdd s 1)) (headAt X (j + 1)) T P
            ![marks m, marks 0, marks 0, marks 0] ![(m : ℤ), 0, 0, 0] o) =
        cfg X (some (Fin.natAdd s 1)) (headAt X (j + 2 * l.length + 1)) T P
          ![marks (readDigits m l), marks 0, marks 0, marks 0]
          ![(readDigits m l : ℤ), 0, 0, 0] o := by
  induction l generalizing j m with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | cons b l ih =>
    obtain ⟨h0, h1, h2⟩ := getElem?_digitWord b l y
    obtain ⟨K, hK, h⟩ := ih (j := j + 2) (m := 2 * m + b.toNat) fun i ↦ by
      rw [show j + 2 + i = j + (i + 2) by ring, hX, h2]
    have hd := run_digit (M := M) (T := T) (P := P) (o := o) (m := m) ((hX 0).trans h0)
      ((hX 1).trans h1)
    refine ⟨4 * m + 3 + K, ?_, ?_⟩
    · have hm : m ≤ readDigits m (b :: l) := le_readDigits m (b :: l)
      change _ ≤ (l.length + 1) * (4 * readDigits (2 * m + b.toNat) l + 3)
      change m ≤ readDigits (2 * m + b.toNat) l at hm
      rw [Nat.add_mul, one_mul]
      omega
    · have := iterate_trans hd h
      rw [show j + 2 + 2 * l.length + 1 = j + 2 * (b :: l).length + 1 by
        simp only [List.length_cons]; ring] at this
      exact this

/-- The block `1^n 0` on a tape. -/
private def block (n : ℕ) : ℤ → Option Bool := tapeOfList (List.replicate n true ++ [false])

/-- The two marks, on the cells `-1` and `0`. -/
private def twoFlags : ℤ → Option Bool := Function.update flag (-1) (some false)

private theorem update_twoFlags : Function.update twoFlags (-1) (some false) = twoFlags := by
  rw [twoFlags, Function.update_idem]

private theorem update_block (n : ℕ) :
    Function.update (marks n) (n : ℤ) (some false) = block n := by
  rw [marks, block, tapeOfList_append_single, List.length_replicate]

/-- The end of the digits. -/
private theorem step_lastDigit {j n : ℕ} (hX : X[j]? = some false) :
    MultiTapeTM.stepWith (expanded M).transition
        (cfg X (some (Fin.natAdd s 1)) (headAt X (j + 1)) T P
          ![marks n, marks 0, marks 0, marks 0] ![(n : ℤ), 0, 0, 0] o) =
      cfg X (some (Fin.natAdd s 5)) (headAt X (j + 1 + 1)) T P
        ![block n, marks 0, flag, marks 0] ![(n : ℤ) - 1, 0, -1, 0] o := by
  rw [step_controlBlock, inputSymbol_cfg, hX]
  refine act_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_four (update_block n) rfl ?_ rfl)
    (forall_four (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp)) (by simp)
  simp [writeTape, flag, marks]

/-- Rewinding the block. -/
private theorem run_rewindBlock {p : Fin (X.length + 2)} {n i : ℕ} (hi : i ≤ n)
    {F : ℤ → Option Bool} (hF : Function.update F (-1) (some false) = twoFlags) :
    (MultiTapeTM.stepWith (expanded M).transition)^[i + 1]
        (cfg X (some (Fin.natAdd s 5)) p T P ![block n, marks 0, F, marks 0]
          ![(i : ℤ) - 1, 0, -1, 0] o) =
      cfg X (some (Fin.castAdd 6 M.start)) p T P ![block n, marks 0, twoFlags, marks 0]
        ![0, 0, -1, 0] o := by
  induction i generalizing F with
  | zero =>
    have hz : block n (((0 : ℕ) : ℤ) - 1) = none := by
      rw [block, tapeOfList_eq_none_iff]
      omega
    rw [Function.iterate_one, step_controlBlock]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl hF rfl) (forall_four (by simp) (by simp) (by simp) (by simp)) (by simp)
  | succ i ih =>
    have hz : block n (((i + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [block, Ne, tapeOfList_eq_none_iff]
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
    refine (Function.iterate_succ_apply _ _ _).trans
      ((congrArg _ ?_).trans (ih (by omega) update_twoFlags))
    rw [step_controlBlock]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_four rfl rfl hF rfl)
      (forall_four (by simp; ring) (by simp) (by simp) (by simp)) (by simp)

/-- The machine during the simulation, when the simulated machine is in the configuration `c` on the
input `1^n 0 y`. The word `y` starts at the position `m` of the input. -/
private def blockCfg (X : List Bool) (m n : ℕ) {x : List Bool} (c : Cfg (k + 1) Bool (Fin s) x) :
    Cfg (k + 1 + 4) Bool (Fin (s + 6)) X :=
  cfg X (c.state.map (Fin.castAdd 6)) (headAt X (m + (c.inputPos.val - (n + 2))))
    c.workTapes c.workTapePos ![block n, marks 0, twoFlags, marks 0]
    ![if c.inputPos.val ≤ n + 1 then (c.inputPos.val : ℤ) - 1 else n, 0,
      if c.inputPos.val ≤ n + 1 then -1 else (c.inputPos.val : ℤ) - (n + 2), 0] c.output

private theorem blockCfg_of_le {m n : ℕ} {x : List Bool} {c : Cfg (k + 1) Bool (Fin s) x}
    (h : c.inputPos.val ≤ n + 1) :
    blockCfg X m n c = cfg X (c.state.map (Fin.castAdd 6)) (headAt X m) c.workTapes c.workTapePos
      ![block n, marks 0, twoFlags, marks 0] ![(c.inputPos.val : ℤ) - 1, 0, -1, 0] c.output := by
  simp only [blockCfg, h, ite_true, show c.inputPos.val - (n + 2) = 0 by omega, add_zero]

private theorem blockCfg_of_lt {m n : ℕ} {x : List Bool} {c : Cfg (k + 1) Bool (Fin s) x}
    (h : n + 1 < c.inputPos.val) :
    blockCfg X m n c = cfg X (c.state.map (Fin.castAdd 6))
      (headAt X (m + (c.inputPos.val - (n + 2)))) c.workTapes c.workTapePos
      ![block n, marks 0, twoFlags, marks 0]
      ![(n : ℤ), 0, (c.inputPos.val : ℤ) - (n + 2), 0] c.output := by
  simp only [blockCfg, show ¬ c.inputPos.val ≤ n + 1 by omega, ite_false]

private theorem inputSymbol_block {n : ℕ} {y : List Bool}
    {c : Cfg (k + 1) Bool (Fin s) (List.replicate n true ++ false :: y)}
    (h : c.inputPos.val ≤ n + 1) : c.inputSymbol = block n ((c.inputPos.val : ℤ) - 1) := by
  by_cases h0 : c.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), eq_comm, block, tapeOfList_eq_none_iff]
    omega
  · have hlen : c.inputPos.val - 1 < (List.replicate n true ++ false :: y).length := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [inputSymbolInner (c.inputPos.val - 1) (by omega) hlen,
      show (c.inputPos.val : ℤ) - 1 = ((c.inputPos.val - 1 : ℕ) : ℤ) by omega, block,
      tapeOfList_ofNat, ← List.getElem?_eq_getElem hlen]
    by_cases h1 : c.inputPos.val - 1 < n
    · rw [List.getElem?_append_left (by simpa using h1),
        List.getElem?_append_left (by simpa using h1)]
    · rw [show c.inputPos.val - 1 = n by omega]
      simp

private theorem block_natCast {n i : ℕ} (hi : i ≤ n) :
    block n (i : ℤ) = some (decide (i < n)) := by
  rw [block, tapeOfList_ofNat]
  by_cases h : i < n
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [show i = n by omega]
    simp

private theorem sign_cases (d : SignType) : d = -1 ∨ d = 0 ∨ d = 1 := by
  cases d <;> decide

private theorem simulateBlock_inside {q : Fin s} {a a' : Option Bool}
    {u : Fin (k + 1) → Option Bool} {v : Fin 4 → Option Bool} (h2 : v 2 = some false)
    (h0 : a' = v 0) :
    simulateBlock M q a u v = act 0 (M.transition q a' u).workTapes
      ![(none, if (a' = some false ∧ (M.transition q a' u).inputTape = 1) ∨
          (a' = none ∧ (M.transition q a' u).inputTape = -1) then 0
          else (M.transition q a' u).inputTape), stay,
        (none, if a' = some false ∧ (M.transition q a' u).inputTape = 1 then 1 else 0), stay]
      (M.transition q a' u).output ((M.transition q a' u).state.map (Fin.castAdd 6)) := by
  subst h0
  rw [simulateBlock, ite_eq_left h2]

private theorem simulateBlock_outside {q : Fin s} {a a' : Option Bool}
    {u : Fin (k + 1) → Option Bool} {v : Fin 4 → Option Bool} (h2 : v 2 ≠ some false)
    (h0 : a' = a) :
    simulateBlock M q a u v = act (if v 2 = some true ∧ (M.transition q a' u).inputTape = -1 then 0
        else (M.transition q a' u).inputTape) (M.transition q a' u).workTapes
      ![stay, stay, (none, if a' = none ∧ (M.transition q a' u).inputTape = 1 then 0
        else (M.transition q a' u).inputTape), stay]
      (M.transition q a' u).output ((M.transition q a' u).state.map (Fin.castAdd 6)) := by
  subst h0
  rw [simulateBlock, ite_eq_right h2]

private theorem step_blockCfg {m n : ℕ} {y : List Bool}
    {c : Cfg (k + 1) Bool (Fin s) (List.replicate n true ++ false :: y)}
    (hm : X.length + 1 = m + y.length) (hm0 : 0 < m) (hX : ∀ j, X[m - 1 + j]? = y[j]?) :
    MultiTapeTM.stepWith (expanded M).transition (blockCfg X m n c) =
      blockCfg X m n (MultiTapeTM.stepWith M.transition c) := by
  cases hq : c.state with
  | none =>
    have h1 : MultiTapeTM.stepWith M.transition c = c := by simp [MultiTapeTM.stepWith, hq]
    have h2 : (blockCfg X m n c).state = none := by simp [blockCfg, cfg, hq]
    rw [h1, MultiTapeTM.stepWith, h2]
  | some q =>
    have hlt := c.inputPos.isLt
    have hlen : (List.replicate n true ++ false :: y).length = n + 1 + y.length := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      ring
    have hread : (fun j ↦ c.workTapes j (c.workTapePos j)) = c.workTapeSymbols := rfl
    rw [stepWith_some hq]
    by_cases hv : c.inputPos.val ≤ n + 1
    · have hsym := inputSymbol_block hv
      rw [blockCfg_of_le hv, hq]
      refine step_simulateBlock.trans ?_
      rw [hread]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (simulateBlock_inside (by
        change twoFlags (-1) = some false
        simp [twoFlags]) hsym)) ?_
      obtain ⟨hfalse, hnone⟩ : (c.inputSymbol = some false ↔ c.inputPos.val = n + 1) ∧
          (c.inputSymbol = none ↔ c.inputPos.val = 0) := by
        rw [hsym]
        cases hp : c.inputPos.val with
        | zero =>
          simp [block, show tapeOfList (List.replicate n true ++ [false]) (-1) = none from rfl]
        | succ i =>
          rw [show ((i + 1 : ℕ) : ℤ) - 1 = i by push_cast; ring, block_natCast (by omega)]
          simp
          omega
      simp only [hfalse, hnone]
      generalize M.transition q c.inputSymbol c.workTapeSymbols = b
      have hpos : (((b.apply c).inputPos.val : ℕ) : ℤ) =
          min (n + 1 + y.length + 1 : ℤ) (max 0 ((c.inputPos.val : ℤ) + b.inputTape)) := by
        have := val_moveInputPos_eq c.inputPos b.inputTape
        simp only [Action.apply_inputPos]
        omega
      have hT : ∀ j, writeTape (b.workTapes j).1 (c.workTapes j) (c.workTapePos j) =
          (b.apply c).workTapes j := fun j ↦ by
        cases h : (b.workTapes j).1 <;> simp [writeTape, Action.apply, h]
      by_cases hc : c.inputPos.val = n + 1 ∧ b.inputTape = 1
      · have hnew : (b.apply c).inputPos.val = n + 2 := by
          rw [hc.2, SignType.coe_one] at hpos
          omega
        rw [blockCfg_of_lt (by omega)]
        simp only [hc, true_and, true_or, ite_true, hnew]
        exact act_apply (by simp) hT (fun _ ↦ rfl) (forall_four rfl rfl rfl rfl)
          (forall_four (by simp) (by simp) (by simp) (by simp)) rfl
      · have hnew : (b.apply c).inputPos.val ≤ n + 1 := by
          rcases sign_cases b.inputTape with hd | hd | hd <;>
            rw [hd] at hpos hc <;>
            simp only [SignType.coe_neg_one, SignType.coe_one, SignType.coe_zero,
              and_true] at hpos hc
          all_goals omega
        rw [blockCfg_of_le hnew]
        simp only [hc, false_or, ite_false]
        refine act_apply (moveInputPos_zero _) hT (fun _ ↦ rfl) (forall_four rfl rfl rfl rfl)
          (forall_four ?_ (by simp) (by simp) (by simp)) rfl
        change (c.inputPos.val : ℤ) - 1 + ((if c.inputPos.val = 0 ∧ b.inputTape = -1 then 0
          else b.inputTape : SignType) : ℤ) = ((b.apply c).inputPos.val : ℤ) - 1
        generalize (b.apply c).inputPos.val = v' at hpos hnew ⊢
        rcases sign_cases b.inputTape with hd | hd | hd <;> rw [hd] at hpos ⊢
        · by_cases h0 : c.inputPos.val = 0
          · simp only [h0, and_self, ite_true, SignType.coe_zero, SignType.coe_neg_one] at hpos ⊢
            omega
          · simp only [h0, false_and, ite_false, SignType.coe_neg_one] at hpos ⊢
            omega
        · simp only [show (0 : SignType) ≠ -1 by decide, and_false, ite_false,
            SignType.coe_zero] at hpos ⊢
          omega
        · simp only [show (1 : SignType) ≠ -1 by decide, and_false, ite_false,
            SignType.coe_one] at hpos ⊢
          omega
    · have ha : (cfg X (some (Fin.castAdd 6 q)) (headAt X (m + (c.inputPos.val - (n + 2))))
          c.workTapes c.workTapePos ![block n, marks 0, twoFlags, marks 0]
          ![(n : ℤ), 0, (c.inputPos.val : ℤ) - (n + 2), 0] c.output).inputSymbol =
            y[c.inputPos.val - (n + 2)]? := by
        rw [show m + (c.inputPos.val - (n + 2)) = m - 1 + (c.inputPos.val - (n + 2)) + 1 by omega,
          inputSymbol_cfg, hX]
      have hsym : c.inputSymbol = y[c.inputPos.val - (n + 2)]? := by
        by_cases h1 : c.inputPos.val = n + 1 + y.length + 1
        · rw [inputSymbol_eq_none_of_boundary (Or.inr (by omega)), List.getElem?_eq_none (by omega)]
        · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega),
            ← List.getElem?_eq_getElem, List.getElem?_append_right (by simp; omega)]
          simp only [List.length_replicate]
          rw [show c.inputPos.val - 1 - n = c.inputPos.val - (n + 2) + 1 by omega,
            List.getElem?_cons_succ]
      have hnone : c.inputSymbol = none ↔ c.inputPos.val = n + 2 + y.length := by
        rw [hsym, List.getElem?_eq_none_iff]
        omega
      have hflag : twoFlags ((c.inputPos.val : ℤ) - (n + 2)) = some true ↔
          c.inputPos.val = n + 2 := by
        obtain ⟨i, hi⟩ : ∃ i, c.inputPos.val = n + 2 + i := ⟨c.inputPos.val - (n + 2), by omega⟩
        rw [hi, show ((n + 2 + i : ℕ) : ℤ) - (n + 2) = i by push_cast; ring, twoFlags,
          Function.update_of_ne (by omega)]
        by_cases h0 : i = 0 <;> simp [flag, h0]
      have hflag' : twoFlags ((c.inputPos.val : ℤ) - (n + 2)) ≠ some false := by
        rw [twoFlags, Function.update_of_ne (by omega)]
        by_cases h0 : (c.inputPos.val : ℤ) - (n + 2) = 0 <;> simp [flag, h0]
      rw [blockCfg_of_lt (by omega), hq]
      refine step_simulateBlock.trans ?_
      rw [hread]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _)
        (simulateBlock_outside hflag' (hsym.trans ha.symm))) ?_
      change (act (if twoFlags ((c.inputPos.val : ℤ) - (n + 2)) = some true ∧ _ then 0 else _)
        _ _ _ _).apply _ = _
      simp only [hflag, hnone]
      generalize M.transition q c.inputSymbol c.workTapeSymbols = b
      have hpos : (((b.apply c).inputPos.val : ℕ) : ℤ) =
          min (n + 1 + y.length + 1 : ℤ) (max 0 ((c.inputPos.val : ℤ) + b.inputTape)) := by
        have := val_moveInputPos_eq c.inputPos b.inputTape
        simp only [Action.apply_inputPos]
        omega
      have hT : ∀ j, writeTape (b.workTapes j).1 (c.workTapes j) (c.workTapePos j) =
          (b.apply c).workTapes j := fun j ↦ by
        cases h : (b.workTapes j).1 <;> simp [writeTape, Action.apply, h]
      by_cases hc : c.inputPos.val = n + 2 ∧ b.inputTape = -1
      · have hnew : (b.apply c).inputPos.val = n + 1 := by
          rw [hc.2, SignType.coe_neg_one] at hpos
          omega
        rw [blockCfg_of_le (by omega)]
        simp only [hc, and_self, ite_true, hnew, show (-1 : SignType) ≠ 1 by decide, and_false,
          ite_false]
        exact act_apply (by simp) hT (fun _ ↦ rfl) (forall_four rfl rfl rfl rfl)
          (forall_four (by simp) (by simp) (by simp) (by simp)) rfl
      · have hnew : n + 1 < (b.apply c).inputPos.val := by
          rcases sign_cases b.inputTape with hd | hd | hd <;>
            rw [hd] at hpos hc <;>
            simp only [SignType.coe_neg_one, SignType.coe_one, SignType.coe_zero,
              and_true] at hpos hc
          all_goals omega
        rw [blockCfg_of_lt hnew]
        simp only [hc, ite_false]
        refine act_apply ?_ hT (fun _ ↦ rfl) (forall_four rfl rfl rfl rfl)
          (forall_four (by simp) (by simp) ?_ (by simp)) rfl
        · have hh := val_moveInputPos_eq (headAt X (m + (c.inputPos.val - (n + 2)))) b.inputTape
          generalize (b.apply c).inputPos.val = v' at hpos hnew ⊢
          apply Fin.ext
          simp only [headAt] at hh ⊢
          omega
        · change (c.inputPos.val : ℤ) - (n + 2) + ((if c.inputPos.val = n + 2 + y.length ∧
            b.inputTape = 1 then 0 else b.inputTape : SignType) : ℤ) =
              ((b.apply c).inputPos.val : ℤ) - (n + 2)
          generalize (b.apply c).inputPos.val = v' at hpos hnew ⊢
          rcases sign_cases b.inputTape with hd | hd | hd <;> rw [hd] at hpos ⊢
          · simp only [show (-1 : SignType) ≠ 1 by decide, and_false, ite_false,
              SignType.coe_neg_one] at hpos ⊢
            omega
          · simp only [show (0 : SignType) ≠ 1 by decide, and_false, ite_false,
              SignType.coe_zero] at hpos ⊢
            omega
          · by_cases h0 : c.inputPos.val = n + 2 + y.length
            · simp only [h0, and_self, ite_true, SignType.coe_zero, SignType.coe_one] at hpos ⊢
              omega
            · simp only [h0, false_and, ite_false, SignType.coe_one] at hpos ⊢
              omega

private theorem run_blockCfg {m n : ℕ} {y : List Bool} (r : ℤ → Bool)
    (hm : X.length + 1 = m + y.length) (hm0 : 0 < m) (hX : ∀ j, X[m - 1 + j]? = y[j]?) (i : ℕ) :
    (MultiTapeTM.stepWith (expanded M).transition)^[i]
        (blockCfg X m n (M.run (List.replicate n true ++ false :: y) r 0)) =
      blockCfg X m n (M.run (List.replicate n true ++ false :: y) r i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, step_blockCfg hm hm0 hX, run_succ]

end Expansion

private theorem readDigits_append (m : ℕ) (l : List Bool) (b : Bool) :
    readDigits m (l ++ [b]) = 2 * readDigits m l + b.toNat := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => exact ih _

/-- Every number has as many binary digits as its size says. -/
private theorem exists_readDigits (n : ℕ) :
    ∃ l : List Bool, l.length = Nat.size n ∧ readDigits 0 l = n := by
  induction n using Nat.binaryRec with
  | zero => exact ⟨[], by simp, rfl⟩
  | bit b n ih =>
    obtain ⟨l, hl, hn⟩ := ih
    by_cases h : Nat.bit b n = 0
    · exact ⟨[], by simp [h], by simp [readDigits, h]⟩
    · refine ⟨l ++ [b], by rw [Nat.size_bit h]; simp [hl], ?_⟩
      rw [readDigits_append, hn, Nat.bit_val]

/-- **Expanding a number in the input of a random-tape machine.** For every random-tape machine $M$
there is a random-tape machine $N$ such that for every natural number $n$ there is a binary word $b$
of length $2 \ell + 1$, where $\ell$ is the number of binary digits of $n$ (and $\ell = 0$ for
$n = 0$), with the following property. For all binary words $y$, $w$ and $z$ and all natural numbers
$t$ and $T \ge 4(n + t + 1)^2$: if $M$ prints $z$ within $t$ steps on the input $1^n 0 y$ with $w$
on its random tape, then $N$ prints $z$ within $T$ steps on the input $1^{|b|} 0 b y$ with the same
$w$ on its random tape. The bound on $T$ does not depend on the length of $y$.

Source: derived here. -/
theorem exists_expanded (M : RandomTapeTM k s) :
    ∃ N : RandomTapeTM (k + 4) (s + 6), ∀ n : ℕ, ∃ b : List Bool, b.length = 2 * Nat.size n + 1 ∧
      ∀ (y w z : List Bool) (t T : ℕ), 4 * (n + t + 1) ^ 2 ≤ T →
        M.printWithin (List.replicate n true ++ false :: y) w t = some z →
          N.printWithin (List.replicate b.length true ++ false :: (b ++ y)) w T = some z := by
  refine ⟨expanded M, fun n ↦ ?_⟩
  obtain ⟨l, hl, hn⟩ := exists_readDigits n
  have hb := length_digitWord l
  refine ⟨digitWord l, by rw [hb, hl], fun y w z t T hT hz ↦ ?_⟩
  set b := digitWord l with hbdef
  set X := List.replicate b.length true ++ false :: (b ++ y) with hX
  have h1 : ∀ j < b.length, X[j]? = some true := fun j hj ↦ by
    simp [hX, List.getElem?_append_left, hj]
  have h2 : X[b.length]? = some false := by simp [hX]
  have h3 : ∀ i, X[b.length + 1 + i]? = (b ++ y)[i]? := fun i ↦ by
    rw [hX, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show b.length + 1 + i - b.length = i + 1 by omega, List.getElem?_cons_succ]
  have hlast : ∀ (l y : List Bool), (digitWord l ++ y)[2 * l.length]? = some false := by
    intro l y
    induction l with
    | nil => rfl
    | cons b l ih => exact ih
  have h5 : X[b.length + 1 + 2 * l.length]? = some false := (h3 _).trans (hlast l y)
  have h6 : ∀ j, X[b.length + 1 + 2 * l.length + 1 + 1 - 1 + j]? = y[j]? := fun j ↦ by
    rw [show b.length + 1 + 2 * l.length + 1 + 1 - 1 + j =
      b.length + 1 + (b.length + j) by omega, h3, List.getElem?_append_right (by omega)]
    simp
  have hlen : X.length + 1 = b.length + 1 + 2 * l.length + 1 + 1 + y.length := by
    simp only [hX, List.length_append, List.length_replicate, List.length_cons]
    omega
  set r := randomWordTape w with hr
  set x := List.replicate n true ++ false :: y with hx
  have hinit : loadTape r (.init (expanded M).start X) =
      cfg X (some (Fin.natAdd s 0)) (headAt X 1) (M.run x r 0).workTapes (M.run x r 0).workTapePos
        ![marks 0, marks 0, marks 0, marks 0] ![0, 0, 0, 0] [] := by
    refine (init_withFour M r (x := x)).trans ?_
    congr 1
    · exact funext (forall_four (by simp [marks]) (by simp [marks]) (by simp [marks])
        (by simp [marks]))
    · exact funext (forall_four rfl rfl rfl rfl)
  obtain ⟨K, hK, hdigits⟩ := run_digits (M := M) (T := (M.run x r 0).workTapes)
    (P := (M.run x r 0).workTapePos) (o := []) (m := 0) l y h3
  rw [hn] at hK hdigits
  have hsim : cfg X (some (Fin.castAdd 6 M.start)) (headAt X (b.length + 1 + 2 * l.length + 1 + 1))
      (M.run x r 0).workTapes (M.run x r 0).workTapePos ![block n, marks 0, twoFlags, marks 0]
        ![0, 0, -1, 0] [] =
      blockCfg X (b.length + 1 + 2 * l.length + 1 + 1) n (M.run x r 0) := by
    have hpos : (M.run x r 0).inputPos.val = 1 := by simp [run, loadTape]
    rw [blockCfg_of_le (by omega), hpos]
    simp [run, loadTape]
  have hend := iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans
    (run_skip h1 le_rfl) (one_step (step_skip h2))) hdigits) (one_step (step_lastDigit h5)))
    ((run_rewindBlock le_rfl rfl).trans hsim)) (run_blockCfg r hlen (by omega) h6 t)
  replace hend := (congrArg _ hinit).trans hend
  obtain ⟨hz1, hz2⟩ := printWithin_eq_some_iff.1 hz
  have hsize : l.length ≤ n := by
    rw [hl, Nat.size_le]
    exact Nat.lt_two_pow_self
  have hle : b.length + 1 + K + 1 + (n + 1) + t ≤ T := by
    have := Nat.mul_le_mul_right (4 * n + 3) hsize
    nlinarith
  rw [printWithin_of_iterate hle hend (congrArg (Option.map (Fin.castAdd 6)) hz1)]
  exact congrArg some hz2

/-! ### Machines with eight further tapes

The sampler below adds eight work tapes to a machine and simulates it on its own tapes. -/

section EightTapes

variable {S : ℕ} {X : List Bool}

/-- An action: `u` on the tapes of the simulated machine, `a` on the eight further tapes. -/
private def act8 (d : SignType) (u : Fin (k + 1) → Option (Option Bool) × SignType)
    (a : Fin 8 → Option (Option Bool) × SignType) (o : Option Bool) (q : Option (Fin S)) :
    Action (k + 1 + 8) Bool (Fin S) :=
  ⟨d, Fin.append u a, o, q⟩

/-- The machine with eight further tapes whose table reads the two groups of tapes separately. -/
private def withEight (q₀ : Fin S)
    (tr : Fin S → Option Bool → (Fin (k + 1) → Option Bool) → (Fin 8 → Option Bool) →
      Action (k + 1 + 8) Bool (Fin S))
    (h : ∀ q a u v, ((tr q a u v).workTapes (Fin.castAdd 8 0)).1 = none) :
    RandomTapeTM (k + 8) S where
  start := q₀
  transition q a v := tr q a (fun j ↦ v (Fin.castAdd 8 j)) fun i ↦ v (Fin.natAdd (k + 1) i)
  readOnly _ _ _ := h _ _ _ _

private theorem act8_readOnly {d : SignType} {u : Fin (k + 1) → Option (Option Bool) × SignType}
    {a : Fin 8 → Option (Option Bool) × SignType} {o : Option Bool} {q : Option (Fin S)}
    (hu : (u 0).1 = none) : ((act8 d u a o q).workTapes (Fin.castAdd 8 0)).1 = none := by
  simpa [act8] using hu

/-- The configuration with the tapes `T` of the simulated machine and the eight further tapes `A`.
-/
private def cfg8 (X : List Bool) (q : Option (Fin S)) (p : Fin (X.length + 2))
    (T : Fin (k + 1) → ℤ → Option Bool) (P : Fin (k + 1) → ℤ) (A : Fin 8 → ℤ → Option Bool)
    (Q : Fin 8 → ℤ) (o : List Bool) : Cfg (k + 1 + 8) Bool (Fin S) X :=
  ⟨q, p, Fin.append T A, Fin.append P Q, o⟩

variable {q q' : Option (Fin S)} {p p' : Fin (X.length + 2)}
  {T T' : Fin (k + 1) → ℤ → Option Bool} {P P' : Fin (k + 1) → ℤ} {A A' : Fin 8 → ℤ → Option Bool}
  {Q Q' : Fin 8 → ℤ} {o o' : List Bool}

private theorem inputSymbol_cfg8 {i : ℕ} :
    (cfg8 X q (headAt X (i + 1)) T P A Q o).inputSymbol = X[i]? := by
  by_cases h : i < X.length
  · rw [inputSymbolInner i (by simp [cfg8, headAt]; omega) h, List.getElem?_eq_getElem h]
  · rw [inputSymbol_eq_none_of_boundary (Or.inr (by simp [cfg8, headAt]; omega)),
      List.getElem?_eq_none (by omega)]

/-- An action on a configuration, tape by tape. -/
private theorem act8_apply {d : SignType} {u : Fin (k + 1) → Option (Option Bool) × SignType}
    {a : Fin 8 → Option (Option Bool) × SignType} {e : Option Bool}
    (hp : moveInputPos p d = p') (hT : ∀ j, writeTape (u j).1 (T j) (P j) = T' j)
    (hP : ∀ j, P j + (u j).2 = P' j) (hA : ∀ j, writeTape (a j).1 (A j) (Q j) = A' j)
    (hQ : ∀ j, Q j + (a j).2 = Q' j) (ho : o ++ e.toList = o') :
    (act8 d u a e q').apply (cfg8 X q p T P A Q o) = cfg8 X q' p' T' P' A' Q' o' := by
  refine Cfg.ext rfl hp (funext fun j ↦ ?_) (funext fun j ↦ ?_) ho <;>
    induction j using Fin.addCases with
    | left j =>
      first
      | simp [act8, cfg8, ← hP]; done
      | cases h : (u j).1 <;> simp [act8, cfg8, ← hT, writeTape, h]
    | right j =>
      first
      | simp [act8, cfg8, ← hQ]; done
      | cases h : (a j).1 <;> simp [act8, cfg8, ← hA, writeTape, h]

private theorem forall_eight {p : Fin 8 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3)
    (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) : ∀ j, p j := by
  intro j
  fin_cases j <;> assumption

private theorem step_cfg8 {q₀ q : Fin S}
    {tr : Fin S → Option Bool → (Fin (k + 1) → Option Bool) → (Fin 8 → Option Bool) →
      Action (k + 1 + 8) Bool (Fin S)}
    {h : ∀ q a u v, ((tr q a u v).workTapes (Fin.castAdd 8 0)).1 = none} :
    MultiTapeTM.stepWith (withEight q₀ tr h).transition (cfg8 X (some q) p T P A Q o) =
      (tr q (cfg8 X (some q) p T P A Q o).inputSymbol (fun j ↦ T j (P j)) fun i ↦ A i (Q i)).apply
        (cfg8 X (some q) p T P A Q o) := by
  rw [stepWith_some (q := q) rfl]
  simp only [withEight]
  congr 2 <;> funext i <;> simp [cfg8, Cfg.workTapeSymbols]

/-- The start of a machine with eight further tapes, in terms of the start of the machine `M`. -/
private theorem init_withEight (M : RandomTapeTM k s) {x : List Bool} (r : ℤ → Bool) {q₀ : Fin S}
    {tr : Fin S → Option Bool → (Fin (k + 1) → Option Bool) → (Fin 8 → Option Bool) →
      Action (k + 1 + 8) Bool (Fin S)}
    {h : ∀ q a u v, ((tr q a u v).workTapes (Fin.castAdd 8 0)).1 = none} :
    loadTape r (.init (withEight q₀ tr h).start X) =
      cfg8 X (some q₀) (headAt X 1) (M.run x r 0).workTapes (M.run x r 0).workTapePos
        (fun _ _ ↦ none) (fun _ ↦ 0) [] := by
  have hrun : M.run x r 0 = loadTape r (.init M.start x) := rfl
  rw [hrun]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · apply Fin.ext
    simp [loadTape, cfg8, headAt]
  · refine eq_append (m := k + 1) (n := 8) (u := (loadTape r (.init M.start x)).workTapes)
      (v := fun _ _ ↦ none) (fun j ↦ ?_) fun j ↦ ?_
    · by_cases hj : j = 0
      · subst hj
        have e₁ : (loadTape r (.init (withEight q₀ tr h).start X)).workTapes
            (0 : Fin (k + 8 + 1)) = fun i ↦ some (r i) := by simp [loadTape]
        have e₂ : (loadTape r (.init M.start x)).workTapes (0 : Fin (k + 1)) =
            fun i ↦ some (r i) := by simp [loadTape]
        exact e₁.trans e₂.symm
      · have hj' : (Fin.castAdd 8 j : Fin (k + 1 + 8)) ≠ (0 : Fin (k + 8 + 1)) := fun h ↦
          hj (Fin.ext (by simpa using congrArg Fin.val h))
        have e₂ : (loadTape r (.init M.start x)).workTapes j = fun _ ↦ none :=
          Function.update_of_ne hj _ _
        exact (Function.update_of_ne hj' _ _).trans e₂.symm
    · have hj' : (Fin.natAdd (k + 1) j : Fin (k + 1 + 8)) ≠ (0 : Fin (k + 8 + 1)) := fun h ↦ by
        have := congrArg Fin.val h
        simp at this
      exact Function.update_of_ne hj' _ _
  · exact eq_append (m := k + 1) (n := 8) (fun _ ↦ rfl) fun _ ↦ rfl

end EightTapes

/-! ### The sampler -/

/-- Appending a digit doubles the big-endian value and adds the digit. -/
private theorem ofBitsBE_concat (l : List Bool) (b : Bool) :
    Nat.ofBitsBE (l ++ [b]) = 2 * Nat.ofBitsBE l + b.toNat := by
  have h0 : Nat.ofBitsBE [] = 0 := rfl
  rw [Nat.ofBitsBE_append, Nat.ofBitsBE_cons, h0]
  simp only [List.length_singleton, List.length_nil, pow_one, pow_zero, mul_one, add_zero]
  ring

/-- A random-tape move on the tapes of the simulated machine. -/
private def rmove (d : SignType) : Fin (k + 1) → Option (Option Bool) × SignType :=
  Function.update (fun _ ↦ stay) 0 (none, d)

/-- A mark written, then a move. -/
private abbrev wmark (d : SignType) : Option (Option Bool) × SignType := (some (some true), d)

/-- The control states of the sampler. -/
private def controlS (M : RandomTapeTM k s) (q : Fin 31) (a : Option Bool)
    (u : Fin (k + 1) → Option Bool) (v : Fin 8 → Option Bool) :
    Action (k + 1 + 8) Bool (Fin (s + 31)) :=
  match q with
  | 0 => if a = some true
      then act8 1 (fun _ ↦ stay) ![wmark 1, wmark 1, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 0))
      else act8 1 (fun _ ↦ stay) ![(none, -1), (none, -1), stay, (none, -1), stay, stay, stay, stay]
        none (some (Fin.natAdd s 1))
  | 1 => if a = some true
      then act8 1 (fun _ ↦ stay) ![stay, stay, stay, stay, wmark 1, stay, stay, stay] none
        (some (Fin.natAdd s 1))
      else act8 1 (fun _ ↦ stay) ![stay, stay, stay, stay, (none, -1), stay, stay, stay] none
        (some (Fin.natAdd s 2))
  | 2 => if v 4 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 3))
      else act8 0 (rmove 1) ![stay, stay, stay, stay, (none, -1), stay, stay, stay] none
        (some (Fin.natAdd s 2))
  | 3 => if v 1 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 12))
      else act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 4))
  | 4 => if v 1 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 6))
      else act8 0 (fun _ ↦ stay) ![stay, (some none, -1), stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 5))
  | 5 => if v 1 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 6))
      else act8 0 (fun _ ↦ stay) ![stay, (some none, -1), wmark 1, stay, stay, stay, stay,
          stay] none
        (some (Fin.natAdd s 4))
  | 6 => act8 0 (fun _ ↦ stay) ![stay, (none, 1), (none, -1), stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 7))
  | 7 => if v 2 = none
      then act8 0 (fun _ ↦ stay) ![stay, (none, -1), (none, 1), stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 8))
      else act8 0 (fun _ ↦ stay) ![stay, wmark 1, (some none, -1), stay, stay, stay, stay,
          stay] none
        (some (Fin.natAdd s 7))
  | 8 => if v 3 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 10))
      else act8 0 (fun _ ↦ stay) ![stay, stay, wmark 1, (some none, -1), stay, stay, stay,
          stay] none
        (some (Fin.natAdd s 9))
  | 9 => act8 0 (fun _ ↦ stay) ![stay, stay, wmark 1, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 8))
  | 10 => act8 0 (fun _ ↦ stay) ![stay, stay, (none, -1), (none, 1), stay, stay, stay, stay] none
        (some (Fin.natAdd s 11))
  | 11 => if v 2 = none
      then act8 0 (rmove 1) ![stay, stay, (none, 1),
        if u 0 = some true then wmark 0 else (none, -1), stay, wmark 1, stay, stay] none
        (some (Fin.natAdd s 3))
      else act8 0 (fun _ ↦ stay) ![stay, stay, (some none, -1), wmark 1, stay, stay, stay,
          stay] none
        (some (Fin.natAdd s 11))
  | 12 => if v 3 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, (none, 1), (none, 1), stay, stay,
        (some (some false), 1), stay] none (some (Fin.natAdd s 13))
      else act8 0 (fun _ ↦ stay) ![stay, stay, (none, 1), (none, -1), stay, stay, wmark 1,
          stay] none
        (some (Fin.natAdd s 12))
  | 13 => if v 3 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 14))
      else act8 0 (rmove 1) ![stay, stay, (none, 1), (none, 1), stay, wmark 1, (some (u 0), 1),
          stay]
        none (some (Fin.natAdd s 13))
  | 14 => act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, (none, -1), stay, stay] none
        (some (Fin.natAdd s 15))
  | 15 => if v 5 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 16))
      else act8 0 (rmove (-1)) ![stay, stay, stay, stay, stay, (none, -1), stay, stay] none
        (some (Fin.natAdd s 15))
  | 16 => act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, (none, 1), stay, stay, stay] none
        (some (Fin.natAdd s 17))
  | 17 => if v 4 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, (none, -1), stay, stay, stay] none
        (some (Fin.natAdd s 18))
      else act8 0 (rmove (-1)) ![stay, stay, stay, stay, (none, 1), stay, stay, stay] none
        (some (Fin.natAdd s 17))
  | 18 => act8 0 (fun _ ↦ stay) ![stay, (none, 1), stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 19))
  | 19 => act8 0 (fun _ ↦ stay) ![stay, wmark (-1), stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 20))
  | 20 => act8 0 (fun _ ↦ stay) ![stay, (some (some false), 0), stay, stay, stay, stay, stay, stay]
        none (some (Fin.natAdd s 21))
  | 21 => act8 0 (fun _ ↦ stay) ![stay, stay, (none, -1), stay, stay, stay, (none, -1), stay] none
        (some (Fin.natAdd s 22))
  | 22 => act8 0 (fun _ ↦ stay) ![stay, stay, wmark (-1), stay, stay, stay, (none, -1), stay] none
        (some (Fin.natAdd s 23))
  | 23 => if v 6 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, (none, 1), stay, stay, stay, (none, 1), stay] none
        (some (Fin.castAdd 31 M.start))
      else act8 0 (fun _ ↦ stay) ![stay, stay, (none, -1), stay, stay, stay, (none, -1), stay] none
        (some (Fin.natAdd s 23))
  | 24 => act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, (none, -1)] none
        (some (Fin.natAdd s 25))
  | 25 => if v 0 = none
      then act8 0 (fun _ ↦ stay) ![(none, 1), stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 26))
      else if v 7 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 27))
      else act8 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay, stay, stay, stay, (none, -1)] none
        (some (Fin.natAdd s 25))
  | 26 => if v 0 = none
      then act8 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 28))
      else act8 0 (fun _ ↦ stay) ![(none, 1), stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 26))
  | 27 => if v 0 = none
      then act8 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 30))
      else act8 0 (fun _ ↦ stay) ![(none, 1), stay, stay, stay, stay, stay, stay, stay] none
        (some (Fin.natAdd s 27))
  | 28 => if v 7 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, (none, 1)] none
        (some (Fin.natAdd s 29))
      else act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, (none, -1)] none
        (some (Fin.natAdd s 28))
  | 29 => if v 0 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none none
      else act8 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay, stay, stay, stay, (none, 1)]
        (some ((v 7).getD false)) (some (Fin.natAdd s 29))
  | 30 => if v 0 = none
      then act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none none
      else act8 0 (fun _ ↦ stay) ![(none, -1), stay, stay, stay, stay, stay, stay, stay]
        (some false) (some (Fin.natAdd s 30))
  | ⟨_ + 31, h⟩ => absurd h (by omega)

/-- One step of the simulated machine in the state `q`. The tape `v 1` holds a mark `0` on the
cell `-1`, read while the simulated input head is on the word on the tape `v 6`, and a mark `1` on
the cell `0`, read when it is on the first letter after that word. The tape `v 2` marks the last
letter of the word on the tape `v 6`. -/
private def simulateS (M : RandomTapeTM k s) (q : Fin s) (a : Option Bool)
    (u : Fin (k + 1) → Option Bool) (v : Fin 8 → Option Bool) :
    Action (k + 1 + 8) Bool (Fin (s + 31)) :=
  if v 4 = none then
    act8 0 (fun _ ↦ stay) ![stay, stay, stay, stay, stay, stay, stay, stay] none
      (some (Fin.natAdd s 29))
  else if v 1 = some false then
    let b := M.transition q (v 6) u
    let d : SignType :=
      if (v 6 = none ∧ b.inputTape = -1) ∨ (v 2 = some true ∧ b.inputTape = 1) then 0
      else b.inputTape
    act8 0 b.workTapes ![stay, (none, if v 2 = some true ∧ b.inputTape = 1 then 1 else 0),
      (none, d), stay, (none, -1), stay, (none, d), bufferAct b.output] none
      (some (b.state.elim (Fin.natAdd s 24) (Fin.castAdd 31)))
  else
    let b := M.transition q a u
    let d : SignType :=
      if (v 1 = some true ∧ b.inputTape = -1) ∨ (a = none ∧ b.inputTape = 1) then 0
      else b.inputTape
    act8 d b.workTapes ![stay, (none, if v 1 = some true ∧ b.inputTape = -1 then -1 else d),
      stay, stay, (none, -1), stay, stay, bufferAct b.output] none
      (some (b.state.elim (Fin.natAdd s 24) (Fin.castAdd 31)))

/-- The sampler for `M`: it reads `1^n` and `1^t`, draws a number `k` below `2^m` from `m` random
bits, where `m` is the number of binary digits of `n`, copies `k` further random bits `p`, and runs
`M` for at most `t` steps on the input `1^k 0 p` followed by the rest of its own input, with the
first `t` random bits as the random tape of `M`; then it prints the first `n` bits of the output of
`M`, or `0^n`. -/
private def sampler (M : RandomTapeTM k s) : RandomTapeTM (k + 8) (s + 31) :=
  withEight (Fin.natAdd s 0)
    (fun q a u v ↦ Fin.addCases (motive := fun _ ↦ Action (k + 1 + 8) Bool (Fin (s + 31)))
      (fun q ↦ simulateS M q a u v) (fun q ↦ controlS M q a u v) q)
    fun q a u v ↦ by
      induction q using Fin.addCases with
      | left q =>
        simp only [Fin.addCases_left, simulateS]
        split
        · exact act8_readOnly rfl
        · split
          · exact act8_readOnly (M.readOnly ..)
          · exact act8_readOnly (M.readOnly ..)
      | right q =>
        simp only [Fin.addCases_right]
        fin_cases q <;> simp only [controlS] <;> (try split_ifs) <;>
          exact act8_readOnly (by simp [rmove])

section SamplerRuns

variable {M : RandomTapeTM k s} {X : List Bool}

private theorem step_controlS {q : Fin 31} {p : Fin (X.length + 2)}
    {T : Fin (k + 1) → ℤ → Option Bool} {P : Fin (k + 1) → ℤ} {A : Fin 8 → ℤ → Option Bool}
    {Q : Fin 8 → ℤ} {o : List Bool} :
    MultiTapeTM.stepWith (sampler M).transition (cfg8 X (some (Fin.natAdd s q)) p T P A Q o) =
      (controlS M q (cfg8 (k := k) X (some (Fin.natAdd s q)) p T P A Q o).inputSymbol
        (fun j ↦ T j (P j)) fun i ↦ A i (Q i)).apply
          (cfg8 X (some (Fin.natAdd s q)) p T P A Q o) :=
  step_cfg8.trans (by simp only [Fin.addCases_right])

private theorem step_simulateS {q : Fin s} {p : Fin (X.length + 2)}
    {T : Fin (k + 1) → ℤ → Option Bool} {P : Fin (k + 1) → ℤ} {A : Fin 8 → ℤ → Option Bool}
    {Q : Fin 8 → ℤ} {o : List Bool} :
    MultiTapeTM.stepWith (sampler M).transition (cfg8 X (some (Fin.castAdd 31 q)) p T P A Q o) =
      (simulateS M q (cfg8 (k := k) X (some (Fin.castAdd 31 q)) p T P A Q o).inputSymbol
        (fun j ↦ T j (P j)) fun i ↦ A i (Q i)).apply
          (cfg8 X (some (Fin.castAdd 31 q)) p T P A Q o) :=
  step_cfg8.trans (by simp only [Fin.addCases_left])

/-- The head positions on the tapes of the simulated machine: `z` on the random tape, `0` on the
others. -/
private def rpos (z : ℤ) : Fin (k + 1) → ℤ := Function.update (fun _ ↦ 0) 0 z

private theorem rpos_move (z : ℤ) (d : SignType) (j : Fin (k + 1)) :
    rpos z j + (rmove d j).2 = rpos (z + d) j := by
  by_cases hj : j = 0
  · subst hj
    simp [rpos, rmove]
  · simp [rpos, rmove, hj]

private theorem rmove_tape (d : SignType) (T : Fin (k + 1) → ℤ → Option Bool) (P : Fin (k + 1) → ℤ)
    (j : Fin (k + 1)) : writeTape (rmove d j).1 (T j) (P j) = T j := by
  by_cases hj : j = 0
  · subst hj
    simp [rmove, writeTape]
  · simp [rmove, writeTape, hj]

variable {T : Fin (k + 1) → ℤ → Option Bool} {P : Fin (k + 1) → ℤ}

/-- Reading `1^n` onto two tapes. -/
private theorem run_readS {n i : ℕ} (hX : ∀ j < n, X[j]? = some true) (hi : i ≤ n) :
    (MultiTapeTM.stepWith (sampler M).transition)^[i]
        (cfg8 X (some (Fin.natAdd s 0)) (headAt X 1) T P (fun _ _ ↦ none) (fun _ ↦ 0) []) =
      cfg8 X (some (Fin.natAdd s 0)) (headAt X (i + 1)) T P
        ![marks i, marks i, marks 0, marks 0, marks 0, marks 0, marks 0, marks 0]
        ![i, i, 0, 0, 0, 0, 0, 0] [] := by
  induction i with
  | zero =>
    refine (Function.iterate_zero_apply _ _).trans ?_
    congr 1 <;> funext j <;> fin_cases j <;> simp [marks]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_controlS, inputSymbol_cfg8,
      hX i (by omega)]
    exact act8_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight (update_marks i) (update_marks i) rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl

private theorem step_readS {n : ℕ} (hX : X[n]? = some false) :
    MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 0)) (headAt X (n + 1)) T P
          ![marks n, marks n, marks 0, marks 0, marks 0, marks 0, marks 0, marks 0]
          ![n, n, 0, 0, 0, 0, 0, 0] []) =
      cfg8 X (some (Fin.natAdd s 1)) (headAt X (n + 1 + 1)) T P
        ![marks n, marks n, marks 0, marks 0, marks 0, marks 0, marks 0, marks 0]
        ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, 0, 0, 0, 0] [] := by
  rw [step_controlS, inputSymbol_cfg8, hX]
  exact act8_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg]) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)) rfl

/-- Reading `1^t` onto the clock. -/
private theorem run_readClockS {n t i : ℕ} (hX : ∀ j < t, X[n + 1 + j]? = some true) (hi : i ≤ t) :
    (MultiTapeTM.stepWith (sampler M).transition)^[i]
        (cfg8 X (some (Fin.natAdd s 1)) (headAt X (n + 1 + 1)) T P
          ![marks n, marks n, marks 0, marks 0, marks 0, marks 0, marks 0, marks 0]
          ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, 0, 0, 0, 0] []) =
      cfg8 X (some (Fin.natAdd s 1)) (headAt X (n + 1 + i + 1)) T P
        ![marks n, marks n, marks 0, marks 0, marks i, marks 0, marks 0, marks 0]
        ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, i, 0, 0, 0] [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_controlS, inputSymbol_cfg8,
      hX i (by omega)]
    exact act8_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl (update_marks i) rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl

private theorem step_readClockS {n t : ℕ} (hX : X[n + 1 + t]? = some false) :
    MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 1)) (headAt X (n + 1 + t + 1)) T P
          ![marks n, marks n, marks 0, marks 0, marks t, marks 0, marks 0, marks 0]
          ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, t, 0, 0, 0] []) =
      cfg8 X (some (Fin.natAdd s 2)) (headAt X (n + 1 + t + 1 + 1)) T P
        ![marks n, marks n, marks 0, marks 0, marks t, marks 0, marks 0, marks 0]
        ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, (t : ℤ) - 1, 0, 0, 0] [] := by
  rw [step_controlS, inputSymbol_cfg8, hX]
  exact act8_apply (move_headAt _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp [sub_eq_add_neg]) (by simp)
      (by simp) (by simp)) rfl

/-- Moving the random head over the first `t` cells, with the clock. -/
private theorem run_skipS {t i : ℕ} {p : Fin (X.length + 2)} {A : Fin 8 → ℤ → Option Bool}
    {Q : Fin 8 → ℤ} (hA : A 4 = marks t) (hi : i ≤ t) :
    (MultiTapeTM.stepWith (sampler M).transition)^[i]
        (cfg8 X (some (Fin.natAdd s 2)) p T (rpos 0) A (Function.update Q 4 ((t : ℤ) - 1)) []) =
      cfg8 X (some (Fin.natAdd s 2)) p T (rpos i) A (Function.update Q 4 ((t : ℤ) - 1 - i)) [] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_controlS]
    have h4 : A 4 ((t : ℤ) - 1 - i) ≠ none := by
      rw [hA, Ne, marks_eq_none_iff]
      omega
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _)
      (ite_eq_right (by simpa using h4))) ?_
    refine act8_apply (moveInputPos_zero _) (rmove_tape 1 T _) (fun j ↦ ?_)
      (fun j ↦ ?_) (fun j ↦ ?_) rfl
    · rw [rpos_move]
      simp
    · fin_cases j <;> rfl
    · fin_cases j <;> simp
      ring

variable {p : Fin (X.length + 2)} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℤ → Option Bool}
  {q₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ : ℤ} {n : ℕ} {S : ℤ → Option Bool}

/-- Halving the counter: `h` marks leave the counter and `h / 2` marks are added to the scratch
tape. -/
private theorem run_halveS (h c : ℕ) :
    (MultiTapeTM.stepWith (sampler M).transition)^[h + 1]
        (cfg8 X (some (Fin.natAdd s 4)) p T P ![a₀, marks h, marks c, a₃, a₄, a₅, a₆, a₇]
          ![q₀, (h : ℤ) - 1, c, q₃, q₄, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 6)) p T P ![a₀, marks 0, marks (c + h / 2), a₃, a₄, a₅, a₆, a₇]
        ![q₀, -1, (c + h / 2 : ℕ), q₃, q₄, q₅, q₆, q₇] [] := by
  induction h using Nat.strong_induction_on generalizing c with
  | _ h ih =>
    rcases h with _ | _ | h
    · have hz : marks 0 ((0 : ℕ) - 1 : ℤ) = none := marks_eq_none_iff.2 (Or.inl (by simp))
      rw [Function.iterate_one, step_controlS]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
      exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl rfl (by simp [writeTape]) rfl rfl rfl rfl rfl)
        (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp)) rfl
    · have h1 : marks 1 (((0 + 1 : ℕ) : ℤ) - 1) ≠ none := by
        rw [Ne, marks_eq_none_iff]; omega
      have h0 : marks 0 (-1) = none := marks_eq_none_iff.2 (Or.inl (by simp))
      have e1 : MultiTapeTM.stepWith (sampler M).transition
          (cfg8 X (some (Fin.natAdd s 4)) p T P ![a₀, marks (0 + 1), marks c, a₃, a₄, a₅, a₆, a₇]
            ![q₀, ((0 + 1 : ℕ) : ℤ) - 1, c, q₃, q₄, q₅, q₆, q₇] []) =
          cfg8 X (some (Fin.natAdd s 5)) p T P ![a₀, marks 0, marks c, a₃, a₄, a₅, a₆, a₇]
            ![q₀, -1, c, q₃, q₄, q₅, q₆, q₇] [] := by
        rw [step_controlS]
        refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right h1)) ?_
        refine act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
          (forall_eight rfl ?_ rfl rfl rfl rfl rfl rfl)
          (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)) rfl
        simpa [writeTape] using erase_marks 0
      rw [show 0 + 1 + 1 = 1 + 1 by rfl, Function.iterate_succ_apply, e1, Function.iterate_one,
        step_controlS]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left h0)) ?_
      exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl rfl (by simp [writeTape]) rfl rfl rfl rfl rfl)
        (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp)) rfl
    · have h1 : marks (h + 2) (((h + 1 + 1 : ℕ) : ℤ) - 1) ≠ none := by
        rw [Ne, marks_eq_none_iff]; omega
      have h2 : marks (h + 1) ((h : ℤ)) ≠ none := by
        rw [Ne, marks_eq_none_iff]; omega
      have e1 : MultiTapeTM.stepWith (sampler M).transition
          (cfg8 X (some (Fin.natAdd s 4)) p T P ![a₀, marks (h + 1 + 1), marks c, a₃, a₄, a₅, a₆,
              a₇]
            ![q₀, ((h + 1 + 1 : ℕ) : ℤ) - 1, c, q₃, q₄, q₅, q₆, q₇] []) =
          cfg8 X (some (Fin.natAdd s 5)) p T P ![a₀, marks (h + 1), marks c, a₃, a₄, a₅, a₆, a₇]
            ![q₀, (h : ℤ), c, q₃, q₄, q₅, q₆, q₇] [] := by
        rw [step_controlS]
        refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right h1)) ?_
        refine act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
          (forall_eight rfl ?_ rfl rfl rfl rfl rfl rfl)
          (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)) rfl
        have := erase_marks (h + 1)
        simp only [Nat.cast_add, Nat.cast_one] at this ⊢
        rw [show (h : ℤ) + 1 + 1 - 1 = (h : ℤ) + 1 by ring]
        exact this
      have e2 : MultiTapeTM.stepWith (sampler M).transition
          (cfg8 X (some (Fin.natAdd s 5)) p T P ![a₀, marks (h + 1), marks c, a₃, a₄, a₅, a₆, a₇]
            ![q₀, (h : ℤ), c, q₃, q₄, q₅, q₆, q₇] []) =
          cfg8 X (some (Fin.natAdd s 4)) p T P ![a₀, marks h, marks (c + 1), a₃, a₄, a₅, a₆, a₇]
            ![q₀, (h : ℤ) - 1, (c + 1 : ℕ), q₃, q₄, q₅, q₆, q₇] [] := by
        rw [step_controlS]
        refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right h2)) ?_
        exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
          (forall_eight rfl (erase_marks h) (update_marks c) rfl rfl rfl rfl rfl)
          (forall_eight (by simp) (by simp; ring) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)) rfl
      have := iterate_trans (iterate_trans (one_step e1) (one_step e2)) (ih h (by omega) (c + 1))
      rw [show 1 + 1 + (h + 1) = h + 1 + 1 + 1 by ring,
        show c + 1 + h / 2 = c + (h + 1 + 1) / 2 by omega] at this
      exact this

/-- Moving the scratch marks back to the counter. -/
private theorem run_backHS (a b : ℕ) :
    (MultiTapeTM.stepWith (sampler M).transition)^[b + 1]
        (cfg8 X (some (Fin.natAdd s 7)) p T P ![a₀, marks a, marks b, a₃, a₄, a₅, a₆, a₇]
          ![q₀, a, (b : ℤ) - 1, q₃, q₄, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 8)) p T P ![a₀, marks (a + b), marks 0, a₃, a₄, a₅, a₆, a₇]
        ![q₀, ((a + b : ℕ) : ℤ) - 1, 0, q₃, q₄, q₅, q₆, q₇] [] := by
  induction b generalizing a with
  | zero =>
    have hz : marks 0 (((0 : ℕ) : ℤ) - 1) = none := marks_eq_none_iff.2 (Or.inl (by simp))
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)) rfl
  | succ b ih =>
    have hz : marks (b + 1) (((b + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]; omega
    have e : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 7)) p T P ![a₀, marks a, marks (b + 1), a₃, a₄, a₅, a₆, a₇]
          ![q₀, a, ((b + 1 : ℕ) : ℤ) - 1, q₃, q₄, q₅, q₆, q₇] []) =
        cfg8 X (some (Fin.natAdd s 7)) p T P ![a₀, marks (a + 1), marks b, a₃, a₄, a₅, a₆, a₇]
          ![q₀, (a + 1 : ℕ), (b : ℤ) - 1, q₃, q₄, q₅, q₆, q₇] [] := by
      rw [step_controlS]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      refine act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl (update_marks a) ?_ rfl rfl rfl rfl rfl)
        (forall_eight (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp) (by simp)
          (by simp)) rfl
      have := erase_marks b
      change Function.update (marks (b + 1)) (((b + 1 : ℕ) : ℤ) - 1) none = marks b
      rw [show ((b + 1 : ℕ) : ℤ) - 1 = b by push_cast; ring]
      exact this
    have := iterate_trans (one_step e) (ih (a + 1))
    rw [show a + 1 + b = a + (b + 1) by ring, show 1 + (b + 1) = b + 1 + 1 by ring] at this
    exact this

/-- Doubling the value onto the scratch tape. -/
private theorem run_doubleS (v c : ℕ) :
    (MultiTapeTM.stepWith (sampler M).transition)^[2 * v + 1]
        (cfg8 X (some (Fin.natAdd s 8)) p T P ![a₀, a₁, marks c, marks v, a₄, a₅, a₆, a₇]
          ![q₀, q₁, c, (v : ℤ) - 1, q₄, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 10)) p T P ![a₀, a₁, marks (c + 2 * v), marks 0, a₄, a₅, a₆, a₇]
        ![q₀, q₁, (c + 2 * v : ℕ), -1, q₄, q₅, q₆, q₇] [] := by
  induction v generalizing c with
  | zero =>
    have hz : marks 0 (((0 : ℕ) : ℤ) - 1) = none := marks_eq_none_iff.2 (Or.inl (by simp))
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl (by simp [writeTape]) rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  | succ v ih =>
    have hz : marks (v + 1) (((v + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]; omega
    have e1 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 8)) p T P ![a₀, a₁, marks c, marks (v + 1), a₄, a₅, a₆, a₇]
          ![q₀, q₁, c, ((v + 1 : ℕ) : ℤ) - 1, q₄, q₅, q₆, q₇] []) =
        cfg8 X (some (Fin.natAdd s 9)) p T P ![a₀, a₁, marks (c + 1), marks v, a₄, a₅, a₆, a₇]
          ![q₀, q₁, (c + 1 : ℕ), (v : ℤ) - 1, q₄, q₅, q₆, q₇] [] := by
      rw [step_controlS]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      refine act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl rfl (update_marks c) ?_ rfl rfl rfl rfl)
        (forall_eight (by simp) (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp)
          (by simp)) rfl
      change Function.update (marks (v + 1)) (((v + 1 : ℕ) : ℤ) - 1) none = marks v
      rw [show ((v + 1 : ℕ) : ℤ) - 1 = v by push_cast; ring]
      exact erase_marks v
    have e2 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 9)) p T P ![a₀, a₁, marks (c + 1), marks v, a₄, a₅, a₆, a₇]
          ![q₀, q₁, (c + 1 : ℕ), (v : ℤ) - 1, q₄, q₅, q₆, q₇] []) =
        cfg8 X (some (Fin.natAdd s 8)) p T P ![a₀, a₁, marks (c + 2), marks v, a₄, a₅, a₆, a₇]
          ![q₀, q₁, (c + 2 : ℕ), (v : ℤ) - 1, q₄, q₅, q₆, q₇] [] := by
      rw [step_controlS]
      exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl rfl (update_marks (c + 1)) rfl rfl rfl rfl rfl)
        (forall_eight (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp) (by simp)
          (by simp)) rfl
    have := iterate_trans (iterate_trans (one_step e1) (one_step e2)) (ih (c + 2))
    rw [show 1 + 1 + (2 * v + 1) = 2 * (v + 1) + 1 by ring,
      show c + 2 + 2 * v = c + 2 * (v + 1) by ring] at this
    exact this

/-- Moving the doubled marks back to the value tape. -/
private theorem run_backVS (a b : ℕ) :
    (MultiTapeTM.stepWith (sampler M).transition)^[b]
        (cfg8 X (some (Fin.natAdd s 11)) p T P ![a₀, a₁, marks b, marks a, a₄, a₅, a₆, a₇]
          ![q₀, q₁, (b : ℤ) - 1, a, q₄, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 11)) p T P ![a₀, a₁, marks 0, marks (a + b), a₄, a₅, a₆, a₇]
        ![q₀, q₁, -1, (a + b : ℕ), q₄, q₅, q₆, q₇] [] := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have hz : marks (b + 1) (((b + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]; omega
    have e : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 11)) p T P ![a₀, a₁, marks (b + 1), marks a, a₄, a₅, a₆, a₇]
          ![q₀, q₁, ((b + 1 : ℕ) : ℤ) - 1, a, q₄, q₅, q₆, q₇] []) =
        cfg8 X (some (Fin.natAdd s 11)) p T P ![a₀, a₁, marks b, marks (a + 1), a₄, a₅, a₆, a₇]
          ![q₀, q₁, (b : ℤ) - 1, (a + 1 : ℕ), q₄, q₅, q₆, q₇] [] := by
      rw [step_controlS]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      refine act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl rfl ?_ (update_marks a) rfl rfl rfl rfl)
        (forall_eight (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp) (by simp)
          (by simp)) rfl
      change Function.update (marks (b + 1)) (((b + 1 : ℕ) : ℤ) - 1) none = marks b
      rw [show ((b + 1 : ℕ) : ℤ) - 1 = b by push_cast; ring]
      exact erase_marks b
    have := iterate_trans (one_step e) (ih (a + 1))
    rw [show a + 1 + b = a + (b + 1) by ring, show 1 + b = b + 1 by ring] at this
    exact this

/-- One iteration of the drawing loop: the counter is halved, the value doubled, and the next
random bit added to it. -/
private theorem run_drawIter {r : ℤ → Bool} (hT : T 0 = fun i ↦ some (r i)) {h v i : ℕ} {z : ℤ}
    (hh : 1 ≤ h) :
    (MultiTapeTM.stepWith (sampler M).transition)^[h + h / 2 + 4 * v + 7]
        (cfg8 X (some (Fin.natAdd s 3)) p T (rpos z)
          ![a₀, marks h, marks 0, marks v, a₄, marks i, a₆, a₇]
          ![q₀, (h : ℤ) - 1, 0, (v : ℤ) - 1, q₄, i, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 3)) p T (rpos (z + 1))
        ![a₀, marks (h / 2), marks 0, marks (2 * v + (r z).toNat), a₄, marks (i + 1), a₆, a₇]
        ![q₀, ((h / 2 : ℕ) : ℤ) - 1, 0, ((2 * v + (r z).toNat : ℕ) : ℤ) - 1, q₄, (i + 1 : ℕ), q₆,
          q₇] [] := by
  have hz : marks h ((h : ℤ) - 1) ≠ none := by
    rw [Ne, marks_eq_none_iff]; omega
  have e0 : MultiTapeTM.stepWith (sampler M).transition
      (cfg8 X (some (Fin.natAdd s 3)) p T (rpos z)
        ![a₀, marks h, marks 0, marks v, a₄, marks i, a₆, a₇]
        ![q₀, (h : ℤ) - 1, 0, (v : ℤ) - 1, q₄, i, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 4)) p T (rpos z)
        ![a₀, marks h, marks 0, marks v, a₄, marks i, a₆, a₇]
        ![q₀, (h : ℤ) - 1, ((0 : ℕ) : ℤ), (v : ℤ) - 1, q₄, i, q₆, q₇] [] := by
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  have e6 : MultiTapeTM.stepWith (sampler M).transition
      (cfg8 X (some (Fin.natAdd s 6)) p T (rpos z)
        ![a₀, marks 0, marks (0 + h / 2), marks v, a₄, marks i, a₆, a₇]
        ![q₀, -1, ((0 + h / 2 : ℕ) : ℤ), (v : ℤ) - 1, q₄, i, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 7)) p T (rpos z)
        ![a₀, marks 0, marks (h / 2), marks v, a₄, marks i, a₆, a₇]
        ![q₀, ((0 : ℕ) : ℤ), ((h / 2 : ℕ) : ℤ) - 1, (v : ℤ) - 1, q₄, i, q₆, q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl (by simp [writeTape]) rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp)
        (by simp) (by simp)) rfl
  have e10 : MultiTapeTM.stepWith (sampler M).transition
      (cfg8 X (some (Fin.natAdd s 10)) p T (rpos z)
        ![a₀, marks (0 + h / 2), marks (0 + 2 * v), marks 0, a₄, marks i, a₆, a₇]
        ![q₀, ((0 + h / 2 : ℕ) : ℤ) - 1, ((0 + 2 * v : ℕ) : ℤ), -1, q₄, i, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 11)) p T (rpos z)
        ![a₀, marks (h / 2), marks (2 * v), marks 0, a₄, marks i, a₆, a₇]
        ![q₀, ((h / 2 : ℕ) : ℤ) - 1, ((2 * v : ℕ) : ℤ) - 1, ((0 : ℕ) : ℤ), q₄, i, q₆, q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl (by simp [writeTape]) (by simp [writeTape]) rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp)
        (by simp) (by simp)) rfl
  have hb : marks 0 (-1) = none := marks_eq_none_iff.2 (Or.inl (by simp))
  have eb : MultiTapeTM.stepWith (sampler M).transition
      (cfg8 X (some (Fin.natAdd s 11)) p T (rpos z)
        ![a₀, marks (h / 2), marks 0, marks (0 + 2 * v), a₄, marks i, a₆, a₇]
        ![q₀, ((h / 2 : ℕ) : ℤ) - 1, -1, ((0 + 2 * v : ℕ) : ℤ), q₄, i, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 3)) p T (rpos (z + 1))
        ![a₀, marks (h / 2), marks 0, marks (2 * v + (r z).toNat), a₄, marks (i + 1), a₆, a₇]
        ![q₀, ((h / 2 : ℕ) : ℤ) - 1, 0, ((2 * v + (r z).toNat : ℕ) : ℤ) - 1, q₄, (i + 1 : ℕ), q₆,
          q₇] [] := by
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hb)) ?_
    have hu : T 0 (rpos (k := k) z 0) = some (r z) := by rw [hT]; simp [rpos]
    refine act8_apply (moveInputPos_zero _) (rmove_tape 1 T _) (fun j ↦ (rpos_move z 1 j).trans
      (by simp)) (forall_eight rfl rfl rfl ?_ rfl (update_marks i) rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) ?_ (by simp) (by simp) (by simp) (by simp)) rfl
    · simp only [hu]
      cases r z
      · simp [writeTape]
      · simpa [writeTape] using update_marks (2 * v)
    · simp only [hu]
      cases r z
      · simp only [Bool.toNat_false]
        simp
        ring
      · simp
  have := iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans
    (iterate_trans (one_step e0) (run_halveS h 0)) (one_step e6)) (run_backHS 0 (h / 2)))
    (run_doubleS v 0)) (one_step e10)) (iterate_trans (run_backVS 0 (2 * v)) (one_step eb))
  rw [show 1 + (h + 1) + 1 + (h / 2 + 1) + (2 * v + 1) + 1 + (2 * v + 1) =
    h + h / 2 + 4 * v + 7 by ring] at this
  simpa using this

/-- The `m` random bits on the cells `z, …, z + m - 1`. -/
private def bitsFrom (r : ℤ → Bool) (z : ℤ) (m : ℕ) : List Bool := List.ofFn fun i : Fin m ↦ r (z
    + i)

private theorem bitsFrom_succ (r : ℤ → Bool) (z : ℤ) (m : ℕ) :
    bitsFrom r z (m + 1) = bitsFrom r z m ++ [r (z + m)] := by
  simp only [bitsFrom, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

/-- The drawing loop, `j` iterations. -/
private theorem run_drawLoop {r : ℤ → Bool} (hT : T 0 = fun i ↦ some (r i)) {n : ℕ} {z : ℤ}
    {j : ℕ} (hj : j ≤ Nat.size n) :
    ∃ K ≤ j * (10 * n + 7), (MultiTapeTM.stepWith (sampler M).transition)^[K]
        (cfg8 X (some (Fin.natAdd s 3)) p T (rpos z)
          ![a₀, marks n, marks 0, marks 0, a₄, marks 0, a₆, a₇]
          ![q₀, (n : ℤ) - 1, 0, ((0 : ℕ) : ℤ) - 1, q₄, ((0 : ℕ) : ℤ), q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 3)) p T (rpos (z + j))
        ![a₀, marks (n / 2 ^ j), marks 0, marks (Nat.ofBitsBE (bitsFrom r z j)), a₄, marks j, a₆,
          a₇]
        ![q₀, ((n / 2 ^ j : ℕ) : ℤ) - 1, 0, ((Nat.ofBitsBE (bitsFrom r z j) : ℕ) : ℤ) - 1, q₄,
          (j : ℤ), q₆, q₇] [] := by
  induction j with
  | zero => exact ⟨0, Nat.zero_le _, by simp [bitsFrom]; rfl⟩
  | succ j ih =>
    obtain ⟨K, hK, hrun⟩ := ih (by omega)
    have hpos : 2 ^ j ≤ n := Nat.lt_size.1 (by omega)
    have hh : 1 ≤ n / 2 ^ j := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hpos)
    have hv : Nat.ofBitsBE (bitsFrom r z j) < 2 ^ j := by
      simpa [bitsFrom] using Nat.ofBitsBE_lt (bitsFrom r z j)
    have hstep := run_drawIter (M := M) (X := X) (p := p) (a₀ := a₀) (a₄ := a₄) (a₆ := a₆)
      (a₇ := a₇) (q₀ := q₀) (q₄ := q₄) (q₆ := q₆) (q₇ := q₇) hT (h := n / 2 ^ j)
      (v := Nat.ofBitsBE (bitsFrom r z j)) (i := j) (z := z + j) hh
    refine ⟨K + (n / 2 ^ j + n / 2 ^ j / 2 + 4 * Nat.ofBitsBE (bitsFrom r z j) + 7), ?_,
      (iterate_trans hrun hstep).trans ?_⟩
    · have h1 : n / 2 ^ j ≤ n := Nat.div_le_self n _
      have h2 : n / 2 ^ j / 2 ≤ n := (Nat.div_le_self _ 2).trans h1
      have h3 : Nat.ofBitsBE (bitsFrom r z j) ≤ n := by omega
      rw [Nat.add_mul, one_mul]
      omega
    · rw [Nat.div_div_eq_div_mul, ← pow_succ, bitsFrom_succ, ofBitsBE_concat]
      congr 2
      push_cast
      ring

/-- The end of the drawing loop. -/
private theorem step_drawEnd {z : ℤ} {v j : ℕ} :
    MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 3)) p T (rpos z)
          ![a₀, marks 0, marks 0, marks v, a₄, marks j, a₆, a₇]
          ![q₀, ((0 : ℕ) : ℤ) - 1, 0, (v : ℤ) - 1, q₄, (j : ℤ), q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 12)) p T (rpos z)
        ![a₀, marks 0, marks 0, marks v, a₄, marks j, a₆, a₇]
        ![q₀, ((0 : ℕ) : ℤ) - 1, 0, (v : ℤ) - 1, q₄, (j : ℤ), q₆, q₇] [] := by
  have hz : marks 0 (((0 : ℕ) : ℤ) - 1) = none := marks_eq_none_iff.2 (Or.inl (by simp))
  rw [step_controlS]
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
  exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)) rfl

/-- Writing `1^v` on the block tape. -/
private theorem run_onesS {z : ℤ} {v i : ℕ} (hi : i ≤ v) :
    (MultiTapeTM.stepWith (sampler M).transition)^[i]
        (cfg8 X (some (Fin.natAdd s 12)) p T (rpos z)
          ![a₀, a₁, a₂, marks v, a₄, a₅, marks 0, a₇]
          ![q₀, q₁, 0, (v : ℤ) - 1, q₄, q₅, 0, q₇] []) =
      cfg8 X (some (Fin.natAdd s 12)) p T (rpos z)
        ![a₀, a₁, a₂, marks v, a₄, a₅, marks i, a₇]
        ![q₀, q₁, (i : ℤ), (v : ℤ) - 1 - i, q₄, q₅, (i : ℤ), q₇] [] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_controlS]
    have hz : marks v ((v : ℤ) - 1 - i) ≠ none := by
      rw [Ne, marks_eq_none_iff]; omega
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl (update_marks i) rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp)
        (by simp)) rfl

/-- The `0` after `1^v`. -/
private theorem step_zeroS {z : ℤ} {v : ℕ} :
    MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 12)) p T (rpos z)
          ![a₀, a₁, a₂, marks v, a₄, a₅, marks v, a₇]
          ![q₀, q₁, (v : ℤ), (v : ℤ) - 1 - v, q₄, q₅, (v : ℤ), q₇] []) =
      cfg8 X (some (Fin.natAdd s 13)) p T (rpos z)
        ![a₀, a₁, a₂, marks v, a₄, a₅, tapeOfList (List.replicate v true ++ [false]), a₇]
        ![q₀, q₁, (v : ℤ) + 1, ((0 : ℕ) : ℤ), q₄, q₅, (v : ℤ) + 1, q₇] [] := by
  rw [step_controlS]
  have hz : marks v ((v : ℤ) - 1 - v) = none := by
    rw [marks_eq_none_iff]; omega
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
  refine act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl ?_ rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)) rfl
  change Function.update (marks v) (v : ℤ) (some false) = _
  rw [marks, tapeOfList_append_single, List.length_replicate]
  rfl

/-- Copying `v` random bits to the block tape. -/
private theorem run_copyS {r : ℤ → Bool} (hT : T 0 = fun i ↦ some (r i)) {R : ℤ} {v m i : ℕ}
    (hi : i ≤ v) :
    (MultiTapeTM.stepWith (sampler M).transition)^[i]
        (cfg8 X (some (Fin.natAdd s 13)) p T (rpos R)
          ![a₀, a₁, a₂, marks v, a₄, marks m, tapeOfList (List.replicate v true ++ [false]), a₇]
          ![q₀, q₁, (v : ℤ) + 1, ((0 : ℕ) : ℤ), q₄, (m : ℤ), (v : ℤ) + 1, q₇] []) =
      cfg8 X (some (Fin.natAdd s 13)) p T (rpos (R + i))
        ![a₀, a₁, a₂, marks v, a₄, marks (m + i),
          tapeOfList (List.replicate v true ++ false :: bitsFrom r R i), a₇]
        ![q₀, q₁, (v : ℤ) + 1 + i, (i : ℤ), q₄, ((m + i : ℕ) : ℤ), (v : ℤ) + 1 + i, q₇] [] := by
  induction i with
  | zero => simp [bitsFrom]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_controlS]
    have hz : marks v (i : ℤ) ≠ none := by
      rw [Ne, marks_eq_none_iff]; omega
    have hu : T 0 (rpos (k := k) (R + i) 0) = some (r (R + i)) := by rw [hT]; simp [rpos]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    refine act8_apply (moveInputPos_zero _) (rmove_tape 1 T _)
      (fun j ↦ (rpos_move (R + i) 1 j).trans (by
        rw [show R + (i : ℤ) + ((1 : SignType) : ℤ) = R + ((i + 1 : ℕ) : ℤ) by
          push_cast; simp only [SignType.coe_one]; ring]))
      (forall_eight rfl rfl rfl rfl rfl (update_marks (m + i)) ?_ rfl)
      (forall_eight (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp; ring)
        (by simp; ring) (by simp)) rfl
    simp only [hu]
    change Function.update (tapeOfList (List.replicate v true ++ false :: bitsFrom r R i))
      ((v : ℤ) + 1 + i) (some (r (R + i))) = _
    rw [bitsFrom_succ, show List.replicate v true ++ false :: (bitsFrom r R i ++ [r (R + i)]) =
      (List.replicate v true ++ false :: bitsFrom r R i) ++ [r (R + i)] by simp,
      tapeOfList_append_single]
    congr 1
    simp [bitsFrom]
    ring

/-- The end of the copy, and the first step back along the trail. -/
private theorem run_copyEndS {z : ℤ} {v L : ℕ} :
    (MultiTapeTM.stepWith (sampler M).transition)^[1 + 1]
        (cfg8 X (some (Fin.natAdd s 13)) p T (rpos z)
          ![a₀, a₁, a₂, marks v, a₄, marks L, a₆, a₇]
          ![q₀, q₁, q₂, (v : ℤ), q₄, (L : ℤ), q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 15)) p T (rpos z)
        ![a₀, a₁, a₂, marks v, a₄, marks L, a₆, a₇]
        ![q₀, q₁, q₂, (v : ℤ), q₄, (L : ℤ) - 1, q₆, q₇] [] := by
  have hz : marks v (v : ℤ) = none := marks_eq_none_iff.2 (Or.inr le_rfl)
  have e1 : MultiTapeTM.stepWith (sampler M).transition
      (cfg8 X (some (Fin.natAdd s 13)) p T (rpos z)
        ![a₀, a₁, a₂, marks v, a₄, marks L, a₆, a₇]
        ![q₀, q₁, q₂, (v : ℤ), q₄, (L : ℤ), q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 14)) p T (rpos z)
        ![a₀, a₁, a₂, marks v, a₄, marks L, a₆, a₇]
        ![q₀, q₁, q₂, (v : ℤ), q₄, (L : ℤ), q₆, q₇] [] := by
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  have e2 : MultiTapeTM.stepWith (sampler M).transition
      (cfg8 X (some (Fin.natAdd s 14)) p T (rpos z)
        ![a₀, a₁, a₂, marks v, a₄, marks L, a₆, a₇]
        ![q₀, q₁, q₂, (v : ℤ), q₄, (L : ℤ), q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 15)) p T (rpos z)
        ![a₀, a₁, a₂, marks v, a₄, marks L, a₆, a₇]
        ![q₀, q₁, q₂, (v : ℤ), q₄, (L : ℤ) - 1, q₆, q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [sub_eq_add_neg])
        (by simp) (by simp)) rfl
  exact iterate_trans (one_step e1) (one_step e2)

/-- Moving the random head back along the trail. -/
private theorem run_trailS {R : ℤ} {L j : ℕ} (hj : j ≤ L) :
    (MultiTapeTM.stepWith (sampler M).transition)^[j + 1]
        (cfg8 X (some (Fin.natAdd s 15)) p T (rpos (R + j))
          ![a₀, a₁, a₂, a₃, a₄, marks L, a₆, a₇]
          ![q₀, q₁, q₂, q₃, q₄, (j : ℤ) - 1, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 16)) p T (rpos R)
        ![a₀, a₁, a₂, a₃, a₄, marks L, a₆, a₇]
        ![q₀, q₁, q₂, q₃, q₄, -1, q₆, q₇] [] := by
  induction j with
  | zero =>
    have hz : marks L (((0 : ℕ) : ℤ) - 1) = none := marks_eq_none_iff.2 (Or.inl (by simp))
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun j ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  | succ j ih =>
    have hz : marks L (((j + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]; omega
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans (ih (by omega)))
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act8_apply (moveInputPos_zero _) (rmove_tape (-1) T _)
      (fun j' ↦ (rpos_move _ (-1) j').trans (by
        rw [show R + ((j + 1 : ℕ) : ℤ) + ((-1 : SignType) : ℤ) = R + (j : ℤ) by
          simp only [SignType.coe_neg_one, Nat.cast_add, Nat.cast_one]; ring]))
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp; ring) (by simp)
        (by simp)) rfl

/-- Moving the random head back over the first `t` cells, with the clock. -/
private theorem run_clockBackS {t d : ℕ} {z : ℤ} (hd : d ≤ t) :
    (MultiTapeTM.stepWith (sampler M).transition)^[d]
        (cfg8 X (some (Fin.natAdd s 17)) p T (rpos z)
          ![a₀, a₁, a₂, a₃, marks t, a₅, a₆, a₇]
          ![q₀, q₁, q₂, q₃, ((0 : ℕ) : ℤ), q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 17)) p T (rpos (z - d))
        ![a₀, a₁, a₂, a₃, marks t, a₅, a₆, a₇]
        ![q₀, q₁, q₂, q₃, (d : ℤ), q₅, q₆, q₇] [] := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_controlS]
    have hz : marks t (d : ℤ) ≠ none := by
      rw [Ne, marks_eq_none_iff]; omega
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act8_apply (moveInputPos_zero _) (rmove_tape (-1) T _)
      (fun j' ↦ (rpos_move _ (-1) j').trans (by
        rw [show z - (d : ℤ) + ((-1 : SignType) : ℤ) = z - ((d + 1 : ℕ) : ℤ) by
          simp only [SignType.coe_neg_one, Nat.cast_add, Nat.cast_one]; ring]))
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl

/-- The two marks of the flag tape. -/
private def flags2 : ℤ → Option Bool :=
  Function.update (Function.update (fun _ ↦ none) 0 (some true)) (-1) (some false)

/-- The block tape with the mark of its last letter on the shadow tape. -/
private def shadow (L : ℕ) : ℤ → Option Bool := Function.update (fun _ ↦ none) ((L : ℤ) - 1) (some
    true)

/-- From the end of the clock to the start of the rewind of the block. -/
private theorem run_flagsS {t : ℕ} {z : ℤ} {L : ℕ} :
    (MultiTapeTM.stepWith (sampler M).transition)^[1 + 1 + 1 + 1 + 1 + 1]
        (cfg8 X (some (Fin.natAdd s 17)) p T (rpos z)
          ![a₀, marks 0, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, ((0 : ℕ) : ℤ) - 1, (L : ℤ), q₃, (t : ℤ), q₅, (L : ℤ), q₇] []) =
      cfg8 X (some (Fin.natAdd s 23)) p T (rpos z)
          ![a₀, flags2, shadow L, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ) - 2, q₃, (t : ℤ) - 1, q₅, (L : ℤ) - 2, q₇] [] := by
  have hz : marks t (t : ℤ) = none := marks_eq_none_iff.2 (Or.inr le_rfl)
  have e0 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 17)) p T (rpos z)
          ![a₀, marks 0, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, ((0 : ℕ) : ℤ) - 1, (L : ℤ), q₃, (t : ℤ), q₅, (L : ℤ), q₇] []) =
      cfg8 X (some (Fin.natAdd s 18)) p T (rpos z)
          ![a₀, marks 0, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, ((0 : ℕ) : ℤ) - 1, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] [] := by
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp [sub_eq_add_neg]) (by simp)
        (by simp) (by simp)) rfl
  have e1 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 18)) p T (rpos z)
          ![a₀, marks 0, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, ((0 : ℕ) : ℤ) - 1, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] []) =
      cfg8 X (some (Fin.natAdd s 19)) p T (rpos z)
          ![a₀, marks 0, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, 0, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  have e2 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 19)) p T (rpos z)
          ![a₀, marks 0, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, 0, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] []) =
      cfg8 X (some (Fin.natAdd s 20)) p T (rpos z)
          ![a₀, Function.update (fun _ ↦ none) 0 (some true), marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl (by simp [writeTape, marks]) rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  have e3 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 20)) p T (rpos z)
          ![a₀, Function.update (fun _ ↦ none) 0 (some true), marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] []) =
      cfg8 X (some (Fin.natAdd s 21)) p T (rpos z)
          ![a₀, flags2, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl (by simp [writeTape, flags2]) rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  have e4 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 21)) p T (rpos z)
          ![a₀, flags2, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ), q₃, (t : ℤ) - 1, q₅, (L : ℤ), q₇] []) =
      cfg8 X (some (Fin.natAdd s 22)) p T (rpos z)
          ![a₀, flags2, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ) - 1, q₃, (t : ℤ) - 1, q₅, (L : ℤ) - 1, q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp)
        (by simp [sub_eq_add_neg]) (by simp)) rfl
  have e5 : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 22)) p T (rpos z)
          ![a₀, flags2, marks 0, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ) - 1, q₃, (t : ℤ) - 1, q₅, (L : ℤ) - 1, q₇] []) =
      cfg8 X (some (Fin.natAdd s 23)) p T (rpos z)
          ![a₀, flags2, shadow L, a₃, marks t, a₅, a₆, a₇]
          ![q₀, -1, (L : ℤ) - 2, q₃, (t : ℤ) - 1, q₅, (L : ℤ) - 2, q₇] [] := by
    rw [step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl (by simp [writeTape, shadow, marks]) rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp)
        (by simp; ring) (by simp)) rfl
  exact iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans (one_step e0)
    (one_step e1)) (one_step e2)) (one_step e3)) (one_step e4)) (one_step e5)

/-- Rewinding the block tape and the shadow tape, and starting the simulated machine. -/
private theorem run_rewindBlockS {z : ℤ} {β : List Bool} {j : ℕ} (hj : j ≤ β.length) :
    (MultiTapeTM.stepWith (sampler M).transition)^[j + 1]
        (cfg8 X (some (Fin.natAdd s 23)) p T (rpos z)
          ![a₀, a₁, a₂, a₃, a₄, a₅, tapeOfList β, a₇]
          ![q₀, q₁, (j : ℤ) - 1, q₃, q₄, q₅, (j : ℤ) - 1, q₇] []) =
      cfg8 X (some (Fin.castAdd 31 M.start)) p T (rpos z)
        ![a₀, a₁, a₂, a₃, a₄, a₅, tapeOfList β, a₇]
        ![q₀, q₁, 0, q₃, q₄, q₅, 0, q₇] [] := by
  induction j with
  | zero =>
    have hz : tapeOfList β (((0 : ℕ) : ℤ) - 1) = none := by
      rw [tapeOfList_eq_none_iff]; omega
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)) rfl
  | succ j ih =>
    have hz : tapeOfList β (((j + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, tapeOfList_eq_none_iff]; omega
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans (ih (by omega)))
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp; ring) (by simp) (by simp) (by simp)
        (by simp; ring) (by simp)) rfl

/-! The simulation inside the sampler. -/

/-- The sampler while it runs the simulated machine, in the configuration `c` on the input `β y`,
after `i` simulated steps. The word `y` starts at the position `m` of the input of the sampler. -/
private def sampCfg (X : List Bool) (m n t : ℕ) (β : List Bool) (a₃ a₅ : ℤ → Option Bool)
    (q₃ q₅ : ℤ) (i : ℕ) {x : List Bool} (c : Cfg (k + 1) Bool (Fin s) x) :
    Cfg (k + 1 + 8) Bool (Fin (s + 31)) X :=
  cfg8 X (some (c.state.elim (Fin.natAdd s 24) (Fin.castAdd 31)))
    (headAt X (m + (c.inputPos.val - (β.length + 1)))) c.workTapes c.workTapePos
    ![marks n, flags2, shadow β.length, a₃, marks t, a₅, tapeOfList β, tapeOfList c.output]
    ![(n : ℤ) - 1, if c.inputPos.val ≤ β.length then -1
        else (c.inputPos.val : ℤ) - (β.length + 1),
      if c.inputPos.val ≤ β.length then (c.inputPos.val : ℤ) - 1 else (β.length : ℤ) - 1, q₃,
      (t : ℤ) - 1 - i, q₅,
      if c.inputPos.val ≤ β.length then (c.inputPos.val : ℤ) - 1 else (β.length : ℤ) - 1,
      c.output.length] []

private theorem sampCfg_of_le {m n t : ℕ} {β : List Bool} {i : ℕ} {x : List Bool}
    {c : Cfg (k + 1) Bool (Fin s) x} (h : c.inputPos.val ≤ β.length) :
    sampCfg X m n t β a₃ a₅ q₃ q₅ i c = cfg8 X (some (c.state.elim (Fin.natAdd s 24)
      (Fin.castAdd 31))) (headAt X m) c.workTapes c.workTapePos
      ![marks n, flags2, shadow β.length, a₃, marks t, a₅, tapeOfList β, tapeOfList c.output]
      ![(n : ℤ) - 1, -1, (c.inputPos.val : ℤ) - 1, q₃, (t : ℤ) - 1 - i, q₅,
        (c.inputPos.val : ℤ) - 1, c.output.length] [] := by
  simp only [sampCfg, h, ite_true, show c.inputPos.val - (β.length + 1) = 0 by omega, add_zero]

private theorem sampCfg_of_lt {m n t : ℕ} {β : List Bool} {i : ℕ} {x : List Bool}
    {c : Cfg (k + 1) Bool (Fin s) x} (h : β.length < c.inputPos.val) :
    sampCfg X m n t β a₃ a₅ q₃ q₅ i c = cfg8 X (some (c.state.elim (Fin.natAdd s 24)
      (Fin.castAdd 31))) (headAt X (m + (c.inputPos.val - (β.length + 1)))) c.workTapes
      c.workTapePos
      ![marks n, flags2, shadow β.length, a₃, marks t, a₅, tapeOfList β, tapeOfList c.output]
      ![(n : ℤ) - 1, (c.inputPos.val : ℤ) - (β.length + 1), (β.length : ℤ) - 1, q₃,
        (t : ℤ) - 1 - i, q₅, (β.length : ℤ) - 1, c.output.length] [] := by
  simp only [sampCfg, show ¬ c.inputPos.val ≤ β.length by omega, ite_false]

private theorem inputSymbol_blockβ {β y : List Bool} {c : Cfg (k + 1) Bool (Fin s) (β ++ y)}
    (h : c.inputPos.val ≤ β.length) : c.inputSymbol = tapeOfList β ((c.inputPos.val : ℤ) - 1) := by
  by_cases h0 : c.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), eq_comm, tapeOfList_eq_none_iff]
    omega
  · have hlen : c.inputPos.val - 1 < (β ++ y).length := by simp; omega
    rw [inputSymbolInner (c.inputPos.val - 1) (by omega) hlen,
      show (c.inputPos.val : ℤ) - 1 = ((c.inputPos.val - 1 : ℕ) : ℤ) by omega,
      tapeOfList_ofNat, ← List.getElem?_eq_getElem hlen, List.getElem?_append_left (by omega)]

private theorem shadow_apply {L i : ℕ} :
    shadow L ((i : ℤ) - 1) = some true ↔ i = L := by
  by_cases h : (i : ℤ) - 1 = (L : ℤ) - 1
  · simp [shadow, h]; omega
  · simp [shadow, h]; omega

private theorem simulateS_inside {q : Fin s} {a a' sh : Option Bool}
    {u : Fin (k + 1) → Option Bool} {v : Fin 8 → Option Bool} (h4 : v 4 ≠ none)
    (h1 : v 1 = some false) (h0 : a' = v 6) (h2 : v 2 = sh) :
    simulateS M q a u v = act8 0 (M.transition q a' u).workTapes
      ![stay, (none, if sh = some true ∧ (M.transition q a' u).inputTape = 1 then 1 else 0),
        (none, if (a' = none ∧ (M.transition q a' u).inputTape = -1) ∨
          (sh = some true ∧ (M.transition q a' u).inputTape = 1) then 0
          else (M.transition q a' u).inputTape), stay, (none, -1), stay,
        (none, if (a' = none ∧ (M.transition q a' u).inputTape = -1) ∨
          (sh = some true ∧ (M.transition q a' u).inputTape = 1) then 0
          else (M.transition q a' u).inputTape), bufferAct (M.transition q a' u).output] none
      (some ((M.transition q a' u).state.elim (Fin.natAdd s 24) (Fin.castAdd 31))) := by
  subst h0 h2
  rw [simulateS, ite_eq_right h4, ite_eq_left h1]

private theorem simulateS_outside {q : Fin s} {a a' fl : Option Bool}
    {u : Fin (k + 1) → Option Bool} {v : Fin 8 → Option Bool} (h4 : v 4 ≠ none)
    (h1 : v 1 ≠ some false) (h0 : a' = a) (hfl : v 1 = fl) :
    simulateS M q a u v = act8 (if (fl = some true ∧ (M.transition q a' u).inputTape = -1) ∨
        (a' = none ∧ (M.transition q a' u).inputTape = 1) then 0
        else (M.transition q a' u).inputTape) (M.transition q a' u).workTapes
      ![stay, (none, if fl = some true ∧ (M.transition q a' u).inputTape = -1 then -1
          else if (fl = some true ∧ (M.transition q a' u).inputTape = -1) ∨
            (a' = none ∧ (M.transition q a' u).inputTape = 1) then 0
          else (M.transition q a' u).inputTape), stay, stay, (none, -1), stay, stay,
        bufferAct (M.transition q a' u).output] none
      (some ((M.transition q a' u).state.elim (Fin.natAdd s 24) (Fin.castAdd 31))) := by
  subst h0 hfl
  rw [simulateS, ite_eq_right h4, ite_eq_right h1]

private theorem flags2_neg_one : flags2 (-1) = some false := by simp [flags2]

private theorem flags2_of_nonneg {z : ℤ} (hz : 0 ≤ z) :
    flags2 z = if z = 0 then some true else none := by
  rw [flags2, Function.update_of_ne (by omega)]
  by_cases h : z = 0 <;> simp [h]

private theorem bufferAct_tape (o : List Bool) (b : Option Bool) :
    writeTape (bufferAct b).1 (tapeOfList o) (o.length : ℤ) = tapeOfList (o ++ b.toList) := by
  cases b <;> simp [writeTape, bufferAct, tapeOfList_append_single]

private theorem bufferAct_pos (o : List Bool) (b : Option Bool) :
    (o.length : ℤ) + ((bufferAct b).2 : ℤ) = ((o ++ b.toList).length : ℤ) := by
  cases b <;> simp [bufferAct]

private theorem step_sampCfg {m n t : ℕ} {β y : List Bool} {i : ℕ}
    {c : Cfg (k + 1) Bool (Fin s) (β ++ y)} (hβ : 1 ≤ β.length)
    (hm : X.length + 1 = m + y.length) (hm0 : 0 < m) (hX : ∀ j, X[m - 1 + j]? = y[j]?)
    (hi : i < t) {q : Fin s} (hq : c.state = some q) :
    MultiTapeTM.stepWith (sampler M).transition (sampCfg X m n t β a₃ a₅ q₃ q₅ i c) =
      sampCfg X m n t β a₃ a₅ q₃ q₅ (i + 1) (MultiTapeTM.stepWith M.transition c) := by
  have hlt := c.inputPos.isLt
  have hlen : (β ++ y).length = β.length + y.length := List.length_append
  have hread : (fun j ↦ c.workTapes j (c.workTapePos j)) = c.workTapeSymbols := rfl
  have h4 : marks t ((t : ℤ) - 1 - i) ≠ none := by
    rw [Ne, marks_eq_none_iff]; omega
  rw [stepWith_some hq]
  by_cases hv : c.inputPos.val ≤ β.length
  · have hsym := inputSymbol_blockβ (y := y) hv
    rw [sampCfg_of_le hv, hq]
    refine step_simulateS.trans ?_
    rw [hread]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (simulateS_inside h4 flags2_neg_one hsym
      (sh := shadow β.length ((c.inputPos.val : ℤ) - 1)) rfl)) ?_
    have hnone : c.inputSymbol = none ↔ c.inputPos.val = 0 := by
      rw [hsym, tapeOfList_eq_none_iff]
      omega
    simp only [hnone, shadow_apply]
    generalize M.transition q c.inputSymbol c.workTapeSymbols = b
    have hpos : (((b.apply c).inputPos.val : ℕ) : ℤ) =
        min (β.length + y.length + 1 : ℤ) (max 0 ((c.inputPos.val : ℤ) + b.inputTape)) := by
      have := val_moveInputPos_eq c.inputPos b.inputTape
      have hl : (((β ++ y).length : ℕ) : ℤ) = (β.length : ℤ) + y.length := by simp
      simp only [Action.apply_inputPos]
      omega
    have hT : ∀ j, writeTape (b.workTapes j).1 (c.workTapes j) (c.workTapePos j) =
        (b.apply c).workTapes j := fun j ↦ by
      cases h : (b.workTapes j).1 <;> simp [writeTape, Action.apply, h]
    by_cases hc : c.inputPos.val = β.length ∧ b.inputTape = 1
    · have hnew : (b.apply c).inputPos.val = β.length + 1 := by
        rw [hc.2, SignType.coe_one] at hpos
        omega
      rw [sampCfg_of_lt (by omega)]
      simp only [hc, true_and, ite_true, hnew]
      exact act8_apply (by simp) hT (fun _ ↦ rfl)
        (forall_eight rfl rfl rfl rfl rfl rfl rfl (bufferAct_tape _ _))
        (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp; ring) (by simp) (by simp)
          (bufferAct_pos _ _)) rfl
    · have hnew : (b.apply c).inputPos.val ≤ β.length := by
        rcases sign_cases b.inputTape with hd | hd | hd <;>
          rw [hd] at hpos hc <;>
          simp only [SignType.coe_neg_one, SignType.coe_one, SignType.coe_zero,
            and_true] at hpos hc
        all_goals omega
      have hd : (c.inputPos.val : ℤ) - 1 + ((if c.inputPos.val = 0 ∧ b.inputTape = -1
          then 0 else b.inputTape : SignType) : ℤ) = ((b.apply c).inputPos.val : ℤ) - 1 := by
        generalize (b.apply c).inputPos.val = v' at hpos hnew ⊢
        rcases sign_cases b.inputTape with hd | hd | hd <;> rw [hd] at hpos ⊢
        · by_cases h0 : c.inputPos.val = 0
          · simp only [h0, and_self, ite_true, SignType.coe_zero, SignType.coe_neg_one] at hpos ⊢
            omega
          · simp only [h0, false_and, ite_false, SignType.coe_neg_one] at hpos ⊢
            omega
        · simp only [show (0 : SignType) ≠ -1 by decide, and_false, ite_false,
            SignType.coe_zero] at hpos ⊢
          omega
        · simp only [show (1 : SignType) ≠ -1 by decide, and_false, ite_false,
            SignType.coe_one] at hpos ⊢
          omega
      rw [sampCfg_of_le hnew]
      simp only [hc, or_false, ite_false]
      exact act8_apply (moveInputPos_zero _) hT (fun _ ↦ rfl)
        (forall_eight rfl rfl rfl rfl rfl rfl rfl (bufferAct_tape _ _))
        (forall_eight (by simp) (by simp) hd (by simp) (by simp; ring) (by simp) hd
          (bufferAct_pos _ _)) rfl
  · have ha : (cfg8 X (some (Fin.castAdd 31 q)) (headAt X (m + (c.inputPos.val - (β.length + 1))))
        c.workTapes c.workTapePos
        ![marks n, flags2, shadow β.length, a₃, marks t, a₅, tapeOfList β, tapeOfList c.output]
        ![(n : ℤ) - 1, (c.inputPos.val : ℤ) - (β.length + 1), (β.length : ℤ) - 1, q₃,
          (t : ℤ) - 1 - i, q₅, (β.length : ℤ) - 1, c.output.length] []).inputSymbol =
          y[c.inputPos.val - (β.length + 1)]? := by
      rw [show m + (c.inputPos.val - (β.length + 1)) =
        m - 1 + (c.inputPos.val - (β.length + 1)) + 1 by omega, inputSymbol_cfg8, hX]
    have hsym : c.inputSymbol = y[c.inputPos.val - (β.length + 1)]? := by
      by_cases h1 : c.inputPos.val = β.length + y.length + 1
      · rw [inputSymbol_eq_none_of_boundary (Or.inr (by omega)), List.getElem?_eq_none (by omega)]
      · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega),
          ← List.getElem?_eq_getElem, List.getElem?_append_right (by omega)]
        congr 1
        omega
    have hnone : c.inputSymbol = none ↔ c.inputPos.val = β.length + 1 + y.length := by
      rw [hsym, List.getElem?_eq_none_iff]
      omega
    have hflag : flags2 ((c.inputPos.val : ℤ) - (β.length + 1)) = some true ↔
        c.inputPos.val = β.length + 1 := by
      rw [flags2_of_nonneg (by omega)]
      by_cases h0 : (c.inputPos.val : ℤ) - (β.length + 1) = 0
      · simp [h0]; omega
      · simp [h0]; omega
    have hflag' : flags2 ((c.inputPos.val : ℤ) - (β.length + 1)) ≠ some false := by
      rw [flags2_of_nonneg (by omega)]
      split <;> simp
    rw [sampCfg_of_lt (by omega), hq]
    refine step_simulateS.trans ?_
    rw [hread]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _)
      (simulateS_outside h4 hflag' (hsym.trans ha.symm)
        (fl := flags2 ((c.inputPos.val : ℤ) - (β.length + 1))) rfl)) ?_
    simp only [hflag, hnone]
    generalize M.transition q c.inputSymbol c.workTapeSymbols = b
    have hpos : (((b.apply c).inputPos.val : ℕ) : ℤ) =
        min (β.length + y.length + 1 : ℤ) (max 0 ((c.inputPos.val : ℤ) + b.inputTape)) := by
      have := val_moveInputPos_eq c.inputPos b.inputTape
      have hl : (((β ++ y).length : ℕ) : ℤ) = (β.length : ℤ) + y.length := by simp
      simp only [Action.apply_inputPos]
      omega
    have hT : ∀ j, writeTape (b.workTapes j).1 (c.workTapes j) (c.workTapePos j) =
        (b.apply c).workTapes j := fun j ↦ by
      cases h : (b.workTapes j).1 <;> simp [writeTape, Action.apply, h]
    by_cases hc : c.inputPos.val = β.length + 1 ∧ b.inputTape = -1
    · have hnew : (b.apply c).inputPos.val = β.length := by
        rw [hc.2, SignType.coe_neg_one] at hpos
        omega
      rw [sampCfg_of_le (by omega)]
      simp only [hc, and_self, true_or, ite_true, hnew]
      exact act8_apply (by simp) hT (fun _ ↦ rfl)
        (forall_eight rfl rfl rfl rfl rfl rfl rfl (bufferAct_tape _ _))
        (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp; ring) (by simp)
          (by simp) (bufferAct_pos _ _)) rfl
    · have hnew : β.length < (b.apply c).inputPos.val := by
        rcases sign_cases b.inputTape with hd | hd | hd <;>
          rw [hd] at hpos hc <;>
          simp only [SignType.coe_neg_one, SignType.coe_one, SignType.coe_zero,
            and_true] at hpos hc
        all_goals omega
      have hd : (c.inputPos.val : ℤ) - (β.length + 1) + ((if c.inputPos.val = β.length + 1 +
          y.length
          ∧ b.inputTape = 1 then 0 else b.inputTape : SignType) : ℤ) =
          ((b.apply c).inputPos.val : ℤ) - (β.length + 1) := by
        generalize (b.apply c).inputPos.val = v' at hpos hnew ⊢
        rcases sign_cases b.inputTape with hd | hd | hd <;> rw [hd] at hpos ⊢
        · simp only [show (-1 : SignType) ≠ 1 by decide, and_false, ite_false,
            SignType.coe_neg_one] at hpos ⊢
          omega
        · simp only [show (0 : SignType) ≠ 1 by decide, and_false, ite_false,
            SignType.coe_zero] at hpos ⊢
          omega
        · by_cases h0 : c.inputPos.val = β.length + 1 + y.length
          · simp only [h0, and_self, ite_true, SignType.coe_zero, SignType.coe_one] at hpos ⊢
            omega
          · simp only [h0, false_and, ite_false, SignType.coe_one] at hpos ⊢
            omega
      rw [sampCfg_of_lt hnew]
      simp only [hc, false_or, ite_false]
      refine act8_apply ?_ hT (fun _ ↦ rfl)
        (forall_eight rfl rfl rfl rfl rfl rfl rfl (bufferAct_tape _ _))
        (forall_eight (by simp) hd (by simp) (by simp) (by simp; ring) (by simp) (by simp)
          (bufferAct_pos _ _)) rfl
      have hh := val_moveInputPos_eq (headAt X (m + (c.inputPos.val - (β.length + 1))))
        (if c.inputPos.val = β.length + 1 + y.length ∧ b.inputTape = 1 then 0 else b.inputTape)
      generalize (b.apply c).inputPos.val = v' at hpos hnew hd ⊢
      apply Fin.ext
      simp only [headAt] at hh ⊢
      rcases sign_cases b.inputTape with hd' | hd' | hd' <;> rw [hd'] at hpos hh ⊢
      · simp only [show (-1 : SignType) ≠ 1 by decide, and_false, ite_false,
          SignType.coe_neg_one] at hpos hh ⊢
        omega
      · simp only [show (0 : SignType) ≠ 1 by decide, and_false, ite_false,
          SignType.coe_zero] at hpos hh ⊢
        omega
      · by_cases h0 : c.inputPos.val = β.length + 1 + y.length
        · simp only [h0, and_self, ite_true, SignType.coe_zero, SignType.coe_one] at hpos hh ⊢
          omega
        · simp only [h0, false_and, ite_false, SignType.coe_one] at hpos hh ⊢
          omega

/-- Rewinding the buffer, whose head is `j` cells right of the blank in front of the word. -/
private theorem run_rewindS {z : List Bool} {j : ℕ} (hj : j ≤ z.length) :
    (MultiTapeTM.stepWith (sampler M).transition)^[j + 1]
        (cfg8 X (some (Fin.natAdd s 28)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z]
          ![q₀, q₁, q₂, q₃, q₄, q₅, q₆, (j : ℤ) - 1] []) =
      cfg8 X (some (Fin.natAdd s 29)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z] ![q₀,
          q₁, q₂, q₃, q₄, q₅, q₆, 0] [] := by
  induction j with
  | zero =>
    rw [Function.iterate_one, step_controlS]
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl) (forall_eight (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp)) rfl
  | succ j ih =>
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans (ih (by omega)))
    rw [step_controlS]
    have hz : tapeOfList z (((j + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, tapeOfList_eq_none_iff]
      omega
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by
          simp; ring)) rfl

/-- Printing `m` cells of the buffer, from the cell `b` on. -/
private theorem run_printS {m : ℕ} (hm : m ≤ n) (b : ℤ) (o : List Bool) :
    (MultiTapeTM.stepWith (sampler M).transition)^[m + 1]
        (cfg8 X (some (Fin.natAdd s 29)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(m : ℤ) -
            1, q₁, q₂, q₃, q₄, q₅, q₆, b] o) =
      cfg8 X none p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![-1, q₁, q₂, q₃, q₄, q₅, q₆, b + m]
        (o ++ (List.range m).map fun i : ℕ ↦ (S (b + i)).getD false) := by
  induction m generalizing b o with
  | zero =>
    have hz : marks n (((0 : ℕ) : ℤ) - 1) = none := by
      rw [marks_eq_none_iff]
      omega
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl) (forall_eight (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp)) (by simp)
  | succ m ih =>
    have hz : marks n (((m + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    have hstep : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 29)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S]
          ![((m + 1 : ℕ) : ℤ) - 1, q₁, q₂, q₃, q₄, q₅, q₆, b] o) =
        cfg8 X (some (Fin.natAdd s 29)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(m : ℤ) - 1,
            q₁, q₂, q₃, q₄, q₅, q₆, b + 1]
          (o ++ [(S b).getD false]) := by
      rw [step_controlS]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
        (forall_eight (by simp; ring) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)) rfl
    refine (Function.iterate_succ_apply _ _ _).trans
      ((congrArg _ hstep).trans ((ih (by omega) _ _).trans ?_))
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.cast_zero, add_zero, List.append_assoc,
      List.singleton_append]
    congr 2
    · push_cast
      ring_nf
    · congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring_nf

/-- Comparing the length of the buffer with `n`, `i` steps. -/
private theorem run_cmpS {z : List Bool} {i : ℕ} (hi : i ≤ n) (hiz : i ≤ z.length) :
    (MultiTapeTM.stepWith (sampler M).transition)^[i]
        (cfg8 X (some (Fin.natAdd s 25)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z]
          ![(n : ℤ) - 1, q₁, q₂, q₃, q₄, q₅, q₆, (z.length : ℤ) - 1] []) =
      cfg8 X (some (Fin.natAdd s 25)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z]
          ![(n : ℤ) - 1 - i, q₁, q₂, q₃, q₄, q₅, q₆, (z.length : ℤ) - 1 - i] [] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega) (by omega), step_controlS]
    have h0 : marks n ((n : ℤ) - 1 - i) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    have h3 : tapeOfList z ((z.length : ℤ) - 1 - i) ≠ none := by
      rw [Ne, tapeOfList_eq_none_iff]
      omega
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _)
      ((ite_eq_right h0).trans (ite_eq_right h3))) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp; ring) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp; ring)) (by simp)

/-- The buffer holds at least `n` bits. -/
private theorem run_cmp_leS {z : List Bool} (hn : n ≤ z.length) :
    (MultiTapeTM.stepWith (sampler M).transition)^[n + 1]
        (cfg8 X (some (Fin.natAdd s 25)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z]
          ![(n : ℤ) - 1, q₁, q₂, q₃, q₄, q₅, q₆, (z.length : ℤ) - 1] []) =
      cfg8 X (some (Fin.natAdd s 26)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z]
          ![((0 : ℕ) : ℤ), q₁, q₂, q₃, q₄, q₅, q₆, ((z.length - n : ℕ) : ℤ) - 1] [] := by
  rw [Function.iterate_succ_apply', run_cmpS le_rfl hn, step_controlS]
  have h0 : marks n ((n : ℤ) - 1 - n) = none := by
    rw [marks_eq_none_iff]
    omega
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left h0)) ?_
  exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp; omega)) (by simp)

/-- The buffer holds fewer than `n` bits. -/
private theorem run_cmp_ltS {z : List Bool} (hn : z.length < n) :
    (MultiTapeTM.stepWith (sampler M).transition)^[z.length + 1]
        (cfg8 X (some (Fin.natAdd s 25)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z]
          ![(n : ℤ) - 1, q₁, q₂, q₃, q₄, q₅, q₆, (z.length : ℤ) - 1] []) =
      cfg8 X (some (Fin.natAdd s 27)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, tapeOfList z]
          ![((n - 1 - z.length : ℕ) : ℤ), q₁, q₂, q₃, q₄, q₅, q₆, (z.length : ℤ) - 1 -
              z.length] [] := by
  rw [Function.iterate_succ_apply', run_cmpS hn.le le_rfl, step_controlS]
  have h0 : marks n ((n : ℤ) - 1 - z.length) ≠ none := by
    rw [Ne, marks_eq_none_iff]
    omega
  have h3 : tapeOfList z ((z.length : ℤ) - 1 - z.length) = none := by
    rw [tapeOfList_eq_none_iff]
    omega
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _)
    ((ite_eq_right h0).trans (ite_eq_left h3))) ?_
  exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp; omega) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by
        simp)) (by simp)

/-- Moving the head of the first tape to the end of `1^n`, before printing the buffer. -/
private theorem run_walkS {d j : ℕ} (hd : j + d = n) :
    (MultiTapeTM.stepWith (sampler M).transition)^[d + 1]
        (cfg8 X (some (Fin.natAdd s 26)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(j : ℤ),
            q₁, q₂, q₃, q₄, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 28)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(n : ℤ) - 1,
          q₁, q₂, q₃, q₄, q₅, q₆, q₇] [] := by
  induction d generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    have h0 : marks j (j : ℤ) = none := marks_eq_none_iff.2 (Or.inr le_rfl)
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left h0)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)) (by simp)
  | succ d ih =>
    have h0 : marks n (j : ℤ) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans
      (ih (j := j + 1) (by omega)))
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right h0)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl) (forall_eight (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp)) (by simp)

/-- Moving the head of the first tape to the end of `1^n`, before printing zeros. -/
private theorem run_walkS2 {d j : ℕ} (hd : j + d = n) :
    (MultiTapeTM.stepWith (sampler M).transition)^[d + 1]
        (cfg8 X (some (Fin.natAdd s 27)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(j : ℤ),
            q₁, q₂, q₃, q₄, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 30)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(n : ℤ) - 1,
          q₁, q₂, q₃, q₄, q₅, q₆, q₇] [] := by
  induction d generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    have h0 : marks j (j : ℤ) = none := marks_eq_none_iff.2 (Or.inr le_rfl)
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left h0)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
      (forall_eight (by simp [sub_eq_add_neg]) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)) (by simp)
  | succ d ih =>
    have h0 : marks n (j : ℤ) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    refine (Function.iterate_succ_apply _ _ _).trans ((congrArg _ ?_).trans
      (ih (j := j + 1) (by omega)))
    rw [step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right h0)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl) (forall_eight (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp)) (by simp)

/-- Printing `m` zeros. -/
private theorem run_zerosS {m : ℕ} (hm : m ≤ n) (o : List Bool) :
    (MultiTapeTM.stepWith (sampler M).transition)^[m + 1]
        (cfg8 X (some (Fin.natAdd s 30)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(m : ℤ) -
            1, q₁, q₂, q₃, q₄, q₅, q₆, q₇] o) =
      cfg8 X none p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![-1, q₁, q₂, q₃, q₄, q₅, q₆, q₇] (o
          ++ List.replicate m false) := by
  induction m generalizing o with
  | zero =>
    have hz : marks n (((0 : ℕ) : ℤ) - 1) = none := by
      rw [marks_eq_none_iff]
      omega
    rw [Function.iterate_one, step_controlS]
    refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
    exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl) (forall_eight (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp)) (by simp)
  | succ m ih =>
    have hz : marks n (((m + 1 : ℕ) : ℤ) - 1) ≠ none := by
      rw [Ne, marks_eq_none_iff]
      omega
    have hstep : MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 30)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S]
          ![((m + 1 : ℕ) : ℤ) - 1, q₁, q₂, q₃, q₄, q₅, q₆, q₇] o) =
        cfg8 X (some (Fin.natAdd s 30)) p T P ![marks n, a₁, a₂, a₃, a₄, a₅, a₆, S] ![(m : ℤ) - 1,
            q₁, q₂, q₃, q₄, q₅, q₆, q₇]
          (o ++ [false]) := by
      rw [step_controlS]
      refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_right hz)) ?_
      exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
        (forall_eight (by simp; ring) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)) rfl
    refine (Function.iterate_succ_apply _ _ _).trans
      ((congrArg _ hstep).trans ((ih (by omega) _).trans ?_))
    simp [List.replicate_succ]

/-- The end of the first walk over the clock. -/
private theorem step_skipEndS {z : ℤ} {t : ℕ} :
    MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 2)) p T (rpos z) ![a₀, a₁, a₂, a₃, marks t, a₅, a₆, a₇]
          ![q₀, q₁, q₂, q₃, (t : ℤ) - 1 - t, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 3)) p T (rpos z) ![a₀, a₁, a₂, a₃, marks t, a₅, a₆, a₇]
        ![q₀, q₁, q₂, q₃, (t : ℤ) - 1 - t, q₅, q₆, q₇] [] := by
  have hz : marks t ((t : ℤ) - 1 - t) = none := by rw [marks_eq_none_iff]; omega
  rw [step_controlS]
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
  exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)) rfl

/-- The start of the second walk over the clock. -/
private theorem step_clockStartS {z : ℤ} {t : ℕ} :
    MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 16)) p T (rpos z) ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
          ![q₀, q₁, q₂, q₃, (t : ℤ) - 1 - t, q₅, q₆, q₇] []) =
      cfg8 X (some (Fin.natAdd s 17)) p T (rpos z) ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
        ![q₀, q₁, q₂, q₃, ((0 : ℕ) : ℤ), q₅, q₆, q₇] [] := by
  rw [step_controlS]
  exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)) rfl

/-- After the simulated machine has halted: leave the end of the buffer. -/
private theorem step_haltS {z : List Bool} :
    MultiTapeTM.stepWith (sampler M).transition
        (cfg8 X (some (Fin.natAdd s 24)) p T P ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
          ![q₀, q₁, q₂, q₃, q₄, q₅, q₆, (z.length : ℤ)] []) =
      cfg8 X (some (Fin.natAdd s 25)) p T P ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
        ![q₀, q₁, q₂, q₃, q₄, q₅, q₆, (z.length : ℤ) - 1] [] := by
  rw [step_controlS]
  exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [sub_eq_add_neg])) rfl

/-- The run of the simulated machine inside the sampler. -/
private theorem run_sampCfg {m n t : ℕ} {β y : List Bool} (r : ℤ → Bool) (hβ : 1 ≤ β.length)
    (hm : X.length + 1 = m + y.length) (hm0 : 0 < m) (hX : ∀ j, X[m - 1 + j]? = y[j]?) {i : ℕ}
    (hi : i ≤ t) (hrun : ∀ j < i, (M.run (β ++ y) r j).state ≠ none) :
    (MultiTapeTM.stepWith (sampler M).transition)^[i]
        (sampCfg X m n t β a₃ a₅ q₃ q₅ 0 (M.run (β ++ y) r 0)) =
      sampCfg X m n t β a₃ a₅ q₃ q₅ i (M.run (β ++ y) r i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (hrun i (by omega))
    rw [Function.iterate_succ_apply', ih (by omega) fun j hj ↦ hrun j (by omega),
      step_sampCfg hβ hm hm0 hX (by omega) hq, run_succ]

/-- The step after the clock has run out, inside the sampler. -/
private theorem step_timeoutS {m n t : ℕ} {β : List Bool} {x : List Bool}
    {c : Cfg (k + 1) Bool (Fin s) x} (hc : c.state ≠ none) :
    MultiTapeTM.stepWith (sampler M).transition (sampCfg X m n t β a₃ a₅ q₃ q₅ t c) =
      cfg8 X (some (Fin.natAdd s 29)) (headAt X (m + (c.inputPos.val - (β.length + 1))))
        c.workTapes c.workTapePos
        ![marks n, flags2, shadow β.length, a₃, marks t, a₅, tapeOfList β, tapeOfList c.output]
        ![(n : ℤ) - 1, if c.inputPos.val ≤ β.length then -1
            else (c.inputPos.val : ℤ) - (β.length + 1),
          if c.inputPos.val ≤ β.length then (c.inputPos.val : ℤ) - 1 else (β.length : ℤ) - 1, q₃,
          (t : ℤ) - 1 - t, q₅,
          if c.inputPos.val ≤ β.length then (c.inputPos.val : ℤ) - 1 else (β.length : ℤ) - 1,
          c.output.length] [] := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hc
  rw [sampCfg, hq]
  refine step_simulateS.trans ?_
  have hz : marks t ((t : ℤ) - 1 - t) = none := by rw [marks_eq_none_iff]; omega
  refine Eq.trans (congrArg (fun a ↦ Action.apply a _) (ite_eq_left hz)) ?_
  exact act8_apply (moveInputPos_zero _) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (forall_eight rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_eight (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)) rfl

/-- The sampler up to the start of the drawing loop. -/
private theorem run_samplerStart (M : RandomTapeTM k s) (n t : ℕ) (y x : List Bool) (r : ℤ → Bool) :
    (MultiTapeTM.stepWith (sampler M).transition)^[n + 1 + (t + 1) + (t + 1)]
        (loadTape r (.init (sampler M).start (clockedInput n t y))) =
      cfg8 (clockedInput n t y) (some (Fin.natAdd s 3))
        (headAt (clockedInput n t y) (n + 1 + t + 1 + 1)) (M.run x r 0).workTapes (rpos t)
        ![marks n, marks n, marks 0, marks 0, marks t, marks 0, marks 0, marks 0]
        ![(n : ℤ) - 1, (n : ℤ) - 1, 0, ((0 : ℕ) : ℤ) - 1, (t : ℤ) - 1 - t, ((0 : ℕ) : ℤ), 0, 0]
        [] := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := getElem?_clockedInput n t y
  have hP : (M.run x r 0).workTapePos = rpos 0 := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [run, loadTape, rpos]
    · simp [run, loadTape, rpos, hj]
  have hI : loadTape r (.init (sampler M).start (clockedInput n t y)) =
      cfg8 (clockedInput n t y) (some (Fin.natAdd s 0)) (headAt (clockedInput n t y) 1)
        (M.run x r 0).workTapes (M.run x r 0).workTapePos (fun _ _ ↦ none) (fun _ ↦ 0) [] :=
    init_withEight M r (x := x)
  rw [hI, hP]
  have e1 := iterate_trans (run_readS (M := M) (T := (M.run x r 0).workTapes) (P := rpos 0) h1
    le_rfl) (one_step (step_readS h2))
  have e2 := iterate_trans e1 (iterate_trans (run_readClockS h3 le_rfl)
    (one_step (step_readClockS h4)))
  have e3 := run_skipS (M := M) (X := clockedInput n t y)
    (p := headAt (clockedInput n t y) (n + 1 + t + 1 + 1)) (T := (M.run x r 0).workTapes)
    (A := ![marks n, marks n, marks 0, marks 0, marks t, marks 0, marks 0, marks 0])
    (Q := ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, 0, 0, 0, 0]) rfl (le_refl t)
  have e3' : Function.update (![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, 0, 0, 0, 0] : Fin 8 → ℤ) 4
      ((t : ℤ) - 1) = ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, (t : ℤ) - 1, 0, 0, 0] := by
    funext j; fin_cases j <;> simp
  have e3'' : Function.update (![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, 0, 0, 0, 0] : Fin 8 → ℤ) 4
      ((t : ℤ) - 1 - t) = ![(n : ℤ) - 1, (n : ℤ) - 1, 0, -1, (t : ℤ) - 1 - t, 0, 0, 0] := by
    funext j; fin_cases j <;> simp
  rw [e3', e3''] at e3
  have e4 := iterate_trans (iterate_trans e2 e3) (one_step (step_skipEndS (M := M)))
  refine e4.trans ?_
  congr 1

private theorem two_pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, hm⟩ : ∃ m, Nat.size n = m + 1 :=
      Nat.exists_eq_add_one_of_ne_zero (Nat.size_pos.2 hn).ne'
    have := Nat.lt_size.1 (show m < Nat.size n by omega)
    rw [hm, pow_succ]
    omega

/-- The sampler from the start of the drawing loop to the start of the simulation. -/
private theorem run_samplerMid (M : RandomTapeTM k s) (n t : ℕ) (y : List Bool) (r : ℤ → Bool) :
    let kk := Nat.ofBitsBE (bitsFrom r t (Nat.size n))
    let β := List.replicate kk true ++ false :: bitsFrom r (t + Nat.size n) kk
    ∃ K ≤ 10 * n ^ 2 + 25 * n + t + 20, (MultiTapeTM.stepWith (sampler M).transition)^[K]
        (cfg8 (clockedInput n t y) (some (Fin.natAdd s 3))
          (headAt (clockedInput n t y) (n + 1 + t + 1 + 1)) (M.run (β ++ y) r 0).workTapes (rpos t)
          ![marks n, marks n, marks 0, marks 0, marks t, marks 0, marks 0, marks 0]
          ![(n : ℤ) - 1, (n : ℤ) - 1, 0, ((0 : ℕ) : ℤ) - 1, (t : ℤ) - 1 - t, ((0 : ℕ) : ℤ), 0, 0]
          []) =
      sampCfg (clockedInput n t y) (n + 1 + t + 1 + 1) n t β (marks kk)
        (marks (Nat.size n + kk)) (kk : ℤ) (-1) 0 (M.run (β ++ y) r 0) := by
  intro kk β
  set X := clockedInput n t y
  set m := Nat.size n
  set T := (M.run (β ++ y) r 0).workTapes
  have hT : T 0 = fun i ↦ some (r i) := by simp [T, run, loadTape]
  have hkk : kk < 2 ^ m := by
    have h := Nat.ofBitsBE_lt (bitsFrom r t m)
    rwa [show (bitsFrom r t m).length = m by simp [bitsFrom]] at h
  have hm2 : 2 ^ m ≤ 2 * n + 1 := two_pow_size_le n
  have hmn : m ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hβ : β.length = kk + 1 + kk := by simp [β, bitsFrom]; ring
  obtain ⟨K₁, hK₁, h₁⟩ := run_drawLoop (M := M) (X := X)
    (p := headAt X (n + 1 + t + 1 + 1)) (a₀ := marks n) (a₄ := marks t) (a₆ := marks 0)
    (a₇ := marks 0) (q₀ := (n : ℤ) - 1) (q₄ := (t : ℤ) - 1 - t) (q₆ := 0) (q₇ := 0) hT
    (n := n) (z := t) (j := m) le_rfl
  rw [Nat.div_eq_of_lt (Nat.lt_size_self n)] at h₁
  have h₂ := iterate_trans (iterate_trans (iterate_trans h₁ (one_step (step_drawEnd (M := M))))
    (run_onesS (M := M) (v := kk) le_rfl)) (one_step (step_zeroS (M := M)))
  have h₃ := iterate_trans h₂ (run_copyS (M := M) hT (R := (t : ℤ) + m) (v := kk) (m := m) le_rfl)
  have h₄ := iterate_trans h₃ (run_copyEndS (M := M))
  rw [show (t : ℤ) + m + kk = (t : ℤ) + ((m + kk : ℕ) : ℤ) by push_cast; ring] at h₄
  have h₅ := iterate_trans h₄ (run_trailS (M := M) (L := m + kk) (j := m + kk) le_rfl)
  have h₆ := iterate_trans (iterate_trans h₅ (one_step (step_clockStartS (M := M))))
    (run_clockBackS (M := M) (t := t) (d := t) le_rfl)
  rw [sub_self, show (kk : ℤ) + 1 + kk = ((β.length : ℕ) : ℤ) by rw [hβ]; push_cast; ring] at h₆
  have h₇ := iterate_trans h₆ (run_flagsS (M := M) (L := β.length))
  rw [show ((β.length : ℕ) : ℤ) - 2 = ((β.length - 1 : ℕ) : ℤ) - 1 by omega] at h₇
  have h₈ := iterate_trans h₇ (run_rewindBlockS (M := M) (β := β) (j := β.length - 1) (by omega))
  refine ⟨_, ?_, h₈.trans ?_⟩
  · rw [hβ]
    have hkn : kk ≤ 2 * n := by omega
    have hK : m * (10 * n + 7) ≤ 10 * n ^ 2 + 7 * n := by nlinarith
    omega
  · rw [sampCfg_of_le (by simp [run, loadTape]; omega)]
    have hpos : ((M.run (β ++ y) r 0).inputPos.val : ℤ) = 1 := by simp [run, loadTape]
    have hP : (M.run (β ++ y) r 0).workTapePos = rpos 0 := by
      funext j
      by_cases hj : j = 0
      · subst hj; simp [run, loadTape, rpos]
      · simp [run, loadTape, rpos, hj]
    rw [hP, hpos]
    congr 1
    funext j; fin_cases j <;> simp [run, loadTape]

end SamplerRuns

/-- What the sampler prints on one random word. -/
private theorem printWithin_sampler (M : RandomTapeTM k s) (n t : ℕ) (y V : List Bool) {T' : ℕ}
    (hT' : 11 * n ^ 2 + 30 * n + 10 * t + 40 ≤ T') :
    (sampler M).printWithin (clockedInput n t y) V T' =
      some (firstBits n (M.printWithin ((List.replicate
        (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n))) true ++
        false :: bitsFrom (randomWordTape V) (t + Nat.size n)
          (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n)))) ++ y) V t)) := by
  generalize hβ : (List.replicate (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n)))
    true ++
    false :: bitsFrom (randomWordTape V) (t + Nat.size n)
      (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n)))) = β
  obtain ⟨-, -, -, -, hX, hlen⟩ := getElem?_clockedInput n t y
  have hβ1 : 1 ≤ β.length := by rw [← hβ]; simp; omega
  have hm : (clockedInput n t y).length + 1 = n + 1 + t + 1 + 1 + y.length := by omega
  have hX' : ∀ j, (clockedInput n t y)[n + 1 + t + 1 + 1 - 1 + j]? = y[j]? := fun j ↦ by
    rw [show n + 1 + t + 1 + 1 - 1 + j = n + 1 + t + 1 + j by omega]; exact hX j
  have hstart := run_samplerStart M n t y (β ++ y) (randomWordTape V)
  rw [run_eq_iterate] at hstart
  obtain ⟨K, hK, hmid⟩ := run_samplerMid M n t y (randomWordTape V)
  simp only [hβ] at hmid
  have h0 := iterate_trans hstart hmid
  by_cases hhalt : (M.run (β ++ y) (randomWordTape V) t).Halted
  · obtain ⟨u, hu, hu', hmin⟩ : ∃ u ≤ t, (M.run (β ++ y) (randomWordTape V) u).Halted ∧
        ∀ j < u, ¬ (M.run (β ++ y) (randomWordTape V) j).Halted := by
      classical
      have hex : ∃ u, (M.run (β ++ y) (randomWordTape V) u).Halted := ⟨t, hhalt⟩
      exact ⟨Nat.find hex, Nat.find_min' hex hhalt, Nat.find_spec hex,
        fun j hj ↦ Nat.find_min hex hj⟩
    have hout : M.printWithin (β ++ y) V t =
        some (M.run (β ++ y) (randomWordTape V) u).output :=
      printWithin_mono hu (printWithin_eq_some_iff.2 ⟨hu', rfl⟩)
    have hlen' := M.length_output_run_le (β ++ y) (randomWordTape V) u
    have hsim := run_sampCfg (M := M) (X := clockedInput n t y)
      (a₃ := marks (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n))))
      (a₅ := marks (Nat.size n + Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n))))
      (q₃ := (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n)) : ℤ)) (q₅ := -1)
      (n := n) (t := t) (randomWordTape V) hβ1 hm (by omega) hX' hu hmin
    have h1 := iterate_trans h0 hsim
    rw [sampCfg, show (M.run (β ++ y) (randomWordTape V) u).state = none from hu'] at h1
    have h2 := iterate_trans h1 (one_step (step_haltS (M := M)))
    rw [hout]
    generalize hz : (M.run (β ++ y) (randomWordTape V) u).output = z at h2 hlen'
    by_cases hn : n ≤ z.length
    · have hend := iterate_trans (iterate_trans (iterate_trans (iterate_trans h2
        (run_cmp_leS (M := M) (n := n) (z := z) hn)) (run_walkS (M := M) (n := n) (zero_add n)))
        (run_rewindS (M := M) (n := n) (z := z) (Nat.sub_le z.length n)))
        (run_printS (M := M) (n := n) (m := n) le_rfl 0 [])
      rw [printWithin_of_iterate (by omega) hend rfl]
      simp only [firstBits, hn, ite_true, List.nil_append]
      exact congrArg some (map_tapeOfList z hn)
    · rw [not_le] at hn
      have hend := iterate_trans (iterate_trans (iterate_trans h2
        (run_cmp_ltS (M := M) (n := n) (z := z) hn))
        (run_walkS2 (M := M) (n := n) (d := z.length + 1) (by omega)))
        (run_zerosS (M := M) (n := n) (m := n) le_rfl [])
      rw [printWithin_of_iterate (by omega) hend rfl]
      simp only [firstBits, show ¬ n ≤ z.length by omega, ite_false, List.nil_append]
      rfl
  · have hout : M.printWithin (β ++ y) V t = none := by
      cases h : M.printWithin (β ++ y) V t with
      | none => rfl
      | some z => exact absurd (printWithin_eq_some_iff.1 h).1 hhalt
    have hsim := run_sampCfg (M := M) (X := clockedInput n t y)
      (a₃ := marks (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n))))
      (a₅ := marks (Nat.size n + Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n))))
      (q₃ := (Nat.ofBitsBE (bitsFrom (randomWordTape V) t (Nat.size n)) : ℤ)) (q₅ := -1)
      (n := n) (t := t) (randomWordTape V) hβ1 hm (by omega) hX' le_rfl fun j hj h ↦
      hhalt (by
        rw [show M.run (β ++ y) (randomWordTape V) t = M.run (β ++ y) (randomWordTape V) j from
          _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ hj.le h]
        exact h)
    have hend := iterate_trans (iterate_trans (iterate_trans h0 hsim)
      (one_step (step_timeoutS (M := M) (n := n) (t := t) (β := β) hhalt)))
      (run_printS (M := M) (n := n) (m := n) le_rfl _ [])
    rw [printWithin_of_iterate (by omega) hend rfl, hout]
    exact congrArg some (map_tapeOfList_end _ n)

private theorem bitsFrom_eq {V : List Bool} {z m : ℕ} (h : z + m ≤ V.length) :
    bitsFrom (randomWordTape V) z m = (V.drop z).take m := by
  refine List.ext_getElem (by simp [bitsFrom]; omega) fun i hi _ ↦ ?_
  simp only [bitsFrom, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  rw [show (z : ℤ) + ((⟨i, by simpa [bitsFrom] using hi⟩ : Fin m) : ℕ) = ((z + i : ℕ) : ℤ) by
    push_cast; rfl]
  simp [randomWordTape, List.getElem?_eq_getElem (show z + i < V.length by
    simp [bitsFrom] at hi; omega)]

/-- **A sampler with fair random bits.** For every random-tape machine $M$ there is a random-tape
machine $N$ with the following property. Let $n$ and $t$ be natural numbers, $y$ and $V$ binary
words and $T \ge 11 n^2 + 30 n + 10 t + 40$, and let $m$ be the number of binary digits of $n$
(with $m = 0$ for $n = 0$), so that $2^m \le 2n + 1$. Suppose that $V$ has at least $t + m + 2^m$
letters. Write $V = w \, r \, V'$ with $|w| = t$ and $|r| = m$, let $k < 2^m$ be the number with the
binary digits $r$, the most significant first, and let $p$ be the first $k$ letters of $V'$. Then
$N$, run on the input $1^n 0 1^t 0 y$ with $V$ on its random tape, prints within $T$ steps the word
of length $n$ that is obtained from the run of $M$ on the input $1^k 0 p y$ with $w$ on its random
tape: the first $n$ letters of the output $z$ of $M$, if $M$ halts within $t$ steps with
$|z| \ge n$, and the fixed word $0^n$ otherwise.

So $N$ draws $k$, $p$ and $w$ from its own random bits, and its number of steps is bounded by a
polynomial in $n$ and $t$ that does not depend on $y$, on $V$ or on $M$.

Source: derived here. -/
theorem exists_sampler (M : RandomTapeTM k s) :
    ∃ N : RandomTapeTM (k + 8) (s + 31), ∀ (n t : ℕ) (y V : List Bool) (T : ℕ),
      11 * n ^ 2 + 30 * n + 10 * t + 40 ≤ T → t + Nat.size n + 2 ^ Nat.size n ≤ V.length →
        N.printWithin (clockedInput n t y) V T = some (firstBits n (M.printWithin
          (List.replicate (Nat.ofBitsBE ((V.drop t).take (Nat.size n))) true ++ false ::
            ((V.drop (t + Nat.size n)).take (Nat.ofBitsBE ((V.drop t).take (Nat.size n))) ++ y))
          (V.take t) t)) := by
  refine ⟨sampler M, fun n t y V T hT hV ↦ ?_⟩
  rw [printWithin_sampler M n t y V hT]
  have hk : Nat.ofBitsBE ((V.drop t).take (Nat.size n)) < 2 ^ Nat.size n := by
    have := Nat.ofBitsBE_lt ((V.drop t).take (Nat.size n))
    simp only [List.length_take, List.length_drop] at this
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _))
  rw [bitsFrom_eq (by omega), show (t : ℤ) + (Nat.size n : ℤ) = ((t + Nat.size n : ℕ) : ℤ) by
    push_cast; rfl, bitsFrom_eq (by omega)]
  simp only [List.append_assoc, List.cons_append]
  rw [show ∀ x : List Bool, M.printWithin x V t = M.printWithin x (V.take t) t from fun x ↦ by
    conv_lhs => rw [← List.take_append_drop t V]
    exact M.printWithin_append _ _ _ (by rw [List.length_take]; omega)]

end Cslib.Turing.RandomTapeTM
