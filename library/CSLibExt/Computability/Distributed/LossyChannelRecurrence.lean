/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.LossyChannelSystems
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The recurrent state problem for lossy channel systems

A control state `s` of a lossy channel system is recurrent when some computation has control
component `s` at infinitely many positions. The recurrent state problem asks, for a system and
one of its control states, whether that state is recurrent. This file states the problem for
arbitrary finite systems and as a set of natural numbers, through an explicit bit code of the
input.

## Main definitions

* `LossyChannelSystem.IsRecurrentState`: some computation visits the given control state
  infinitely often.
* `RecurrentStateInstance`: a finite description of a system and a designated control state, with
  control states, visible actions, channels and messages numbered separately from zero.
* `RecurrentStateInstance.code`: the natural number that codes a description.
* `recurrentStateProblem`: the set of codes with answer yes and at most a given number of
  channels. The bound `⊤` gives the recurrent state problem, a natural number `n` the problem
  `n`-RSP.
* `RecurrentStateInstance.decode`: the partial inverse of the code.

## Main results

* `RecurrentStateInstance.decode_eq_some_iff`: decoding returns a description exactly on its own
  code, so a number that codes no description is rejected.
* `LossyChannelSystem.exists_instance` and `code_mem_recurrentStateProblem_iff_of_numbering`: every
  system with a control state has a numbered description, and the answer read from the code of
  such a description is the answer for the system itself.

## References

* [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with unreliable
  channels*, ICALP 1994][abdulla1994undecidable] (not read; unverified)
* [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with unreliable
  channels*, Information and Computation 130(1) (1996)][abdulla1996undecidable] (not read;
  unverified)
-/

@[expose] public section

namespace Cslib.Distributed.LossyChannelSystems

/-! ### Recurrent control states -/

/-- **Recurrent control states.** Let `L` be a lossy channel system with finite sets of control
states, visible actions, channels and messages and decidable equality of channels. A control
state `s` is recurrent for `L` when some computation of `L` has control component `s` at
infinitely many positions. The channel contents need not agree at those positions. A computation
starts at the initial control state with all channels empty and repeats a global state with no
successor forever, so such repetitions count. -/
def LossyChannelSystem.IsRecurrentState {S A C M : Type*} [Finite S] [Finite A] [Finite C]
    [Finite M] [DecidableEq C] (L : LossyChannelSystem S A C M) (s : S) : Prop :=
  ∃ γ : ℕ → GlobalState S C M, L.semantics.IsComputation γ ∧ {n | (γ n).1 = s}.Infinite

/-! ### Finite descriptions and their codes -/

/-- **An input of the recurrent state problem.** The finite sets of control states, visible
actions, channels and messages are given by their sizes, and the elements of each are numbered
separately from zero. The other data are the initial control state, the designated control state
and a list of transitions, each a source, an operation and a destination. -/
structure RecurrentStateInstance where
  /-- The number of control states. -/
  controls : ℕ
  /-- The number of visible actions. -/
  actions : ℕ
  /-- The number of channels. -/
  channels : ℕ
  /-- The number of messages. -/
  messages : ℕ
  /-- The initial control state. -/
  initial : Fin controls
  /-- The designated control state. -/
  designated : Fin controls
  /-- The transitions, each a source, an operation and a destination. -/
  transitions : List (Fin controls × Operation (Fin actions) (Fin channels) (Fin messages) ×
    Fin controls)
deriving DecidableEq

namespace RecurrentStateInstance

/-- The lossy channel system that a description gives. Its transitions are the set of entries of
the transition list, so the order and the repetitions in the list do not matter. The designated
control state is not part of the system. -/
def system (I : RecurrentStateInstance) :
    LossyChannelSystem (Fin I.controls) (Fin I.actions) (Fin I.channels) (Fin I.messages) :=
  .ofTransitions I.initial I.transitions.toFinset

/-- The bit string $1^k0$ of a natural number $k$: `k` times `true`, then `false`. -/
def numberBits (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- The bit string of an operation on numbered actions, channels and messages: the tag $0$ for
the internal action, the tag $1$ and the action for a visible action, and the tag $2$ for a send
or $3$ for a receive, followed by the channel and the message. Every number `k` is written
$1^k0$. -/
def operationBits {a c m : ℕ} : Operation (Fin a) (Fin c) (Fin m) → List Bool
  | .action none => numberBits 0
  | .action (some v) => numberBits 1 ++ numberBits v
  | .send ch x => numberBits 2 ++ numberBits ch ++ numberBits x
  | .receive ch x => numberBits 3 ++ numberBits ch ++ numberBits x

/-- The bit string of a transition between numbered control states: the source, the destination
and then the operation. -/
def transitionBits {k a c m : ℕ}
    (t : Fin k × Operation (Fin a) (Fin c) (Fin m) × Fin k) : List Bool :=
  numberBits t.1 ++ numberBits t.2.2 ++ operationBits t.2.1

/-- **The bit string of an input.** It lists the numbers of control states, visible actions,
channels and messages, the initial and the designated control state, the length of the transition
list and then its entries in order. Every number `k` is written $1^k0$. -/
def bits (I : RecurrentStateInstance) : List Bool :=
  numberBits I.controls ++ numberBits I.actions ++ numberBits I.channels ++
    numberBits I.messages ++ numberBits I.initial ++ numberBits I.designated ++
    numberBits I.transitions.length ++ I.transitions.flatMap transitionBits

/-- The natural number whose binary digits, from the most significant one on, are a leading $1$
followed by the bits of `w`. -/
def leadingOneNumeral (w : List Bool) : ℕ :=
  Nat.ofDigits 2 ((true :: w).reverse.map Bool.toNat)

/-- **The code of an input**: the natural number whose binary digits, from the most significant
one on, are a leading $1$ followed by the bit string of the input. -/
def code (I : RecurrentStateInstance) : ℕ := leadingOneNumeral I.bits

end RecurrentStateInstance

/-- **The recurrent state problem for lossy channel systems.** The input consists of a lossy
channel system $L$ and one of its control states $s$. The *recurrent state problem* (RSP) asks
whether some computation of $L$ has control component $s$ at infinitely many positions. The
channel contents need not agree at those positions. Computations start with all channels empty
and repeat a deadlocked global state forever, so repetitions at a deadlock count. For a natural
number $n$, the problem $n$-RSP restricts the input to systems with **at most** $n$ channels.

This definition gives both problems as sets of natural numbers. For a bound
$n \in \mathbb{N} \cup \{\infty\}$ it is the set of the codes of those pairs $(L, s)$ for which
$L$ has at most $n$ channels and the answer is yes. The bound $\infty$ gives RSP.

**Input convention.** The control states, visible actions, channels and messages are numbered
separately from zero. A natural number $k$ is encoded by $1^k0$. The input gives the four set
sizes in that order, the initial and designated control states, then the number of transitions
and the transitions themselves. Each transition gives the source and destination followed by an
operation: tag $0$ for the internal action, $1$ followed by a visible action, or $2$ (send) or
$3$ (receive) followed by a channel and a message. The same number code is used throughout, and
the transition list is read as a set. The code of the input is the binary numeral formed by
prefixing this bit string with a single $1$. A number that is not the code of an input is
rejected: this covers $0$ and the numerals of malformed strings, among them those with an
out-of-range index or with trailing bits. For $n$-RSP, a code of a system with more than $n$
channels is rejected too.

Source: [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with
unreliable channels*, ICALP 1994, LNCS 820, pp. 316–327 (Definition 2.1 and §§2 and
4)][abdulla1994undecidable] (not read; unverified); journal version [P. A. Abdulla and
B. Jonsson, *Undecidable verification problems for programs with unreliable channels*,
Information and Computation 130(1) (1996), pp. 71–90][abdulla1996undecidable] (not read;
unverified). The bit representation is a convention made here. -/
def recurrentStateProblem (n : ℕ∞) : Set ℕ :=
  {a | ∃ I : RecurrentStateInstance, I.code = a ∧ (I.channels : ℕ∞) ≤ n ∧
    I.system.IsRecurrentState I.designated}

/-! ### Decoding -/

namespace RecurrentStateInstance

/-- Read a number at the start of a bit string: on $1^k0$ followed by `r`, return `k` and `r`.
Fail when the string has no `false`. -/
def readNumber : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: w => some (0, w)
  | true :: w => (readNumber w).map fun p => (p.1 + 1, p.2)

/-- Read a number below `n` at the start of a bit string and return it with the rest of the
string. Fail when no number can be read or the number is at least `n`. -/
def readIndex (n : ℕ) (w : List Bool) : Option (Fin n × List Bool) := do
  let (k, r) ← readNumber w
  if h : k < n then some (⟨k, h⟩, r) else none

/-- Read an operation on `a` visible actions, `c` channels and `m` messages at the start of a bit
string, in the format of `operationBits`, and return it with the rest of the string. Fail when a
number is missing, an index is out of range or the tag is above $3$. -/
def readOperation (a c m : ℕ) (w : List Bool) :
    Option (Operation (Fin a) (Fin c) (Fin m) × List Bool) := do
  let (tag, r) ← readNumber w
  match tag with
  | 0 => some (.action none, r)
  | 1 => do
    let (v, r) ← readIndex a r
    some (.action (some v), r)
  | 2 => do
    let (ch, r) ← readIndex c r
    let (x, r) ← readIndex m r
    some (.send ch x, r)
  | 3 => do
    let (ch, r) ← readIndex c r
    let (x, r) ← readIndex m r
    some (.receive ch x, r)
  | _ => none

/-- Read a given number of transitions at the start of a bit string, in the format of
`transitionBits` for `k` control states, `a` visible actions, `c` channels and `m` messages, and
return their list with the rest of the string. Fail when reading one of them fails. -/
def readTransitions (k a c m : ℕ) : ℕ → List Bool →
    Option (List (Fin k × Operation (Fin a) (Fin c) (Fin m) × Fin k) × List Bool)
  | 0, w => some ([], w)
  | l + 1, w => do
    let (p, r) ← readIndex k w
    let (q, r) ← readIndex k r
    let (o, r) ← readOperation a c m r
    let (δ, r) ← readTransitions k a c m l r
    some ((p, o, q) :: δ, r)

/-- Read a whole bit string as an input of the recurrent state problem, in the format of
`RecurrentStateInstance.bits`. Fail when a number is missing, an index is out of range, a tag is
above $3$ or bits are left over. -/
def ofBits (w : List Bool) : Option RecurrentStateInstance := do
  let (k, r) ← readNumber w
  let (a, r) ← readNumber r
  let (c, r) ← readNumber r
  let (m, r) ← readNumber r
  let (s₀, r) ← readIndex k r
  let (s, r) ← readIndex k r
  let (l, r) ← readNumber r
  let (δ, r) ← readTransitions k a c m l r
  if r = [] then some ⟨k, a, c, m, s₀, s, δ⟩ else none

/-- **Decoding a natural number.** Fail on $0$; otherwise drop the leading $1$ of the binary
numeral and read the remaining bits, most significant first, with `ofBits`. -/
def decode (a : ℕ) : Option RecurrentStateInstance :=
  if a = 0 then none else ofBits a.bits.reverse.tail

private theorem readNumber_eq_some_iff {w r : List Bool} {k : ℕ} :
    readNumber w = some (k, r) ↔ w = numberBits k ++ r := by
  induction w generalizing k with
  | nil => simp [readNumber, numberBits]
  | cons b w ih =>
    cases b <;> cases k <;> simp_all [readNumber, numberBits, List.replicate_succ, eq_comm]

private theorem readIndex_eq_some_iff {n : ℕ} {w r : List Bool} {k : Fin n} :
    readIndex n w = some (k, r) ↔ w = numberBits k ++ r := by
  simp only [readIndex, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    readNumber_eq_some_iff]
  constructor
  · rintro ⟨j, s, rfl, h⟩
    split_ifs at h with hj
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rintro rfl
    exact ⟨k, r, rfl, by simp⟩

private theorem readOperation_eq_some_iff {a c m : ℕ} {w r : List Bool}
    {o : Operation (Fin a) (Fin c) (Fin m)} :
    readOperation a c m w = some (o, r) ↔ w = operationBits o ++ r := by
  simp only [readOperation, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    readNumber_eq_some_iff]
  constructor
  · rintro ⟨tag, u, rfl, h⟩
    match tag with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : .action none = o ∧ u = r := by simpa using h
      rfl
    | 1 =>
      simp only [Option.bind_eq_some_iff, Prod.exists, readIndex_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, _, rfl, rfl, rfl⟩ := h
      simp [operationBits]
    | 2 | 3 =>
      simp only [Option.bind_eq_some_iff, Prod.exists, readIndex_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, _, rfl, x, _, rfl, rfl, rfl⟩ := h
      simp [operationBits]
    | _ + 4 => simp at h
  · rintro rfl
    match o with
    | .action none => exact ⟨0, r, rfl, rfl⟩
    | .action (some v) =>
      exact ⟨1, numberBits v ++ r, by simp [operationBits],
        by simp [readIndex_eq_some_iff.2 rfl]⟩
    | .send ch x =>
      exact ⟨2, numberBits ch ++ (numberBits x ++ r), by simp [operationBits],
        by simp [readIndex_eq_some_iff.2 rfl]⟩
    | .receive ch x =>
      exact ⟨3, numberBits ch ++ (numberBits x ++ r), by simp [operationBits],
        by simp [readIndex_eq_some_iff.2 rfl]⟩

private theorem readTransitions_eq_some_iff {k a c m l : ℕ} {w r : List Bool}
    {δ : List (Fin k × Operation (Fin a) (Fin c) (Fin m) × Fin k)} :
    readTransitions k a c m l w = some (δ, r) ↔
      δ.length = l ∧ w = δ.flatMap transitionBits ++ r := by
  induction l generalizing w r δ with
  | zero =>
    simp only [readTransitions, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff]
    constructor <;> (rintro ⟨rfl, rfl⟩; simp)
  | succ l ih =>
    simp only [readTransitions, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      readIndex_eq_some_iff, readOperation_eq_some_iff, ih, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨p, _, rfl, q, _, rfl, o, _, rfl, δ, _, ⟨rfl, rfl⟩, rfl, rfl⟩
      simp [transitionBits]
    · rintro ⟨hl, rfl⟩
      match δ, hl with
      | (p, o, q) :: δ, hl =>
        exact ⟨p, _, by simp only [List.flatMap_cons, transitionBits, List.append_assoc],
          q, _, rfl, o, _, rfl, δ, r, ⟨by simpa using hl, rfl⟩, rfl, rfl⟩

/-- **Reading a bit string inverts writing it.** For a bit string `w` and an input `I`, reading
`w` succeeds with result `I` exactly when `w` is the bit string of `I`. -/
theorem ofBits_eq_some_iff {w : List Bool} {I : RecurrentStateInstance} :
    ofBits w = some I ↔ I.bits = w := by
  simp only [ofBits, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    readNumber_eq_some_iff, readIndex_eq_some_iff, readTransitions_eq_some_iff]
  constructor
  · rintro ⟨k, _, rfl, a, _, rfl, c, _, rfl, m, _, rfl, s₀, _, rfl, s, _, rfl, l, _, rfl, δ, r,
      ⟨rfl, rfl⟩, h⟩
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h hr
    simp [bits]
  · rintro rfl
    exact ⟨I.controls, _, by simp only [bits, List.append_assoc], I.actions, _, rfl,
      I.channels, _, rfl, I.messages, _, rfl, I.initial, _, rfl, I.designated, _, rfl,
      I.transitions.length, I.transitions.flatMap transitionBits, rfl, I.transitions, [],
      ⟨rfl, by simp⟩, by simp⟩

private theorem leadingOneNumeral_concat (w : List Bool) (b : Bool) :
    leadingOneNumeral (w ++ [b]) = Nat.bit b (leadingOneNumeral w) := by
  simp [leadingOneNumeral, Nat.ofDigits_cons, Nat.bit_val, add_comm]

private theorem bits_leadingOneNumeral (w : List Bool) :
    leadingOneNumeral w ≠ 0 ∧ (leadingOneNumeral w).bits = (true :: w).reverse := by
  induction w using List.reverseRecOn with
  | nil => simp [leadingOneNumeral]
  | append_singleton w b ih =>
    rw [leadingOneNumeral_concat, Nat.bits_append_bit _ _ (absurd · ih.1), ih.2]
    exact ⟨Nat.bit_ne_zero b ih.1, by simp⟩

private theorem exists_leadingOneNumeral {a : ℕ} (ha : a ≠ 0) :
    ∃ w, leadingOneNumeral w = a := by
  induction a using Nat.binaryRecFromOne with
  | zero => exact absurd rfl ha
  | one => exact ⟨[], by simp [leadingOneNumeral]⟩
  | bit b n hn ih =>
    obtain ⟨w, rfl⟩ := ih hn
    exact ⟨w ++ [b], leadingOneNumeral_concat w b⟩

private theorem leadingOneNumeral_eq_iff {a : ℕ} {w : List Bool} :
    leadingOneNumeral w = a ↔ a ≠ 0 ∧ a.bits.reverse.tail = w := by
  constructor
  · rintro rfl
    exact ⟨(bits_leadingOneNumeral w).1, by simp [(bits_leadingOneNumeral w).2]⟩
  · rintro ⟨ha, rfl⟩
    obtain ⟨v, rfl⟩ := exists_leadingOneNumeral ha
    simp [(bits_leadingOneNumeral v).2]

/-- **Decoding inverts the code.** For a natural number `a` and an input `I`, decoding `a`
succeeds with result `I` exactly when `a` is the code of `I`. So decoding fails exactly on the
numbers that code no input. -/
theorem decode_eq_some_iff {a : ℕ} {I : RecurrentStateInstance} :
    decode a = some I ↔ I.code = a := by
  rw [decode, code, leadingOneNumeral_eq_iff]
  split_ifs with h
  · simp [h]
  · rw [ofBits_eq_some_iff, eq_comm]
    simp [h]

/-- Different inputs of the recurrent state problem have different codes. -/
theorem code_injective : Function.Injective code := fun I J h => by
  simpa [decode_eq_some_iff.2 rfl] using (decode_eq_some_iff.2 h).symm

end RecurrentStateInstance

open RecurrentStateInstance

/-- **Membership of a code.** For a bound `n` (a natural number or `⊤`), the code of an input `I`
lies in the recurrent state problem for `n` exactly when `I` has at most `n` channels and its
designated control state is recurrent in its system. -/
theorem code_mem_recurrentStateProblem_iff {I : RecurrentStateInstance} {n : ℕ∞} :
    I.code ∈ recurrentStateProblem n ↔
      (I.channels : ℕ∞) ≤ n ∧ I.system.IsRecurrentState I.designated := by
  constructor
  · rintro ⟨J, hJ, h⟩
    rwa [← code_injective hJ]
  · exact fun h => ⟨I, rfl, h⟩

/-- **Membership by decoding.** For a bound `n` (a natural number or `⊤`), a natural number `a`
lies in the recurrent state problem for `n` exactly when decoding `a` succeeds and the resulting
input has at most `n` channels and a recurrent designated control state. -/
theorem mem_recurrentStateProblem_iff_decode {a : ℕ} {n : ℕ∞} :
    a ∈ recurrentStateProblem n ↔ ∃ I, decode a = some I ∧ (I.channels : ℕ∞) ≤ n ∧
      I.system.IsRecurrentState I.designated := by
  simp only [decode_eq_some_iff]
  rfl

/-! ### Independence of the numbering -/

/-- Rename the visible actions, channels and messages of an operation. -/
def Operation.map {A C M A' C' M' : Type*} (f : A → A') (g : C → C') (h : M → M') :
    Operation A C M → Operation A' C' M'
  | send c m => send (g c) (h m)
  | receive c m => receive (g c) (h m)
  | action a => action (a.map f)

section Rename

variable {S A C M S' A' C' M' : Type*}

private def rename (eS : S → S') (eC : C ≃ C') (eM : M → M') (p : GlobalState S C M) :
    GlobalState S' C' M' :=
  (eS p.1, fun c => (p.2 (eC.symm c)).map eM)

private theorem rename_symm (eS : S ≃ S') (eC : C ≃ C') (eM : M ≃ M') (p : GlobalState S C M) :
    rename eS.symm eC.symm eM.symm (rename eS eC eM p) = p :=
  Prod.ext (by simp [rename]) (by simp [rename, Function.comp_def])

private theorem map_symm (eA : A ≃ A') (eC : C ≃ C') (eM : M ≃ M') (o : Operation A' C' M') :
    (o.map eA.symm eC.symm eM.symm).map eA eC eM = o := by
  cases o <;> simp [Operation.map, Function.comp_def]

variable [DecidableEq C] [DecidableEq C']

private theorem rename_update (eC : C ≃ C') (eM : M → M') (w : C → List M) (c : C)
    (l : List M) :
    (fun c' => (Function.update w c l (eC.symm c')).map eM) =
      Function.update (fun c' => (w (eC.symm c')).map eM) (eC c) (l.map eM) := by
  funext c'
  by_cases h : c' = eC c
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne]
    rwa [Ne, Equiv.symm_apply_eq]

variable [Finite S] [Finite A] [Finite C] [Finite M] [Finite S'] [Finite A'] [Finite C']
  [Finite M'] {L : LossyChannelSystem S A C M} {L' : LossyChannelSystem S' A' C' M'}

private theorem unlabelledTr_rename (eS : S → S') (eA : A → A') (eC : C ≃ C') (eM : M → M')
    (hδ : ∀ p o q, (p, o, q) ∈ L.transitions →
      (eS p, o.map eA eC eM, eS q) ∈ L'.transitions)
    {p q : GlobalState S C M} (h : L.semantics.lts.UnlabelledTr p q) :
    L'.semantics.lts.UnlabelledTr (rename eS eC eM p) (rename eS eC eM q) := by
  obtain ⟨μ, h⟩ := h
  rcases (L.semantics.step_iff p q μ).1 h with
    ⟨c, m, ht, -, hq⟩ | ⟨c, m, w, ht, -, hp, hq⟩ | ⟨c, m, x, y, -, hs, hp, hq⟩ | ⟨a, ht, -, hq⟩
  · refine ⟨none, (L'.semantics.step_iff _ _ _).2 (.inl ⟨eC c, eM m, hδ _ _ _ ht, rfl, ?_⟩)⟩
    simp only [rename, hq, rename_update]
    simp
  · refine ⟨none, (L'.semantics.step_iff _ _ _).2 (.inr (.inl
      ⟨eC c, eM m, (rename eS eC eM q).2, hδ _ _ _ ht, rfl, ?_, rfl⟩))⟩
    subst hq
    simp only [rename, hp, rename_update]
    simp
  · refine ⟨none, (L'.semantics.step_iff _ _ _).2 (.inr (.inr (.inl
      ⟨eC c, eM m, x.map eM, y.map eM, rfl, by simp [rename, hs], by simp [rename, hp], ?_⟩)))⟩
    simp only [rename, hq, rename_update]
    simp
  · exact ⟨some (a.map eA), (L'.semantics.step_iff _ _ _).2 (.inr (.inr (.inr
      ⟨a.map eA, hδ _ _ _ ht, rfl, by simp [rename, hq]⟩)))⟩

private theorem isRecurrentState_of_equiv (eS : S ≃ S') (eA : A ≃ A') (eC : C ≃ C')
    (eM : M ≃ M') (h₀ : L'.initial = eS L.initial)
    (hδ : ∀ p o q, (eS p, o.map eA eC eM, eS q) ∈ L'.transitions ↔ (p, o, q) ∈ L.transitions)
    {s : S} (h : L.IsRecurrentState s) : L'.IsRecurrentState (eS s) := by
  obtain ⟨γ, hγ, hs⟩ := h
  rw [L.semantics.computation_iff, L.semantics.initial_eq] at hγ
  refine ⟨fun n => rename eS eC eM (γ n), ?_, by simpa [rename] using hs⟩
  rw [L'.semantics.computation_iff, L'.semantics.initial_eq]
  refine ⟨by rw [hγ.1, h₀]; rfl, fun n => (hγ.2 n).imp
    (unlabelledTr_rename eS eA eC eM fun p o q => (hδ p o q).2) fun ⟨ht, hn⟩ => ⟨?_, by rw [hn]⟩⟩
  intro μ q hq
  obtain ⟨ν, hν⟩ := unlabelledTr_rename (L' := L) eS.symm eA.symm eC.symm eM.symm
    (fun p o q hpq => (hδ _ _ _).1 (by simpa [map_symm] using hpq)) ⟨μ, hq⟩
  exact ht ν _ (rename_symm eS eC eM (γ n) ▸ hν)

/-- **Renaming a system does not change its recurrent control states.** Let `L` and `L'` be lossy
channel systems with finite sets of control states, visible actions, channels and messages and
decidable equality of channels. Let bijections between these four sets send the initial control
state of `L` to that of `L'`, and suppose that a triple is a transition of `L` exactly when its
image is a transition of `L'`. Then the image of a control state `s` is recurrent for `L'` exactly
when `s` is recurrent for `L`. -/
theorem LossyChannelSystem.isRecurrentState_iff_of_equiv (eS : S ≃ S') (eA : A ≃ A')
    (eC : C ≃ C') (eM : M ≃ M') (h₀ : L'.initial = eS L.initial)
    (hδ : ∀ p o q, (eS p, o.map eA eC eM, eS q) ∈ L'.transitions ↔ (p, o, q) ∈ L.transitions)
    (s : S) : L'.IsRecurrentState (eS s) ↔ L.IsRecurrentState s := by
  refine ⟨fun h => ?_, isRecurrentState_of_equiv eS eA eC eM h₀ hδ⟩
  simpa using isRecurrentState_of_equiv eS.symm eA.symm eC.symm eM.symm (by simp [h₀])
    (fun p o q => by rw [← hδ, map_symm]; simp) h

/-- **Every input has a numbered description.** Let `L` be a lossy channel system with finite sets
of control states, visible actions, channels and messages and decidable equality of channels, and
let `s` be a control state. Then there are a `RecurrentStateInstance` and bijections from these
four sets to its numbered ones that send the initial control state to the initial one, `s` to the
designated one, and the transitions of `L` exactly to the entries of its transition list. -/
theorem LossyChannelSystem.exists_instance (L : LossyChannelSystem S A C M) (s : S) :
    ∃ (I : RecurrentStateInstance) (eS : S ≃ Fin I.controls) (eA : A ≃ Fin I.actions)
      (eC : C ≃ Fin I.channels) (eM : M ≃ Fin I.messages),
      I.initial = eS L.initial ∧ I.designated = eS s ∧
        ∀ p o q, (eS p, o.map eA eC eM, eS q) ∈ I.transitions ↔ (p, o, q) ∈ L.transitions := by
  let eS := Finite.equivFin S
  let eA := Finite.equivFin A
  let eC := Finite.equivFin C
  let eM := Finite.equivFin M
  have hmap : Function.Injective (Operation.map eA eC eM) :=
    Function.LeftInverse.injective (g := Operation.map eA.symm eC.symm eM.symm)
      (map_symm eA.symm eC.symm eM.symm)
  exact ⟨⟨_, _, _, _, eS L.initial, eS s,
    L.transitions.toList.map (Prod.map eS (Prod.map (Operation.map eA eC eM) eS))⟩,
    eS, eA, eC, eM, rfl, rfl, fun p o q => (List.mem_map_of_injective
      (eS.injective.prodMap (hmap.prodMap eS.injective)) (a := (p, o, q))).trans
      Finset.mem_toList⟩

/-- **The code gives the answer for the system it describes.** Let `L` be a lossy channel system
with finite sets of control states, visible actions, channels and messages and decidable equality
of channels, let `s` be a control state and let `I` be a `RecurrentStateInstance`. Let bijections
from the four sets of `L` to those of `I` send the initial control state of `L` to that of `I` and
`s` to the designated control state of `I`, and suppose that a triple is a transition of `L`
exactly when its image is in the transition list of `I`. Then, for a bound `n` (a natural number
or `⊤`), the code of `I` lies in the recurrent state problem for `n` exactly when `L` has at most
`n` channels and `s` is recurrent for `L`. -/
theorem code_mem_recurrentStateProblem_iff_of_numbering {I : RecurrentStateInstance}
    (eS : S ≃ Fin I.controls) (eA : A ≃ Fin I.actions) (eC : C ≃ Fin I.channels)
    (eM : M ≃ Fin I.messages) (h₀ : I.initial = eS L.initial) {s : S} (hs : I.designated = eS s)
    (hδ : ∀ p o q, (eS p, o.map eA eC eM, eS q) ∈ I.transitions ↔ (p, o, q) ∈ L.transitions)
    (n : ℕ∞) :
    I.code ∈ recurrentStateProblem n ↔ (Nat.card C : ℕ∞) ≤ n ∧ L.IsRecurrentState s := by
  rw [code_mem_recurrentStateProblem_iff, hs, Nat.card_congr eC, Nat.card_fin,
    LossyChannelSystem.isRecurrentState_iff_of_equiv eS eA eC eM h₀ (by
      simpa [system, LossyChannelSystem.ofTransitions] using hδ)]

end Rename

end Cslib.Distributed.LossyChannelSystems
