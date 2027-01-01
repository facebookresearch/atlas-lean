/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics

/-!
# Presburger sentences, their binary code, and one-tape Turing machines

The definitions in which the Fischer–Rabin lower bound for Presburger arithmetic is stated.

* `FRLang` is the first-order language with the constants `0` and `1`, the binary function `+` and
  no relation but equality; `PATheory` is the set of its sentences that hold in `ℕ`.
* `encodeSentence` is a binary prefix code. Terms have the tags `00` (variable), `100` (zero), `101`
  (one) and `11` (sum); formulas have the tags `00` (falsity), `01` (equation), `10` (implication)
  and `11` (universal quantifier). Variables are innermost-first de Bruijn indices, written by
  `encNat` as their binary digits, preceded by the number of digits in unary and a zero.
  `sentenceLength` is the number of bits, and `PACodes` is the set of codes of true sentences.
* `FRDetTM` and `FRNTM` are deterministic and nondeterministic machines with one tape, whose cells
  hold a bit or are blank (`none`). The input stands on an otherwise blank tape and the head starts
  on its first bit. `detRun` and `ndRun` give the configurations after a number of steps.
* `DetDecides M` and `NdDecides M` say that `M` decides `PACodes`: a deterministic machine halts on
  every input, with the right answer; a nondeterministic one has an accepting halted computation
  exactly on the inputs in `PACodes`.
* `DetNeedsMoreThan M φ k` says that `M` is still running after `k` steps on the code of `φ`, and
  `NdNeedsMoreThan M φ k` that `φ` is true and no computation of `M` on its code halts and accepts
  within `k` steps.
-/

@[expose] public section

namespace Cslib.Logic.FischerRabinWanted

inductive FRFunc : ℕ → Type
  | zero : FRFunc 0
  | one : FRFunc 0
  | add : FRFunc 2

inductive FRRel : ℕ → Type

def FRLang : FirstOrder.Language where
  Functions := FRFunc
  Relations := FRRel

instance : FRLang.Structure ℕ where
  funMap f xs := match f with
    | .zero => 0
    | .one => 1
    | .add => xs 0 + xs 1
  RelMap R _ := nomatch R

def PATheory : FRLang.Theory := {φ | ℕ ⊨ φ}

def encNat (n : ℕ) : List Bool :=
  let bits := (Nat.toDigits 2 n).map (· == '1')
  List.replicate bits.length true ++ [false] ++ bits

def encTerm {n : ℕ} : FRLang.Term (Empty ⊕ Fin n) → List Bool
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => [false, false] ++ encNat (n - 1 - i.val)
  | .func .zero _ => [true, false, false]
  | .func .one _ => [true, false, true]
  | .func .add ts => [true, true] ++ encTerm (ts 0) ++ encTerm (ts 1)

def encFormula {n : ℕ} : FRLang.BoundedFormula Empty n → List Bool
  | .falsum => [false, false]
  | .equal t₁ t₂ => [false, true] ++ encTerm t₁ ++ encTerm t₂
  | .rel R _ => nomatch R
  | .imp φ ψ => [true, false] ++ encFormula φ ++ encFormula ψ
  | .all φ => [true, true] ++ encFormula φ

def encodeSentence : FRLang.Sentence → List Bool := encFormula

def sentenceLength (φ : FRLang.Sentence) : ℕ := (encodeSentence φ).length

def PACodes : Set (List Bool) := {w | ∃ φ : FRLang.Sentence, encodeSentence φ = w ∧ φ ∈ PATheory}

inductive FRDir where
  | left
  | stay
  | right

structure FRTape where
  head : Option Bool
  left : List (Option Bool)
  right : List (Option Bool)

def FRTape.writeMove (t : FRTape) (w : Option Bool) : FRDir → FRTape
  | .stay => { t with head := w }
  | .left => ⟨t.left.head?.getD none, t.left.tail, w :: t.right⟩
  | .right => ⟨t.right.head?.getD none, w :: t.left, t.right.tail⟩

structure FRDetTM where
  n : ℕ
  tr : Fin (n + 1) → Option Bool → Option (Fin (n + 1) × Option Bool × FRDir)
  accept : Fin (n + 1) → Bool

structure FRNTM where
  n : ℕ
  tr : Fin (n + 1) → Option Bool → List (Fin (n + 1) × Option Bool × FRDir)
  accept : Fin (n + 1) → Bool

structure FRCfg (n : ℕ) where
  state : Fin (n + 1)
  tape : FRTape

def initTape (w : List Bool) : FRTape := ⟨w.head?, [], w.tail.map some⟩

def detInit (M : FRDetTM) (w : List Bool) : FRCfg M.n := ⟨0, initTape w⟩

def ndInit (M : FRNTM) (w : List Bool) : FRCfg M.n := ⟨0, initTape w⟩

def detStep (M : FRDetTM) (c : FRCfg M.n) : Option (FRCfg M.n) :=
  match M.tr c.state c.tape.head with
  | none => none
  | some (q, w, d) => some ⟨q, c.tape.writeMove w d⟩

def detRun (M : FRDetTM) (c : FRCfg M.n) : ℕ → Option (FRCfg M.n)
  | 0 => some c
  | k + 1 =>
    match detStep M c with
    | none => none
    | some c' => detRun M c' k

def DetDecides (M : FRDetTM) : Prop :=
  ∀ w : List Bool, ∃ (k : ℕ) (c : FRCfg M.n),
    detRun M (detInit M w) k = some c ∧ detStep M c = none ∧
      (M.accept c.state = true ↔ w ∈ PACodes)

def DetNeedsMoreThan (M : FRDetTM) (φ : FRLang.Sentence) (k : ℕ) : Prop :=
  ∃ c, detRun M (detInit M (encodeSentence φ)) k = some c ∧ (detStep M c).isSome

def ndStep (M : FRNTM) (c : FRCfg M.n) : List (FRCfg M.n) :=
  (M.tr c.state c.tape.head).map fun p => ⟨p.1, c.tape.writeMove p.2.1 p.2.2⟩

def ndRun (M : FRNTM) (c : FRCfg M.n) : ℕ → List (FRCfg M.n)
  | 0 => [c]
  | k + 1 => (ndStep M c).flatMap fun c' => ndRun M c' k

def NdDecides (M : FRNTM) : Prop :=
  ∀ w : List Bool,
    (∃ (K : ℕ) (c : FRCfg M.n),
      c ∈ ndRun M (ndInit M w) K ∧ ndStep M c = [] ∧ M.accept c.state = true) ↔
      w ∈ PACodes

def NdNeedsMoreThan (M : FRNTM) (φ : FRLang.Sentence) (k : ℕ) : Prop :=
  φ ∈ PATheory ∧ ∀ j ≤ k, ∀ c ∈ ndRun M (ndInit M (encodeSentence φ)) j,
    ndStep M c = [] → M.accept c.state = false

end Cslib.Logic.FischerRabinWanted
