/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fischer–Rabin lower bound for real addition
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.TheoryOfComputation.PresburgerLowerBoundDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Cslib.Logic.FischerRabinRealAdditionWanted

open Cslib.Logic.FischerRabinWanted

inductive RAFunc : ℕ → Type
  | add : RAFunc 2

def RALang : FirstOrder.Language where
  Functions := RAFunc
  Relations := fun _ => Empty

instance : RALang.Structure ℝ where
  funMap f xs := match f with
    | .add => xs 0 + xs 1
  RelMap R _ := R.elim

def RATheory : RALang.Theory := RALang.completeTheory ℝ

def encTerm {n : ℕ} : RALang.Term (Empty ⊕ Fin n) → List Bool
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => [false, false] ++ encNat (n - 1 - i.val)
  | .func .add ts => [true, true] ++ encTerm (ts 0) ++ encTerm (ts 1)

def encFormula {n : ℕ} : RALang.BoundedFormula Empty n → List Bool
  | .falsum => [false, false]
  | .equal t₁ t₂ => [false, true] ++ encTerm t₁ ++ encTerm t₂
  | .rel R _ => R.elim
  | .imp φ ψ => [true, false] ++ encFormula φ ++ encFormula ψ
  | .all φ => [true, true] ++ encFormula φ

def encodeSentence : RALang.Sentence → List Bool := encFormula

def sentenceLength (φ : RALang.Sentence) : ℕ := (encodeSentence φ).length

def RACodes : Set (List Bool) :=
  {w | ∃ φ : RALang.Sentence, encodeSentence φ = w ∧ φ ∈ RATheory}

def DetDecides (M : FRDetTM) : Prop :=
  ∀ w : List Bool, ∃ (k : ℕ) (c : FRCfg M.n),
    detRun M (detInit M w) k = some c ∧ detStep M c = none ∧
      (M.accept c.state = true ↔ w ∈ RACodes)

def DetNeedsMoreThan (M : FRDetTM) (φ : RALang.Sentence) (k : ℕ) : Prop :=
  ∃ c, detRun M (detInit M (encodeSentence φ)) k = some c ∧ (detStep M c).isSome

def NdDecides (M : FRNTM) : Prop :=
  ∀ w : List Bool,
    (∃ (K : ℕ) (c : FRCfg M.n),
      c ∈ ndRun M (ndInit M w) K ∧ ndStep M c = [] ∧ M.accept c.state = true) ↔
      w ∈ RACodes

def NdNeedsMoreThan (M : FRNTM) (φ : RALang.Sentence) (k : ℕ) : Prop :=
  φ ∈ RATheory ∧ ∀ j ≤ k, ∀ c ∈ ndRun M (ndInit M (encodeSentence φ)) j,
    ndStep M c = [] → M.accept c.state = false

/-- **Fischer–Rabin lower bound for real addition.** `RATheory` is the set of first-order
sentences true in `ℝ` in the language whose only function symbol is binary addition and whose
only atomic formulas are equalities. Sentences use the binary prefix code `encodeSentence`,
with `sentenceLength` counting bits. Terms have tags `00` for a variable and `11` for addition;
formulas have tags `00`, `01`, `10`, `11` for falsity, equality, implication, universal
quantification, respectively. A variable in a context of size `n` with index `i` uses
`encNat (n - 1 - i.val)`: innermost-first de Bruijn indices, encoded as the binary digits
preceded by their length in unary and a zero separator.

There is one real constant `d > 0` such that every deterministic single-tape Turing machine
`M` satisfying `DetDecides M` and every nondeterministic one satisfying `NdDecides M` has a
natural threshold `n₀`, which may depend on `M`. The machines and their execution are those
of the Fischer–Rabin Presburger formulation, with binary input and `Option Bool` tape cells
(`none` is blank). `DetDecides` requires halting on every binary input and accepting exactly
`RACodes`, the valid codes of true sentences. `NdDecides` requires that an accepting halted
computation exists exactly for inputs in `RACodes`.

For every natural `n > n₀`, there is a sentence `φ` of exactly binary length `n` and a natural
`k` with `(2 : ℝ) ^ (d * (n : ℝ)) < (k : ℝ)` such that `DetNeedsMoreThan M φ k` holds in the
deterministic case: the computation still has a next step after `k` steps. In the
nondeterministic case, `NdNeedsMoreThan M φ k` holds: `φ` is true and no accepting computation
halts at any step `j ≤ k`, so its shortest accepting computation exceeds `k`.
The cited result motivates this formulation; no comparison of encodings is asserted.
Source: M. J. Fischer and M. O. Rabin, "Super-exponential complexity of Presburger
arithmetic", Complexity of Computation, SIAM-AMS Proceedings 7:27–41, 1974; reprinted in
B. F. Caviness et al. (eds.), Quantifier Elimination and Cylindrical Algebraic Decomposition,
Springer, Vienna, 1998, pp. 122–135, doi:10.1007/978-3-7091-9459-1_5 (abstract). -/
public theorem_wanted fischer_rabin_real_addition : ∃ d : ℝ, 0 < d ∧
    (∀ M : FRDetTM, DetDecides M → ∃ n₀ : ℕ, ∀ n > n₀, ∃ φ : RALang.Sentence,
      sentenceLength φ = n ∧ ∃ k : ℕ,
        DetNeedsMoreThan M φ k ∧ (2 : ℝ) ^ (d * (n : ℝ)) < (k : ℝ)) ∧
    (∀ M : FRNTM, NdDecides M → ∃ n₀ : ℕ, ∀ n > n₀, ∃ φ : RALang.Sentence,
      sentenceLength φ = n ∧ ∃ k : ℕ,
        NdNeedsMoreThan M φ k ∧ (2 : ℝ) ^ (d * (n : ℝ)) < (k : ℝ))

end Cslib.Logic.FischerRabinRealAdditionWanted
