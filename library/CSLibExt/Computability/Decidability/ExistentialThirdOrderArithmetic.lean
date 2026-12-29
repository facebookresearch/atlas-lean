/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
public import MathlibExt.Logic.TypedBackgroundTheory

@[expose] public section

/-!
# Existential third-order arithmetic

The arithmetic matrix uses `TypedFirstOrder.Formula` with the standard number, function and
functional sorts. Its quantifiers range only over the first two sorts. Existential quantifiers in
the matrix are expressed using universal quantification and negation in the classical syntax.
-/

namespace Cslib.Decidability
namespace ThirdOrderArithmetic

inductive ArithmeticSort where
  | number
  | function
  | functional

abbrev Value : ArithmeticSort → Type
  | .number => ℕ
  | .function => ℕ → ℕ
  | .functional => (ℕ → ℕ) → ℕ

inductive FunctionSymbol : List ArithmeticSort → ArithmeticSort → Type where
  | zero : FunctionSymbol [] .number
  | one : FunctionSymbol [] .number
  | add : FunctionSymbol [.number, .number] .number
  | mul : FunctionSymbol [.number, .number] .number
  | applyFunction : FunctionSymbol [.function, .number] .number
  | applyFunctional : FunctionSymbol [.functional, .function] .number

inductive RelationSymbol : List ArithmeticSort → Type where
  | lt : RelationSymbol [.number, .number]

def signature : TypedFirstOrder.Signature ArithmeticSort := ⟨FunctionSymbol, RelationSymbol⟩

def standard : TypedFirstOrder.Interpretation signature where
  Carrier := Value
  nonempty_carrier
    | .number => ⟨0⟩
    | .function => ⟨fun _ ↦ 0⟩
    | .functional => ⟨fun _ ↦ 0⟩
  function f a := match f with
    | .zero => 0
    | .one => 1
    | .add => Nat.add (a 0) (a 1)
    | .mul => Nat.mul (a 0) (a 1)
    | .applyFunction => a 0 (a 1)
    | .applyFunctional => a 0 (a 1)
  RelMap r a := match r with
    | .lt => Nat.lt (a 0) (a 1)

-- Exclude functional quantifiers at every depth, including under negation.
def IsArithmetical {Γ : ArithmeticSort → Type} : {Δ : List ArithmeticSort} →
    TypedFirstOrder.Formula signature Γ Δ → Prop
  | _, .all .functional _ => False
  | _, .all _ φ => IsArithmetical φ
  | _, .implies φ ψ => IsArithmetical φ ∧ IsArithmetical ψ
  | _, .falsum | _, .equal _ _ | _, .atom _ _ => True

-- The only free variables are the number input and the functional parameters.
abbrev Parameters (m : ℕ) : ArithmeticSort → Type
  | .number => Unit
  | .function => Empty
  | .functional => Fin m

abbrev Matrix (m : ℕ) :=
  {φ : TypedFirstOrder.Formula signature (Parameters m) [] // IsArithmetical φ}

def Matrix.Realize {m : ℕ} (φ : Matrix m) (x : ℕ) (F : Fin m → (ℕ → ℕ) → ℕ) : Prop :=
  let free : (s : ArithmeticSort) → Parameters m s → Value s
    | .number, _ => x
    | .function, f => nomatch f
    | .functional, i => F i
  φ.1.Realize standard free (fun {s} (i : TypedFirstOrder.BoundVariable [] s) ↦ by cases i)

end ThirdOrderArithmetic

/-- **The class Σ²₁ of existential third-order arithmetic.** A set of natural numbers is in
`Σ²₁` if membership of $x$ is expressed by the existence of $k+1$ functionals, for some
natural number $k$, satisfying a fixed arithmetic formula. The formula uses the standard
signature $(0,1,+,\cdot,<)$ and application; its only free variables are among $x$ and those
functionals. It may quantify existentially and universally over natural numbers (including
zero) and functions $\mathbb{N} \to \mathbb{N}$. Each functional has type
$(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$.

Source: [M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann,
*HyperLTL Satisfiability Is Highly Undecidable, HyperCTL\* is Even Harder*
(§2.3)][fortin2025hyperltl-arxiv-v5] (not read; unverified). -/
def IsSigmaTwoOne (S : Set ℕ) : Prop :=
  ∃ (k : ℕ) (φ : ThirdOrderArithmetic.Matrix (k + 1)), ∀ x : ℕ,
    x ∈ S ↔ ∃ F : Fin (k + 1) → (ℕ → ℕ) → ℕ, φ.Realize x F

end Cslib.Decidability
