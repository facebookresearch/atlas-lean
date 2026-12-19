/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace WiedemannTower

noncomputable section

/-- A commutative binary algebra with the preceding tower generator. -/
structure Stage where
  Carrier : Type
  [commRing : CommRing Carrier]
  [algebra : Algebra (ZMod 2) Carrier]
  previous : Carrier

attribute [instance] Stage.commRing Stage.algebra

/-- The polynomial X² + p·X + 1 over a stage, where p is the stage's preceding generator; the
next stage is the quotient by it. -/
def quadratic (s : Stage) : Polynomial s.Carrier :=
  Polynomial.X ^ 2 + Polynomial.C s.previous * Polynomial.X + 1

/-- The base stage: the two-element field F₂, with preceding generator 1. -/
def base : Stage where
  Carrier := ZMod 2
  commRing := inferInstance
  algebra := inferInstance
  previous := 1

/-- The next stage: the quotient s[X]/(X² + p·X + 1) of the polynomial ring over the stage s,
where p is the preceding generator of s; its preceding generator is the class of X. -/
def next (s : Stage) : Stage where
  Carrier := AdjoinRoot (quadratic s)
  commRing := inferInstance
  algebra := inferInstance
  previous := AdjoinRoot.root (quadratic s)

/-- The stages of the tower: stage 0 is the base stage F₂, and stage n + 1 is the next stage of
stage n. -/
def stage : ℕ → Stage
  | 0 => base
  | n + 1 => next (stage n)

/-- The carrier of the stage of height `n`. -/
abbrev Tower (n : ℕ) : Type := (stage n).Carrier

/-- The natural coefficient homomorphism into the next polynomial quotient. -/
def inclusion (n : ℕ) : Tower n →+* Tower (n + 1) :=
  AdjoinRoot.of (quadratic (stage n))

/-- All preceding generators transported to a common stage. -/
def generator : (n : ℕ) → Fin n → Tower n
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (stage (n + 1)).previous
      (fun j => inclusion n (generator n j))

/-- The multilinear product associated to a subset of generator indices. -/
def monomial (n : ℕ) (S : Finset (Fin n)) : Tower n :=
  ∏ j ∈ S, generator n j

/-- **Wiedemann towers of binary fields.** Starting with `ZMod 2`, successively quotient by
`X² + previous * X + 1`, where the preceding generator at height zero is one.
Each stage is a field with `2^(2^n)` elements, and the natural coefficient map embeds it
as a subfield of the next stage. Products of the transported generators over subsets of
`Fin n` form a binary basis. The unique coefficients, indexed by these `2^n` subsets,
give the canonical `2^n`-bit representation.

Sources: Doug Wiedemann, *An Iterated Quadratic Extension of GF(2)*, Fibonacci Quarterly
(1988); Benjamin E. Diamond and Jim Posen, *Succinct Arguments over Towers of Binary Fields*,
EUROCRYPT (2025), IACR ePrint 2023/1784. -/
theorem_wanted binaryFields (n : ℕ) :
    IsField (Tower n) ∧
    Nat.card (Tower n) = 2 ^ (2 ^ n) ∧
    Function.Injective (inclusion n) ∧
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
    ∃ b : Module.Basis (Finset (Fin n)) (ZMod 2) (Tower n),
      (∀ S, b S = monomial n S) ∧
      ∀ x : Tower n, ∃! c : Finset (Fin n) → ZMod 2, x = ∑ S, c S • b S

end

end WiedemannTower

end
