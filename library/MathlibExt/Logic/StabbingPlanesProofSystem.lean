/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Stabbing planes proof system
-/

@[expose] public section

namespace MathlibExt.Logic.StabbingPlanesProofSystemWanted

open scoped BigOperators

inductive SPTree (n : ℕ) where
  | leaf (S : Finset ((Fin n → ℤ) × ℤ)) : SPTree n
  | node (S : Finset ((Fin n → ℤ) × ℤ)) (a : Fin n → ℤ) (b : ℤ)
    (L R : SPTree n) : SPTree n

def rootIneqs {n : ℕ} : SPTree n → Finset ((Fin n → ℤ) × ℤ)
  | .leaf S => S
  | .node S _ _ _ _ => S

def evalLine {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  (fun i => (a i : ℝ)) ⬝ᵥ x

def polytopeOf {n : ℕ} (S : Finset ((Fin n → ℤ) × ℤ)) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ s : ↥S, evalLine s.val.1 x ≥ (s.val.2 : ℝ)

def intBitLength (z : ℤ) : ℕ := z.natAbs.log2 + 1

def queryBitLength {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : ℕ :=
  max (Finset.univ.sup (fun i => intBitLength (a i))) (intBitLength b)

def treeSize {n : ℕ} : SPTree n → ℕ
  | .leaf _ => 1
  | .node _ _ _ L R => 1 + treeSize L + treeSize R

def treeDepth {n : ℕ} : SPTree n → ℕ
  | .leaf _ => 0
  | .node _ _ _ L R => max (treeDepth L) (treeDepth R) + 1

def treeCoeffSize {n : ℕ} : SPTree n → ℕ
  | .leaf _ => 0
  | .node _ a b L R =>
    max (queryBitLength a b) (max (treeCoeffSize L) (treeCoeffSize R))

/-- **Integer queries split the tree; nonnegative certificates close its leaves.**
For every natural number `n` and finite system `F : Finset ((Fin n → ℤ) × ℤ)`,
the tuple `(IsRef, size, depth, coeffSize)` is specified by
`IsRef T ↔ rootIneqs T = F ∧ Aux T` (the root is `P_F = polytopeOf F ⊆ [0,1]^n`,
given by the box `0 ≤ x i ≤ 1` plus `evalLine a x ≥ b` for `(a, b) ∈ F`, where
`evalLine a x = (a : Fin n → ℝ) ⬝ᵥ x`) for an `Aux` satisfying, for every `S`,
`Aux (leaf S)` iff there are `w0 w1 : Fin n → ℝ` and `wS : ↥S → ℝ`, all nonnegative,
with `w0 i - w1 i + ∑ s, wS s * a_s(i) = 0` for all `i` and
`-(∑ j, w1 j) + ∑ s, wS s * b_s ≥ 1` (a nonnegative combination of the defining
inequalities — the box plus `S` — yielding `0 ≥ 1`), and, for every `S a b L R`,
`Aux (node S a b L R)` iff `rootIneqs L = insert (a, b) S ∧
rootIneqs R = insert (-a, 1 - b) S ∧ Aux L ∧ Aux R` (the children
`Q ∩ {a·x ≥ b}` and `Q ∩ {a·x ≤ b - 1}`, discarding `b - 1 < a·x < b`); together
with `size T = treeSize T` (`1` at leaves, `1 + size L + size R` at nodes),
`depth T = treeDepth T` (`0` at leaves, `max + 1` at nodes), and
`coeffSize T = treeCoeffSize T` (`0` for query-free trees, otherwise the maximum
`queryBitLength` over queries), where
`queryBitLength a b = max (sup_i bitLength (a i)) (bitLength b)` and
`bitLength z = z.natAbs.log2 + 1` for every integer `z`: the bit length is one for zero and
one plus the floor of the base-two logarithm of the magnitude for every nonzero integer.

Source: P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi,
R. Robere, “Stabbing planes”, ITCS 2018, https://arxiv.org/abs/1710.03219.

Source: N. Fleming, P. Kothari, T. Pitassi, “Semialgebraic proofs and efficient algorithm design”,
Foundations and Trends in Theoretical Computer Science 14 (2019),
https://doi.org/10.1561/0400000086. -/
public def stabbing_planes_refutation (n : ℕ)
    (F : Finset ((Fin n → ℤ) × ℤ)) :
    { P : (SPTree n → Prop) × (SPTree n → ℕ) × (SPTree n → ℕ) × (SPTree n → ℕ) //
      (∃ Aux : SPTree n → Prop,
        (∀ S, Aux (SPTree.leaf S) ↔
          ∃ w0 w1 : Fin n → ℝ, ∃ wS : ↥S → ℝ,
            (∀ i, 0 ≤ w0 i) ∧ (∀ i, 0 ≤ w1 i) ∧ (∀ s, 0 ≤ wS s) ∧
            (∀ i, w0 i - w1 i + ∑ s, wS s * (s.val.1 i : ℝ) = 0) ∧
            (-(∑ j, w1 j) + ∑ s, wS s * (s.val.2 : ℝ) ≥ 1)) ∧
        (∀ S a b L R, Aux (SPTree.node S a b L R) ↔
          rootIneqs L = Insert.insert (a, b) S ∧
          rootIneqs R = Insert.insert (-a, 1 - b) S ∧
          Aux L ∧ Aux R) ∧
        ∀ T, P.1 T ↔ rootIneqs T = F ∧ Aux T) ∧
      (∀ T, P.2.1 T = treeSize T) ∧
      (∀ T, P.2.2.1 T = treeDepth T) ∧
      ∀ T, P.2.2.2 T = treeCoeffSize T } :=
  let refutes : SPTree n → Prop := fun T =>
    SPTree.rec (motive := fun _ => Prop)
      (fun S => ∃ w0 w1 : Fin n → ℝ, ∃ wS : ↥S → ℝ,
        (∀ i, 0 ≤ w0 i) ∧ (∀ i, 0 ≤ w1 i) ∧ (∀ s, 0 ≤ wS s) ∧
        (∀ i, w0 i - w1 i + ∑ s, wS s * (s.val.1 i : ℝ) = 0) ∧
        (-(∑ j, w1 j) + ∑ s, wS s * (s.val.2 : ℝ) ≥ 1))
      (fun S a b L R hL hR => rootIneqs L = Insert.insert (a, b) S ∧
        rootIneqs R = Insert.insert (-a, 1 - b) S ∧ hL ∧ hR) T
  ⟨(fun T => rootIneqs T = F ∧ refutes T, treeSize, treeDepth, treeCoeffSize),
    ⟨refutes, fun _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end MathlibExt.Logic.StabbingPlanesProofSystemWanted
