/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.ZFAxioms

/-! # Cardinal comparability in the language of ZF -/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation "#ₛ" i => Term.var (Sum.inr i)
local notation:50 i:51 " ∈ₒ " j:51 => Language.adj.boundedFormula₂ (#ₛ i) (#ₛ j)
local notation:50 i:51 " =ₒ " j:51 => Term.bdEqual (#ₛ i) (#ₛ j)
local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

/-- **Cardinal comparability (CC)** in the language of `ZFTheory`: for all sets `A` and `B`,
there is an injection from `A` into `B` or from `B` into `A`. Each injection is itself a set,
the graph of a total single-valued function, with `(x, y)` encoded as `{{x}, {x, y}}`.

Source: [Jonathan Pila, *B1.2 Set Theory* (§15, p. 41) (not read; unverified)][pila2022set]. -/
def cardinalComparability : Language.graph.Sentence :=
  let unordered {n : ℕ} (p x y : Fin n) : Language.graph.BoundedFormula Empty n :=
    let z := Fin.last n
    ((z ∈ₒ p.castSucc).iff ((z =ₒ x.castSucc) ⊔ (z =ₒ y.castSucc))).all
  let ordered {n : ℕ} (p x y : Fin n) : Language.graph.BoundedFormula Empty n :=
    let s := (Fin.last n).castSucc
    let t := Fin.last (n + 1)
    (unordered s x.castSucc.castSucc x.castSucc.castSucc ⊓
      (unordered t x.castSucc.castSucc y.castSucc.castSucc ⊓
        unordered p.castSucc.castSucc s t)).ex.ex
  let edge {n : ℕ} (f x y : Fin n) : Language.graph.BoundedFormula Empty n :=
    let p := Fin.last n
    ((p ∈ₒ f.castSucc) ⊓ ordered p x.castSucc y.castSucc).ex
  -- Levels 0 and 1 name the two sets, and level 2 names the graph in each disjunct.
  let injects (a b : Fin 2) : Language.graph.BoundedFormula Empty 2 :=
    let typed : Language.graph.BoundedFormula Empty 3 :=
      ((3 ∈ₒ 2).imp ((4 ∈ₒ a.castAdd 4) ⊓ ((5 ∈ₒ b.castAdd 4) ⊓ ordered 3 4 5)).ex.ex).all
    let total : Language.graph.BoundedFormula Empty 3 :=
      ((3 ∈ₒ a.castAdd 2).imp ((4 ∈ₒ b.castAdd 3) ⊓ edge 2 3 4).ex).all
    let singleValued : Language.graph.BoundedFormula Empty 3 :=
      ((edge 2 3 4 ⊓ edge 2 3 5).imp (4 =ₒ (5 : Fin 6))).all.all.all
    let injective : Language.graph.BoundedFormula Empty 3 :=
      ((edge 2 3 5 ⊓ edge 2 4 5).imp (3 =ₒ (4 : Fin 6))).all.all.all
    (typed ⊓ (total ⊓ (singleValued ⊓ injective))).ex
  (injects 0 1 ⊔ injects 1 0).all.all

/-- A structure for the membership language satisfies `cardinalComparability` exactly when
for every two sets it contains a graph of an injection in at least one direction. All graph
members must be Kuratowski pairs of elements of the indicated sets, every input must have an
output, and neither coordinate can occur with two distinct values of the other. -/
theorem_wanted realize_cardinalComparability_iff (M : Type*) [Language.graph.Structure M] :
    let unordered (p x y : M) := ∀ z : M, z ∈ₛ p ↔ z = x ∨ z = y
    let ordered (p x y : M) := ∃ s t : M, unordered s x x ∧ unordered t x y ∧ unordered p s t
    let edge (f x y : M) := ∃ p : M, p ∈ₛ f ∧ ordered p x y
    let injects (a b : M) := ∃ f : M,
      (∀ p : M, p ∈ₛ f → ∃ x y : M, x ∈ₛ a ∧ y ∈ₛ b ∧ ordered p x y) ∧
      (∀ x : M, x ∈ₛ a → ∃ y : M, y ∈ₛ b ∧ edge f x y) ∧
      (∀ x y z : M, edge f x y ∧ edge f x z → y = z) ∧
      (∀ x y z : M, edge f x z ∧ edge f y z → x = y)
    M ⊨ cardinalComparability ↔ ∀ a b : M, injects a b ∨ injects b a

end Cslib.Logic.FOL
