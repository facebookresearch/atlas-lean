/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFAxioms

/-!
# The well-ordering principle in the language of ZF

The order is itself a set in the structure, not a relation chosen in the metatheory.
We use the single binary symbol of `Language.graph` for membership, as in `ZFTheory`.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation "#ₛ" i => Term.var (Sum.inr i)
local notation:50 i:51 " ∈ₒ " j:51 => Language.adj.boundedFormula₂ (#ₛ i) (#ₛ j)
local notation:50 i:51 " =ₒ " j:51 => Term.bdEqual (#ₛ i) (#ₛ j)
local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

/-- **Well-ordering principle (WO).** This sentence of first-order set theory with equality
and membership says that each set `X`, including the empty set, has a well-order `R ⊆ X × X`.
Write `a ≤ b` when the Kuratowski pair `{{a}, {a, b}}` belongs to `R`. This relation must be
total (including `a = b`), antisymmetric and transitive on `X`, and each nonempty set `S ⊆ X`
must contain an `m` with `m ≤ t` for every `t ∈ S`.

Source: [J. Pila, *B1.2 Set Theory* (§15, p. 41)][pila2022settheory] (not read; unverified). -/
def wellOrderingPrinciple : Language.graph.Sentence :=
  let pair {n : ℕ} (p a b : Fin n) : Language.graph.BoundedFormula Empty n :=
    let z := Fin.last n
    ((z ∈ₒ p.castSucc).iff ((z =ₒ a.castSucc) ⊔ (z =ₒ b.castSucc))).all
  let orderedPair {n : ℕ} (p a b : Fin n) : Language.graph.BoundedFormula Empty n :=
    let s := Fin.last n
    let t := Fin.last (n + 1)
    (pair s a.castSucc a.castSucc ⊓ (pair t a.castSucc.castSucc b.castSucc.castSucc ⊓
      pair p.castSucc.castSucc s.castSucc t).ex).ex
  let rel {n : ℕ} (r a b : Fin n) : Language.graph.BoundedFormula Empty n :=
    let p := Fin.last n
    ((p ∈ₒ r.castSucc) ⊓ orderedPair p a.castSucc b.castSucc).ex
  -- Levels 0 and 1 stand for X and R throughout. Each new binder takes the next level.
  let relation : Language.graph.BoundedFormula Empty 2 :=
    ((2 ∈ₒ 1).imp ((3 ∈ₒ 0) ⊓ ((4 ∈ₒ 0) ⊓ orderedPair 2 3 4).ex).ex).all
  let total : Language.graph.BoundedFormula Empty 2 :=
    ((2 ∈ₒ 0).imp ((3 ∈ₒ 0).imp (rel 1 2 3 ⊔ rel 1 3 2))).all.all
  let antisymm : Language.graph.BoundedFormula Empty 2 :=
    ((2 ∈ₒ 0).imp ((3 ∈ₒ 0).imp ((rel 1 2 3).imp ((rel 1 3 2).imp (2 =ₒ 3))))).all.all
  let transitive : Language.graph.BoundedFormula Empty 2 :=
    ((2 ∈ₒ 0).imp ((3 ∈ₒ 0).imp ((4 ∈ₒ 0).imp
      ((rel 1 2 3).imp ((rel 1 3 4).imp (rel 1 2 4)))))).all.all.all
  let least : Language.graph.BoundedFormula Empty 2 :=
    (((3 ∈ₒ 2).imp (3 ∈ₒ 0)).all.imp (((3 ∈ₒ 2).ex).imp
      ((3 ∈ₒ 2) ⊓ ((4 ∈ₒ 2).imp (rel 1 3 4)).all).ex)).all
  (relation ⊓ (total ⊓ (antisymm ⊓ (transitive ⊓ least)))).ex.all

-- Read back the sentence in any membership structure, without assuming the axioms of ZF.
theorem realize_wellOrderingPrinciple {M : Type*} [Language.graph.Structure M] :
    M ⊨ wellOrderingPrinciple ↔
      let pair := fun p a b : M ↦ ∀ z : M, z ∈ₛ p ↔ z = a ∨ z = b
      let orderedPair := fun p a b : M ↦ ∃ s, pair s a a ∧ ∃ t, pair t a b ∧ pair p s t
      ∀ X : M, ∃ R : M,
        let le := fun a b : M ↦ ∃ p, p ∈ₛ R ∧ orderedPair p a b
        (∀ p, p ∈ₛ R → ∃ a, a ∈ₛ X ∧ ∃ b, b ∈ₛ X ∧ orderedPair p a b) ∧
        (∀ a b, a ∈ₛ X → b ∈ₛ X → le a b ∨ le b a) ∧
        (∀ a b, a ∈ₛ X → b ∈ₛ X → le a b → le b a → a = b) ∧
        (∀ a b c, a ∈ₛ X → b ∈ₛ X → c ∈ₛ X → le a b → le b c → le a c) ∧
        (∀ S : M, (∀ t, t ∈ₛ S → t ∈ₛ X) → (∃ t, t ∈ₛ S) →
          ∃ m, m ∈ₛ S ∧ ∀ t, t ∈ₛ S → le m t) := by
  simp only [wellOrderingPrinciple, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_iff,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [Subsingleton.elim (default : Fin 0 → M) ![], Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

end Cslib.Logic.FOL
