/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFAxioms

/-!
# Zorn's lemma in the language of ZF

The order and the chains are sets in the object language. In particular, a chain ranges
only over objects of the structure, not over arbitrary subsets in the metatheory.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation "BF" => Language.graph.BoundedFormula Empty
local notation:50 i:51 " ∈ₒ " j:51 =>
  Language.adj.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))
local notation:50 i:51 " =ₒ " j:51 => Term.bdEqual (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

/-- **Zorn's lemma as a sentence of set theory.** For every set `A` and every partial order
`R` on `A`, if each linearly ordered subset of `A` (including the empty subset) has an upper
bound in `A`, some `m ∈ A` has no strictly larger element in `A`. The language of `ZFTheory`
has equality and membership only: `x ≤ y` means that the Kuratowski pair `{{x}, {x, y}}`
belongs to `R`.

Source: [Peter Koepke, *Set Theory*
(§7, Definition 73 and Theorem 74, p. 29)][koepke2018settheory] (not read; unverified). -/
def zornLemmaSentence : Language.graph.Sentence :=
  -- Append a fresh variable at the end of the context for each quantifier.
  let pair {n : ℕ} (p x y : Fin n) : BF n :=
    ((Fin.last n ∈ₒ p.castSucc).iff
      ((Fin.last n =ₒ x.castSucc) ⊔ (Fin.last n =ₒ y.castSucc))).all
  let orderedPair {n : ℕ} (p x y : Fin n) : BF n :=
    let s := (Fin.last n).castSucc
    let t := Fin.last (n + 1)
    let a := x.castSucc.castSucc
    (pair s a a ⊓ (pair t a y.castSucc.castSucc ⊓ pair p.castSucc.castSucc s t)).ex.ex
  let relates {n : ℕ} (r x y : Fin n) : BF n :=
    ((Fin.last n ∈ₒ r.castSucc) ⊓ orderedPair (Fin.last n) x.castSucc y.castSucc).ex
  -- Slots 0 and 1 hold A and R throughout. First require R ⊆ A × A.
  let typed : BF 2 :=
    ((2 ∈ₒ 1).imp ((3 ∈ₒ 0) ⊓ ((4 ∈ₒ 0) ⊓ orderedPair (2 : Fin 5) 3 4)).ex.ex).all
  let refl : BF 2 := ((2 ∈ₒ 0).imp (relates (1 : Fin 3) 2 2)).all
  let antisymm : BF 2 :=
    (((2 ∈ₒ 0) ⊓ (3 ∈ₒ 0) ⊓ relates (1 : Fin 4) 2 3 ⊓ relates 1 3 2).imp (2 =ₒ 3)).all.all
  let trans : BF 2 :=
    (((2 ∈ₒ 0) ⊓ (3 ∈ₒ 0) ⊓ (4 ∈ₒ 0) ⊓ relates (1 : Fin 5) 2 3 ⊓ relates 1 3 4).imp
      (relates 1 2 4)).all.all.all
  -- Slot 2 holds the chain. Slot 3 in the bound clause holds its upper bound.
  let subset : BF 3 := ((3 ∈ₒ 2).imp (3 ∈ₒ 0) : BF 4).all
  let total : BF 3 :=
    (((3 ∈ₒ 2) ⊓ (4 ∈ₒ 2)).imp (relates (1 : Fin 5) 3 4 ⊔ relates 1 4 3)).all.all
  let bounded : BF 3 :=
    ((3 ∈ₒ 0) ⊓ ((4 ∈ₒ 2).imp (relates (1 : Fin 5) 4 3)).all).ex
  let inductiveOrder := (subset.imp (total.imp bounded)).all
  let hasMaximal : BF 2 :=
    ((2 ∈ₒ 0) ⊓ (((3 ∈ₒ 0) ⊓ relates (1 : Fin 4) 2 3).imp (3 =ₒ 2)).all).ex
  ((typed ⊓ refl ⊓ antisymm ⊓ trans).imp (inductiveOrder.imp hasMaximal)).all.all

local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

/-- In any structure for the membership language, `zornLemmaSentence` holds exactly when
for each carrier `A` and partial order `R` coded by Kuratowski pairs on `A`, boundedness in
`A` of all chains represented in the structure, including any empty chain, implies existence
of a maximal member of `A`. No axioms of ZF are assumed in this interpretation. -/
theorem realize_zornLemmaSentence {M : Type*} [Language.graph.Structure M] :
    M ⊨ zornLemmaSentence ↔
      let pair (p x y : M) := ∀ u : M, u ∈ₛ p ↔ u = x ∨ u = y
      let orderedPair (p x y : M) := ∃ s t : M, pair s x x ∧ pair t x y ∧ pair p s t
      ∀ A R : M,
        let le (x y : M) := ∃ p : M, p ∈ₛ R ∧ orderedPair p x y
        (∀ p : M, p ∈ₛ R → ∃ x y : M, x ∈ₛ A ∧ y ∈ₛ A ∧ orderedPair p x y) →
        (∀ x : M, x ∈ₛ A → le x x) →
        (∀ x y : M, x ∈ₛ A → y ∈ₛ A → le x y → le y x → x = y) →
        (∀ x y z : M, x ∈ₛ A → y ∈ₛ A → z ∈ₛ A → le x y → le y z → le x z) →
        (∀ c : M, (∀ x : M, x ∈ₛ c → x ∈ₛ A) →
          (∀ x y : M, x ∈ₛ c → y ∈ₛ c → le x y ∨ le y x) →
          ∃ b : M, b ∈ₛ A ∧ ∀ x : M, x ∈ₛ c → le x b) →
        ∃ m : M, m ∈ₛ A ∧ ∀ y : M, y ∈ₛ A → le m y → y = m := by
  simp only [Sentence.Realize, ← Formula.boundedFormula_realize_eq_realize _ _ ![],
    zornLemmaSentence, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, and_imp]
  rfl

end Cslib.Logic.FOL
