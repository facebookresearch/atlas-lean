/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.SetTheory.Language

/-!
# ZFC in the pure membership language

The membership language and the six finite Zermelo axioms are reused from
`Zermelo`. The regularity and choice axioms and the full separation and
replacement schemas are actual Mathlib first-order sentences. Every finite
parameter tuple is universally
closed. Schema formulas may have arbitrary unbounded quantifiers. Choice is
expressed by a set of Kuratowski pairs choosing exactly one member from each
nonempty set in a given family, with no extraneous pairs.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§2, material set axioms and Kuratowski pairs, pp.5-8)][shulman2018materialStructural]
-/

@[expose] public section

namespace FirstOrder.SetTheory

/-- A set has no members. -/
def isEmpty {n : ℕ} (x : BoundedTerm n) : BoundedFormula n :=
  (mem (bvar (Fin.last n)) (weakenTerm x)).not.all

/-- A set consists of exactly the two specified members. -/
def isPair {n : ℕ} (x y p : BoundedTerm n) : BoundedFormula n :=
  ((mem (bvar (Fin.last n)) (weakenTerm p)).iff
    (.equal (bvar (Fin.last n)) (weakenTerm x) ⊔
      .equal (bvar (Fin.last n)) (weakenTerm y))).all

/-- The set p is the Kuratowski pair of x and y. -/
def isOrderedPair {n : ℕ} (x y p : BoundedTerm n) : BoundedFormula n :=
  let x' := weakenTerm (weakenTerm x)
  let y' := weakenTerm (weakenTerm y)
  let p' := weakenTerm (weakenTerm p)
  let s := bvar (Fin.castSucc (Fin.last n))
  let t := bvar (Fin.last (n + 1))
  ((isPair x' x' s ⊓ isPair x' y' t) ⊓ isPair s t p').ex.ex

/-- The Kuratowski pair of x and y belongs to a set c. -/
def orderedPairMem {n : ℕ} (x y c : BoundedTerm n) : BoundedFormula n :=
  (isOrderedPair (weakenTerm x) (weakenTerm y) (bvar (Fin.last n)) ⊓
    mem (bvar (Fin.last n)) (weakenTerm c)).ex

/-- Extensionality asserts equality of sets with the same members. -/
def extensionality : language.Sentence :=
  FirstOrder.Language.SetMembership.extensionalitySentence

/-- An empty set exists. -/
def emptySet : language.Sentence :=
  FirstOrder.Language.SetMembership.emptySentence

/-- Every two sets admit their unordered pair. -/
def pairing : language.Sentence :=
  FirstOrder.Language.SetMembership.pairingSentence

/-- The union of every set exists. -/
def union : language.Sentence :=
  FirstOrder.Language.SetMembership.unionSentence

/-- Every set admits a power set. -/
def powerSet : language.Sentence :=
  FirstOrder.Language.SetMembership.powersetSentence

/-- A set containing the empty set and closed under successor exists. -/
def infinity : language.Sentence :=
  FirstOrder.Language.SetMembership.infinitySentence

/-- Every nonempty set has a member disjoint from that set. -/
def foundation : language.Sentence :=
  ((mem (bvar 1) (bvar 0)).ex.imp
    (mem (bvar 1) (bvar 0) ⊓
      ((mem (bvar 2) (bvar 1)).imp (mem (bvar 2) (bvar 0)).not).all).ex).all

/-- Every family of nonempty sets has a set coding a choice function on exactly that family. -/
def choice : language.Sentence :=
  (((mem (bvar 1) (bvar 0)).imp (mem (bvar 2) (bvar 1)).ex).all.imp
    (((mem (bvar 2) (bvar 0)).imp
      ((mem (bvar 3) (bvar 2) ⊓ orderedPairMem (bvar 2) (bvar 3) (bvar 1)) ⊓
        ((mem (bvar 4) (bvar 2) ⊓ orderedPairMem (bvar 2) (bvar 4) (bvar 1)).imp
          (.equal (bvar 4) (bvar 3))).all).ex).all ⊓
      ((mem (bvar 2) (bvar 1)).imp
        ((mem (bvar 3) (bvar 0) ⊓ mem (bvar 4) (bvar 3)) ⊓
          isOrderedPair (bvar 3) (bvar 4) (bvar 2)).ex.ex).all).ex).all

/-- Insert one distinguished variable alongside an arbitrary finite parameter tuple. -/
def instantiateOne {n k : ℕ} (φ : language.Formula (Fin (n + 1)))
    (params : Fin n → Fin k) (x : Fin k) : BoundedFormula k :=
  FirstOrder.Language.BoundedFormula.relabel
    (fun i => (Sum.inr (Fin.lastCases x params i) : Empty ⊕ Fin k)) φ

/-- Insert two distinguished variables alongside an arbitrary finite parameter tuple. -/
def instantiateTwo {n k : ℕ} (φ : language.Formula (Fin (n + 2)))
    (params : Fin n → Fin k) (x y : Fin k) : BoundedFormula k :=
  FirstOrder.Language.BoundedFormula.relabel
    (fun i => (Sum.inr (Fin.lastCases y (Fin.lastCases x params) i) : Empty ⊕ Fin k)) φ

/-- Full separation, with every ambient parameter universally quantified. -/
def separation (n : ℕ) (φ : language.Formula (Fin (n + 1))) : language.Sentence :=
  ((mem (bvar (Fin.last (n + 2))) (bvar (Fin.castSucc (Fin.last (n + 1))))).iff
    (mem (bvar (Fin.last (n + 2))) (bvar (Fin.castSucc (Fin.castSucc (Fin.last n)))) ⊓
      instantiateOne φ (Fin.castAdd 3) (Fin.last (n + 2)))).all.ex.all.alls

/-- Full replacement, with unique images and every ambient parameter universally closed. -/
def replacement (n : ℕ) (φ : language.Formula (Fin (n + 2))) : language.Sentence :=
  let premise : BoundedFormula (n + 1) :=
    ((mem (bvar (Fin.last (n + 1))) (bvar (Fin.castSucc (Fin.last n)))).imp
      (instantiateTwo φ (Fin.castAdd 3) (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)) ⊓
        ((instantiateTwo φ (Fin.castAdd 4)
          (Fin.castSucc (Fin.castSucc (Fin.last (n + 1)))) (Fin.last (n + 3))).imp
          (.equal (bvar (Fin.last (n + 3))) (bvar (Fin.castSucc (Fin.last (n + 2)))))).all).ex).all
  let conclusion : BoundedFormula (n + 1) :=
    ((mem (bvar (Fin.last (n + 2))) (bvar (Fin.castSucc (Fin.last (n + 1))))).iff
      (mem (bvar (Fin.last (n + 3)))
          (bvar (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last n))))) ⊓
        instantiateTwo φ (Fin.castAdd 4) (Fin.last (n + 3))
          (Fin.castSucc (Fin.last (n + 2)))).ex).all.ex
  (premise.imp conclusion).all.alls

/-- Witness-bounding collection, retaining an arbitrary finite parameter tuple.

This is the fixed first-order statement later derived from ZFC; it is not an additional member of
`zfc`. Unlike replacement, its premise requires existence rather than a literally unique image.
This helper does not require every member of the bounding set to be an image, unlike the
bi-entire formulation of collection in Shulman, §2. -/
def collection (n : ℕ) (φ : language.Formula (Fin (n + 2))) : language.Sentence :=
  let premise : BoundedFormula (n + 1) :=
    ((mem (bvar (Fin.last (n + 1))) (bvar (Fin.castSucc (Fin.last n)))).imp
      (instantiateTwo φ (Fin.castAdd 3) (Fin.castSucc (Fin.last (n + 1)))
        (Fin.last (n + 2))).ex).all
  let conclusion : BoundedFormula (n + 1) :=
    (((mem (bvar (Fin.last (n + 2)))
        (bvar (Fin.castSucc (Fin.castSucc (Fin.last n))))).imp
      ((mem (bvar (Fin.last (n + 3)))
          (bvar (Fin.castSucc (Fin.castSucc (Fin.last (n + 1))))) ⊓
        instantiateTwo φ (Fin.castAdd 4) (Fin.castSucc (Fin.last (n + 2)))
          (Fin.last (n + 3))).ex)).all).ex
  (premise.imp conclusion).all.alls

/-- ZFC consists of its finite axioms and all full separation and replacement instances.

Source: [M. Shulman, *Comparing material and structural set theories*
(§2, material set axioms, pp.5-8)][shulman2018materialStructural]. -/
def zfc : language.Theory :=
  {ψ | ψ = extensionality ∨ ψ = emptySet ∨ ψ = pairing ∨ ψ = union ∨ ψ = powerSet ∨
    ψ = infinity ∨ ψ = foundation ∨ ψ = choice ∨
      (∃ n φ, ψ = separation n φ) ∨ ∃ n φ, ψ = replacement n φ}

end FirstOrder.SetTheory
