/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **Matching witnesses for the disjointness reduction.** For two subsets $X,Y$ of $[m]$, on
$3m+2$ vertices Alice can specify $m+1$ pairwise vertex-disjoint two-element edges from $X$
alone, and Bob can specify $m$ cover vertices from $Y$ alone. In the graph of all edges incident
to Bob's cover, the missing Alice edges are exactly the distinguished edge and one further edge
for every index in $X\cap Y$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
R. Raz and A. Wigderson, *Monotone Circuits for Matching Require Linear Depth*,
<https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/RAN/MATCHING/matching.pdf>,
§3, proofs of Propositions 3.3–3.4, encode disjointness by equality of ternary symbols and
encode each symbol by a point or its complementary pair in a triple. The extra edge and the
exact witness identity on $3m+2$ vertices are proved here. -/
theorem matching_disjointness_witness_gadget (m : ℕ) :
    let V := (Fin m × Fin 3) ⊕ Bool
    ∃ (E : Finset (Fin m) → Option (Fin m) → Finset V) (C : Finset (Fin m) → Finset V),
      (∀ X i, (E X i).card = 2) ∧ (∀ X i j, i ≠ j → Disjoint (E X i) (E X j)) ∧
      (∀ Y, (C Y).card = m) ∧ ∀ X Y i,
        Disjoint (E X i) (C Y) ↔ i = none ∨ ∃ j ∈ X ∩ Y, i = some j := by
  classical
  intro V
  let E (X : Finset (Fin m)) : Option (Fin m) → Finset V
    | none => {Sum.inr false, Sum.inr true}
    | some i => {Sum.inl (i, 2), Sum.inl (i, if i ∈ X then 1 else 0)}
  let center (Y : Finset (Fin m)) (i : Fin m) : V := Sum.inl (i, if i ∈ Y then 0 else 2)
  let C (Y : Finset (Fin m)) := univ.image (center Y)
  refine ⟨E, C, ?_, ?_, ?_, ?_⟩
  · intro X i; cases i with
    | none => apply card_pair; intro e; exact Bool.noConfusion (Sum.inr.inj e)
    | some j =>
      by_cases h : j ∈ X <;> simp only [E,h,ite_true,ite_false] <;> apply card_pair <;> intro e <;>
        first | exact (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.snd (Sum.inl.inj e))
              | exact (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.snd (Sum.inl.inj e))
  · intro X i j ne
    apply disjoint_left.mpr
    intro v hi hj
    cases i <;> cases j <;> simp_all [E] <;> aesop
  · intro Y
    have inj : Function.Injective (center Y) := fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)
    simp [C,card_image_of_injective _ inj]
  · intro X Y i; cases i with
    | none => simp [E,C,center,disjoint_left]
    | some i =>
      by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
        simp [C,center,E,disjoint_left,hx,hy] <;> aesop

end MathlibExt.Computability.CommunicationComplexity
