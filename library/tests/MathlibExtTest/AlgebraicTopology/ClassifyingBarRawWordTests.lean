/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.ClassifyingNerveData
import Mathlib.GroupTheory.Perm.Finite
meta import Mathlib.Tactic.FinCases

/-!
# Raw nested words and noncommutative nerve faces

The bar inputs are nested product values, constructed independently of the tuple-coordinate
inverse. The degree-three comparison is used through the actual data isomorphism and its
face law. Its two middle faces multiply the adjacent permutations in their displayed order.
-/

open CategoryTheory CategoryTheory.Monad
attribute [local instance] typeMonObj pointModObj
noncomputable section
set_option autoImplicit false

namespace ClassifyingBarRawWordTests

private abbrev G := Equiv.Perm (Fin 3)
private abbrev point : Discrete PUnit.{1} := Discrete.mk PUnit.unit
private def u : G := Equiv.swap 0 2
private def v : G := Equiv.swap 1 2
private def rawTwo : (barEvalData G point).obj 2 :=
  Equiv.cast rfl (PUnit.unit, (u, (v, PUnit.unit)))
private def rawThree : (barEvalData G point).obj 3 :=
  Equiv.cast rfl (PUnit.unit, (u, (v, (u, PUnit.unit))))

private lemma two_coord : barTupleEquiv G point 2 rawTwo = ![u, v] := by
  funext i
  fin_cases i <;> rfl

private lemma three_coord : barTupleEquiv G point 3 rawThree = ![u, v, u] := by
  funext i
  fin_cases i <;> rfl

private lemma iso_coord (n : ℕ) (x : (barEvalData G point).obj n) :
    nerveTupleEquiv G n ((classifyingNerveDataIso G point).hom.app n x) =
      barTupleEquiv G point n x := by
  change nerveTupleEquiv G n ((nerveTupleEquiv G n).symm (barTupleEquiv G point n x)) = _
  exact (nerveTupleEquiv G n).apply_symm_apply _

private lemma middle_face :
    nerveTupleEquiv G 1 ((nerveOppData G).δ (1 : Fin 3)
      ((classifyingNerveDataIso G point).hom.app 2 rawTwo)) = ![u * v] := by
  have h := ConcreteCategory.congr_hom
    ((classifyingNerveDataIso G point).hom.w_δ (1 : Fin 3)) rawTwo
  calc
    _ = nerveTupleEquiv G 1 ((classifyingNerveDataIso G point).hom.app 1
        ((barEvalData G point).δ (1 : Fin 3) rawTwo)) := congrArg (nerveTupleEquiv G 1) h
    _ = barTupleEquiv G point 1 ((barEvalData G point).δ (1 : Fin 3) rawTwo) := iso_coord 1 _
    _ = tupleMulAt G 1 (![u, v]) 0 :=
      (barTuple_middle_face G point 1 rawTwo 0 1 rfl).trans
        (congrArg (fun w : Fin 2 → G => tupleMulAt G 1 w 0) two_coord)
    _ = _ := by funext i; fin_cases i; rfl

private lemma three_face (k : Fin 2) (i : Fin 4) (hi : i.val = k.val + 1) :
    nerveTupleEquiv G 2 ((nerveOppData G).δ i
      ((classifyingNerveDataIso G point).hom.app 3 rawThree)) =
      tupleMulAt G 2 (![u, v, u]) k := by
  have h := ConcreteCategory.congr_hom ((classifyingNerveDataIso G point).hom.w_δ i) rawThree
  calc
    _ = nerveTupleEquiv G 2 ((classifyingNerveDataIso G point).hom.app 2
        ((barEvalData G point).δ i rawThree)) := congrArg (nerveTupleEquiv G 2) h
    _ = barTupleEquiv G point 2 ((barEvalData G point).δ i rawThree) := iso_coord 2 _
    _ = _ := (barTuple_middle_face G point 2 rawThree k i hi).trans
      (congrArg (fun w : Fin 3 → G => tupleMulAt G 2 w k) three_coord)

example : barTupleEquiv G point 2 rawTwo = ![u, v] := two_coord
example : barTupleEquiv G point 3 rawThree = ![u, v, u] := three_coord

example : nerveTupleEquiv G 3 ((classifyingNerveDataIso G point).hom.app 3 rawThree) =
    ![u, v, u] := (iso_coord 3 _).trans three_coord

example : nerveTupleEquiv G 2 ((nerveOppData G).δ (1 : Fin 4)
    ((classifyingNerveDataIso G point).hom.app 3 rawThree)) = ![u * v, u] := by
  exact (three_face 0 1 rfl).trans (by funext i; fin_cases i <;> rfl)

example : nerveTupleEquiv G 2 ((nerveOppData G).δ (2 : Fin 4)
    ((classifyingNerveDataIso G point).hom.app 3 rawThree)) = ![u, v * u] := by
  exact (three_face 1 2 rfl).trans (by funext i; fin_cases i <;> rfl)

example : (nerveTupleEquiv G 1 ((nerveOppData G).δ (1 : Fin 3)
    ((classifyingNerveDataIso G point).hom.app 2 rawTwo))) 0 ≠ v * u := by
  rw [middle_face]
  decide

end ClassifyingBarRawWordTests
