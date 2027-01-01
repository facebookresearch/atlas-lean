/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopSatDecPolyManyOneRedThreeProcessorUnitJobShop
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to three-processor equal-length job-shop scheduling

Compose the reduction to unit-time job shops with a guard on the decoded task lengths.
The two problems use the same feasibility predicate, but a feasible instance with a common
length other than one could turn a no-instance into a yes-instance without the guard.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop

open BitstringEncoding JobShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def rejected : JobShopSchedulingInstance := (0, [], 0)

private def keepUnit (i : JobShopSchedulingInstance) : JobShopSchedulingInstance :=
  if i.2.1.all (fun job => job.all fun t => decide (t.1 = 1)) then i else rejected

private theorem polyKeepUnit : PolyRaw keepUnit := by
  -- Emit one marker for each nonunit task. The guard succeeds exactly when none are emitted.
  have tasks : PolyRaw (fun i : JobShopSchedulingInstance => i.2.1.flatten) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.flatten
  have unit : PolyRaw (fun p : JobShopSchedulingInstance × (ℕ × ℕ) => decide (p.2.1 = 1)) :=
    ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.const 1)).comp PolyRaw.natEq
  have bad := PolyRaw.listFlatMap (f := fun _ t => if decide (t.1 = 1) then [] else [true])
    tasks (unit.ite PolyRaw.nil (PolyRaw.const [true]))
  unfold keepUnit
  refine PolyRaw.ite ?_ PolyRaw.id (PolyRaw.const rejected)
  refine (((bad.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun i => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.forall_mem_flatten, List.all_eq_true]
  simp

private def fromUnit (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim rejected keepUnit)

/-- **SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors when all tasks have the same
length.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS18], comment; Lenstra and
Rinnooy Kan (1979). -/
public theorem satDec_polyManyOneRed_threeProcessorEqualLengthJobShop :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorEqualLengthJobShopDec := by
  have hc := polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
    polyCanonical_nat))
  have hd := polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat))
  have hp := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    polyKeepUnit rejected
  refine ThreeProcessorUnitJobShop.satDec_polyManyOneRed_threeProcessorUnitJobShop.trans
    ⟨fromUnit, hp.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  classical
  have hr : ¬ RestrictedWellFormed rejected := by simp [RestrictedWellFormed, rejected]
  unfold ThreeProcessorUnitJobShop.threeProcessorUnitJobShopDec threeProcessorEqualLengthJobShopDec
    fromUnit
  rw [bitDecode_bitEncode, Bool.eq_iff_iff]
  cases bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [hr]
  | some i =>
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [Option.elim_some, keepUnit, List.all_eq_true, decide_eq_true_eq,
      ThreeProcessorUnitJobShop.RestrictedWellFormed]
    split
    next h => rw [and_iff_left h]
    next h => simp only [h, hr, and_false, false_and]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop
