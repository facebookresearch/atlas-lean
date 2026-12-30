/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessSatDecPolyManyOneRedMultipurposeFlowShopOutTreeLateness

/-!
# SAT reduces to `OMPM|outtree; p_ij = 1|L_max`

The flow-shop reduction uses a single stage. Each job therefore has just one operation, so
neither stage order nor disjointness within a job imposes a constraint.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

open MultipurposeFlowShopOutTreeLateness

private theorem feasible_iff (m : ℕ) (machines : List ℕ) (dates arcs : List (ℕ × ℕ)) (K : ℕ × ℕ) :
    MultipurposeFlowShopOutTreeLatenessFeasible (m, [machines], dates, arcs, K) ↔
      MultipurposeOpenShopOutTreeLatenessFeasible (m, [machines], dates, arcs, K) := by
  constructor
  · rintro ⟨σ, a, ⟨⟨he, -, hm⟩, hp⟩, hd⟩
    refine ⟨σ, a, ⟨⟨he, ?_, hm⟩, hp⟩, hd⟩
    intro i s t h
    exact (h (Subsingleton.elim (α := Fin 1) s t)).elim
  · rintro ⟨σ, a, ⟨⟨he, -, hm⟩, hp⟩, hd⟩
    refine ⟨σ, a, ⟨⟨he, ?_, hm⟩, hp⟩, hd⟩
    intro i s hs
    exact (Nat.not_lt_zero s.val (Nat.lt_of_succ_lt_succ hs)).elim

/-- **SAT reduces to `OMPM|outtree; p_ij = 1|L_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Garey and Johnson (1977), via the case of one
stage `{M_1, …, M_m}`; Timkovsky (2003), as recorded in the Brucker-Knust classification; Brucker
(2007), Chapter 10 (model). -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopOutTreeLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopOutTreeLatenessDec := by
  obtain ⟨f, hf, h⟩ := exists_satDec_reduction_oneStage
  refine ⟨f, hf, fun x => (h x).1.trans ?_⟩
  rcases (h x).2 with hx | ⟨m, dates, arcs, -, -, -, hx⟩
  · rw [hx]
    rfl
  rw [hx, Bool.eq_iff_iff]
  simp only [multipurposeFlowShopOutTreeLatenessDec, multipurposeOpenShopOutTreeLatenessDec,
    BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq, feasible_iff]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
