/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy

/-!
# Sup-interpretations of partial recursive functions

`Cslib.SupInterpretationWanted.SupInterpretationIndices` contains the indices of
partial recursive functions bounded by a fixed total function wherever defined.

## Main results

`Cslib.SupInterpretationWanted.sup_interpretation_pi_one_complete` proves that,
for every computable bound, this set is Π⁰₁, receives a computable many-one
reduction from the complement of the halting set, and is not TM2-decidable.
The private helpers `Cslib.SupInterpretationWanted.membership` and
`Cslib.SupInterpretationWanted.reduction` construct the quantifier matrix and
the reduction, respectively.

## References

R. Péchoux, *Synthesis of sup-interpretations: a survey*,
Theoretical Computer Science 467:30–52 (2013), doi:10.1016/j.tcs.2012.11.003;
arXiv:1210.7136v1, Definition 2 and Theorem 4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SupInterpretationWanted

open Nat.Partrec (Code)
open Denumerable

/-- Indices of partial recursive functions bounded by `F` wherever they are defined. -/
def SupInterpretationIndices (F : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ z y, y ∈ (ofNat Code x).eval z → y ≤ F z

private theorem membership (F : ℕ → ℕ) (hF : Computable F) :
    ∃ Q : ℕ → Prop, ComputablePred Q ∧
      ∀ x, SupInterpretationIndices F x ↔ ∀ y, Q (Nat.pair x y) := by
  let input : ℕ → ℕ := fun w ↦ w.unpair.2.unpair.1
  let time : ℕ → ℕ := fun w ↦ w.unpair.2.unpair.2
  let result : ℕ → Option ℕ := fun w ↦
    Code.evaln (time w) (ofNat Code w.unpair.1) (input w)
  have hfst : Computable (fun w : ℕ ↦ w.unpair.1) :=
    Cslib.Decidability.computable_unpair_fst
  have hsnd : Computable (fun w : ℕ ↦ w.unpair.2) :=
    Cslib.Decidability.computable_unpair_snd
  have hinput : Computable input := hfst.comp hsnd
  have htime : Computable time := hsnd.comp hsnd
  have hresult : Computable result := Code.primrec_evaln.to_comp.comp
    ((htime.pair ((Primrec.ofNat Code).to_comp.comp hfst)).pair hinput)
  refine ⟨fun w ↦ (result w).getD 0 ≤ F (input w), ?_, fun x ↦ ?_⟩
  · exact ComputablePred.computable_iff.2
      ⟨fun w ↦ decide ((result w).getD 0 ≤ F (input w)),
        Primrec.nat_le.decide.to_comp.comp
          (Computable.option_getD hresult (Computable.const 0)) (hF.comp hinput),
        by simp⟩
  · constructor
    · intro hx w
      simp only [result, input, time, Nat.unpair_pair]
      cases he : Code.evaln w.unpair.2 (ofNat Code x) w.unpair.1 with
      | none => simp
      | some y => exact hx _ _ (Code.evaln_sound he)
    · intro hx z y hy
      obtain ⟨t, ht⟩ := Code.evaln_complete.1 hy
      change Code.evaln t (ofNat Code x) z = some y at ht
      have h := hx (Nat.pair z t)
      simpa [result, input, time, Nat.unpair_pair, ht] using h

set_option backward.isDefEq.respectTransparency false in
private theorem reduction (F : ℕ → ℕ) (hF : Computable F) :
    ManyOneReducible (fun x ↦ ¬ Cslib.Decidability.haltingSet x)
      (SupInterpretationIndices F) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF.partrec)
  let program : ℕ → Code := fun x ↦
    Code.comp (Code.comp Code.succ Code.right)
      (Code.pair (Code.comp (ofNat Code x) Code.zero) c)
  have hprogram : Computable program := Code.primrec₂_comp.to_comp.comp
    (Computable.const _) (Code.primrec₂_pair.to_comp.comp
      (Code.primrec₂_comp.to_comp.comp (Primrec.ofNat Code).to_comp
        (Computable.const Code.zero)) (Computable.const c))
  refine ⟨fun x ↦ Encodable.encode (program x), Computable.encode.comp hprogram, ?_⟩
  intro x
  have heval (z y : ℕ) : y ∈ (program x).eval z ↔
      ((ofNat Code x).eval 0).Dom ∧ y = F z + 1 := by
    simp [program, Code.eval, Seq.seq, hc, pure, PFun.pure, Part.mem_bind_iff,
      Part.dom_iff_mem, Nat.succ_eq_add_one]
  constructor
  · intro hx z y hy
    rw [ofNat_encode] at hy
    exact (hx ((heval z y).1 hy).1).elim
  · intro hx hh
    have hy : F 0 + 1 ∈ (ofNat Code (Encodable.encode (program x))).eval 0 := by
      rw [ofNat_encode]
      exact (heval 0 (F 0 + 1)).2 ⟨hh, rfl⟩
    exact Nat.not_succ_le_self (F 0) (hx 0 _ hy)

/-- For every total computable function `F`, the indices of partial recursive functions
bounded by `F` wherever they are defined form a Π⁰₁-complete set: the set is in Π⁰₁,
the complement of the halting set many-one reduces to it by a total computable function,
and no multi-stack machine decides membership.

Source: R. Péchoux, *Synthesis of sup-interpretations: a survey*,
Theoretical Computer Science 467:30–52 (2013), doi:10.1016/j.tcs.2012.11.003;
arXiv:1210.7136v1, Definition 2 and Theorem 4. -/
public theorem sup_interpretation_pi_one_complete :
  ∀ F : ℕ → ℕ, Computable F →
    Cslib.Decidability.IsPi 1 (SupInterpretationIndices F) ∧
    ManyOneReducible (fun x ↦ ¬ Cslib.Decidability.haltingSet x)
      (SupInterpretationIndices F) ∧
    ¬ Cslib.Decidability.TM2Decidable (SupInterpretationIndices F)
    := by
  intro F hF
  have hr := reduction F hF
  refine ⟨membership F hF, hr, ?_⟩
  intro h
  have hc : ComputablePred (fun x ↦ ¬ Cslib.Decidability.haltingSet x) :=
    ComputablePred.computable_of_manyOneReducible hr
      (Cslib.Decidability.tm2Decidable_iff_computablePred.1 h)
  exact Cslib.Decidability.not_computablePred_haltingSet
    (hc.not.of_eq fun x ↦ not_not)

end Cslib.SupInterpretationWanted
