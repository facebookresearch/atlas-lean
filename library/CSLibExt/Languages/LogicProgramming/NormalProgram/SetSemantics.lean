/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic

/-!
# Finite ground normal programs over arbitrary sets of atoms

Both sources read an interpretation as an arbitrary set of ground atoms, not necessarily finite:
a set `M` of atoms satisfies a program if it satisfies the formulas (8) of its rules (Lifschitz),
and `T_P` maps any interpretation to the set of heads of the rules whose body it satisfies
(Hitzler, Definition 2.4). This file defines body satisfaction, rule satisfaction, models and
`T_P` for an arbitrary `I : Set α` directly by membership in `I`, for a finite ground normal program
over an arbitrary type `α` of atoms. It does not use the finite layer of
`CSLibExt.Languages.LogicProgramming.NormalProgram.Basic` in these definitions.

The two layers meet only through the *trace* `P.trace I`, the finite set of atoms of `P` that lie
in `I`. Model status and `T_P` of every set of atoms are determined by its trace, and on finite
interpretations the two layers agree.

## Main definitions

- `GroundRule.BodyHolds`, `GroundRule.Satisfies`, `NormalProgram.IsModel`: body satisfaction,
  rule satisfaction and models for an arbitrary set of atoms.
- `NormalProgram.immediateConsequence`: the immediate-consequence operator `T_P` on sets of atoms.
- `NormalProgram.trace`: the finite set of atoms of `P` that lie in a set of atoms.

## Main results

- `NormalProgram.isModel_iff_immediateConsequence_subset`: the models of `P` among all sets of
  atoms are exactly the pre-fixed points of `T_P` (Hitzler, Proposition 2.5).
- `NormalProgram.coe_trace`: the trace of `I` is `I ∩ At(P)`.
- `NormalProgram.isModel_iff_isFinModel_trace`, `NormalProgram.immediateConsequence_eq_trace`:
  model status and `T_P` of a set of atoms are those of its trace in the finite layer.
- `NormalProgram.isModel_coe_iff`, `NormalProgram.immediateConsequence_coe`: the two layers agree
  on finite interpretations.

## References

- V. Lifschitz, *Twelve Definitions of a Stable Model*, ICLP 2008: formula (8) (Section 4),
  satisfaction of a program by a set of atoms (Section 6, footnote 1).
- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, 2004/2005:
  interpretations as sets of atoms and `T_P` (Definition 2.4), models as pre-fixed points
  (Proposition 2.5).
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

namespace GroundRule

/-- **Body satisfaction.** The body of `r` holds in the set of atoms `I` if every positive body atom
belongs to `I` and no negated body atom belongs to `I`. -/
def BodyHolds (r : GroundRule α) (I : Set α) : Prop :=
  (∀ a ∈ r.pos, a ∈ I) ∧ ∀ a ∈ r.neg, a ∉ I

/-- **Rule satisfaction.** The set of atoms `I` satisfies `r`, read as the formula
$A_1 \wedge \dots \wedge A_m \wedge \neg A_{m+1} \wedge \dots \wedge \neg A_n \to A_0$, if the head
of `r` belongs to `I` whenever the body of `r` holds in `I`. -/
def Satisfies (r : GroundRule α) (I : Set α) : Prop :=
  r.BodyHolds I → r.head ∈ I

end GroundRule

namespace NormalProgram

/-- **Model.** The set of atoms `I` is a model of `P` if it satisfies every rule of `P`. -/
def IsModel (P : NormalProgram α) (I : Set α) : Prop :=
  ∀ r ∈ P, r.Satisfies I

/-- **Immediate-consequence operator.** `T_P(I)` is the set of atoms `a` such that some rule of `P`
with head `a` has its body holding in `I`. -/
def immediateConsequence (P : NormalProgram α) (I : Set α) : Set α :=
  {a | ∃ r ∈ P, r.head = a ∧ r.BodyHolds I}

@[simp]
theorem mem_immediateConsequence {P : NormalProgram α} {I : Set α} {a : α} :
    a ∈ P.immediateConsequence I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I := by
  rfl

/-- **Models are the pre-fixed points of `T_P`.** A set of atoms `I` is a model of the normal
program `P` if and only if `T_P(I) ⊆ I`. (Hitzler, Proposition 2.5.) -/
theorem isModel_iff_immediateConsequence_subset {P : NormalProgram α} {I : Set α} :
    P.IsModel I ↔ P.immediateConsequence I ⊆ I := by
  constructor
  · intro h a ha
    obtain ⟨r, hr, ha_eq, hb⟩ :=
      NormalProgram.mem_immediateConsequence.mp ha
    rw [← ha_eq]
    exact h r hr hb
  · intro h r hr hb
    apply h
    exact NormalProgram.mem_immediateConsequence.mpr ⟨r, hr, rfl, hb⟩

variable [DecidableEq α]

open Classical in
/-- **Trace.** The finite set of atoms of `P` that belong to the set of atoms `I`. -/
noncomputable def trace (P : NormalProgram α) (I : Set α) : Finset α :=
  P.atoms.filter (· ∈ I)

@[simp]
theorem mem_trace {P : NormalProgram α} {I : Set α} {a : α} :
    a ∈ P.trace I ↔ a ∈ P.atoms ∧ a ∈ I := by
  simp [trace]

/-- The trace of `I` on `P` is `I ∩ At(P)`. -/
@[simp]
theorem coe_trace (P : NormalProgram α) (I : Set α) :
    (P.trace I : Set α) = I ∩ P.atoms := by
  ext a
  simp [mem_trace, Set.mem_inter_iff, and_comm]

theorem trace_subset_atoms (P : NormalProgram α) (I : Set α) : P.trace I ⊆ P.atoms := by
  intro a ha
  exact (mem_trace.mp ha).1

/-- The body of a rule of `P` holds in `I` if and only if it holds in the trace of `I`. -/
theorem bodyHolds_iff_finBodyHolds_trace {P : NormalProgram α} {r : GroundRule α} (hr : r ∈ P)
    (I : Set α) : r.BodyHolds I ↔ r.FinBodyHolds (P.trace I) := by
  constructor
  · rintro ⟨hpos, hneg⟩
    constructor
    · intro a ha
      rw [mem_trace]
      exact ⟨pos_subset_atoms hr ha, hpos a ha⟩
    · intro a ha hmem
      rw [mem_trace] at hmem
      exact hneg a ha hmem.2
  · rintro ⟨hpos, hneg⟩
    constructor
    · intro a ha
      exact (mem_trace.mp (hpos a ha)).2
    · intro a ha hmem
      apply hneg a ha
      rw [mem_trace]
      exact ⟨neg_subset_atoms hr ha, hmem⟩

omit [DecidableEq α] in
/-- If, for every rule of `P`, the body holds in the set of atoms `I` exactly when it holds in the
finite interpretation `J`, and the head lies in `I` exactly when it lies in `J`, then `I` is a model
of `P` if and only if `J` is a model of `P` in the finite layer. -/
private theorem isModel_iff_isFinModel_of_forall {P : NormalProgram α} {I : Set α}
    {J : Finset α} (hb : ∀ r ∈ P, r.BodyHolds I ↔ r.FinBodyHolds J)
    (hh : ∀ r ∈ P, r.head ∈ I ↔ r.head ∈ J) : P.IsModel I ↔ P.IsFinModel J := by
  unfold IsModel IsFinModel GroundRule.Satisfies GroundRule.FinSatisfies
  exact forall₂_congr fun r hr => imp_congr (hb r hr) (hh r hr)

/-- **Model correspondence.** A set of atoms `I` is a model of `P` if and only if its trace is a
model of `P` in the finite layer. -/
theorem isModel_iff_isFinModel_trace (P : NormalProgram α) (I : Set α) :
    P.IsModel I ↔ P.IsFinModel (P.trace I) := by
  refine isModel_iff_isFinModel_of_forall (fun _ hr => bodyHolds_iff_finBodyHolds_trace hr I)
    fun _ hr => ?_
  rw [mem_trace]
  exact ⟨fun h => ⟨head_mem_atoms hr, h⟩, fun h => h.2⟩

/-- If, for every rule of `P`, the body holds in the set of atoms `I` exactly when it holds in the
finite interpretation `J`, then `T_P(I)` is, as a set, `T_P(J)` of the finite layer. -/
private theorem immediateConsequence_eq_finImmediateConsequence_of_forall {P : NormalProgram α}
    {I : Set α} {J : Finset α} (h : ∀ r ∈ P, r.BodyHolds I ↔ r.FinBodyHolds J) :
    P.immediateConsequence I = P.finImmediateConsequence J := by
  ext a
  rw [mem_immediateConsequence, Finset.mem_coe, mem_finImmediateConsequence]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [h r hr, and_comm]

/-- **Consequence correspondence.** `T_P(I)` is, as a set, `T_P` of the trace of `I` in the finite
layer. -/
theorem immediateConsequence_eq_trace (P : NormalProgram α) (I : Set α) :
    P.immediateConsequence I = P.finImmediateConsequence (P.trace I) :=
  immediateConsequence_eq_finImmediateConsequence_of_forall fun _ hr =>
    bodyHolds_iff_finBodyHolds_trace hr I

omit [DecidableEq α] in
theorem bodyHolds_coe_iff (r : GroundRule α) (J : Finset α) :
    r.BodyHolds (J : Set α) ↔ r.FinBodyHolds J := by
  simp only [GroundRule.BodyHolds, GroundRule.FinBodyHolds, Finset.mem_coe]

omit [DecidableEq α] in
/-- **Finite agreement, models.** A finite interpretation is a model of `P` as a set of atoms if
and only if it is a model of `P` in the finite layer. -/
theorem isModel_coe_iff (P : NormalProgram α) (J : Finset α) :
    P.IsModel (J : Set α) ↔ P.IsFinModel J :=
  isModel_iff_isFinModel_of_forall (fun r _ => bodyHolds_coe_iff r J) fun _ _ => Finset.mem_coe

/-- **Finite agreement, consequences.** For a finite interpretation `J`, `T_P` of `J` as a set of
atoms is `T_P(J)` of the finite layer. -/
theorem immediateConsequence_coe (P : NormalProgram α) (J : Finset α) :
    P.immediateConsequence (J : Set α) = P.finImmediateConsequence J :=
  immediateConsequence_eq_finImmediateConsequence_of_forall fun r _ => bodyHolds_coe_iff r J

end NormalProgram

end Cslib.LogicProgramming
