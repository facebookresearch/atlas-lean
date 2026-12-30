/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.MinorityReserves

@[expose] public section

/-! # The printed stability condition for minority reserves

`Problem.IsStableReservesAsPrinted` keeps condition (i) of the published definition separate
from the stronger condition in `Problem.IsStableReserves`. The two majority cases coincide.
-/

namespace MathlibExt.GameTheory.Matching.MinorityReserves.Problem

open MathlibExt.GameTheory.Matching.CollegeAdmissions

variable {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S]

/-- Consider finitely many students and schools with enough total capacity. Each student ranks
schools and the outside option strictly. Each school ranks all students strictly above a vacancy.
Students are either minority or majority. Take a nonnegative integer reserve at each school,
bounded by its capacity.

A capacity-feasible matching is stable under the printed minority reserve rule if no student
prefers the outside option to their assignment and, for each student and each school they prefer
to their assignment, the school is full and one of these conditions holds:

* The student belongs to the minority and ranks below every student at the school.
* The student belongs to the majority, the minority count exceeds the reserve and every student
  at the school has higher priority.
* The student belongs to the majority, the minority count is at most the reserve and every
  majority student at the school has higher priority.

Source: [I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in
school choice*
(§2, pp. 330–332, conditions (i)–(iii) on p. 332)][hafalir2013effective] (not read; unverified).
The reserve bound is the convention of counting reserved seats within capacity. -/
def IsStableReservesAsPrinted (P : Problem S C) (rm : {r : C → ℕ // ∀ c, r c ≤ P.cap c})
    (μ : Assignment S C P.cap) : Prop :=
  P.IsIndividuallyRational μ ∧
    ∀ s c, (P.pref s).lt (some c) (μ.assign s) →
      let R := roster μ.assign c
      let ahead := fun t => (P.prio c).lt (some t) (some s)
      R.card = P.cap c ∧
        ((s ∈ P.minority ∧ ∀ t ∈ R, ahead t) ∨
          (s ∉ P.minority ∧ rm.val c < (R ∩ P.minority).card ∧ ∀ t ∈ R, ahead t) ∨
          (s ∉ P.minority ∧ (R ∩ P.minority).card ≤ rm.val c ∧ ∀ t ∈ R \ P.minority, ahead t))

/-- Suppose no reserve exceeds capacity. A matching stable under `IsStableReserves` is stable
under the printed rule. The former additionally requires that each school preferred by a minority
student to their assignment meets its reserve or has only minority students.

Source: derived here by dropping the additional requirement from `IsStableReserves`; the printed
rule is from [I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in
school choice* (§2, pp. 331–332)][hafalir2013effective] (not read; unverified). -/
theorem IsStableReserves.asPrinted {P : Problem S C} {rm : C → ℕ} {μ : Assignment S C P.cap}
    (h : P.IsStableReserves rm μ) (hrm : ∀ c, rm c ≤ P.cap c) :
    P.IsStableReservesAsPrinted ⟨rm, hrm⟩ μ := by
  refine ⟨h.1, fun s c hpref => ?_⟩
  obtain ⟨full, cases⟩ := h.2 s c hpref
  exact ⟨full, cases.imp_left fun hmin => ⟨hmin.1, hmin.2.1⟩⟩

end MathlibExt.GameTheory.Matching.MinorityReserves.Problem
