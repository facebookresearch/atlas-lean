/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeManipulation.Basic
public import Mathlib.Data.Finset.Piecewise

/-!
# Coalitions of colleges and joint manipulation

In a college-admissions market with responsive preferences (`ResponsiveMarket`), a coalition is a
finite set of colleges. A joint report of a coalition gives each member a list and a quota from
`1` to its true quota, the other colleges reporting truthfully; the coalition manipulates when
some joint report makes at least one member strictly better off, and a joint report is a dropping
strategy when every member uses a dropping strategy (`ResponsiveMarket.IsDroppingStrategy`) and
keeps its true quota.

## Main definitions

* `ResponsiveMarket.coalition`: the joint reports of a coalition, whether it manipulates, and its
  dropping strategies.

## Implementation notes

`ResponsiveMarket.coalition` returns the three notions together, as the fields of
`CoalitionNotions`, so that one declaration states them. A profile of reports is a pair of maps
`P' : C → StrictTotalOrder (Option S)` and `q' : C → ℕ`, of which only the members' entries are
used: `K.piecewise P' M.collegePrefs` and `K.piecewise q' M.quota` are the reported profile of the
source's `((P'_K, P_{-K}), (q'_K, q_{-K}))`.

## References

* [F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching markets*
  (Section I.B, Definition 1)][kojima2009incentives]
* [F. Kojima and P. A. Pathak, *Online appendix to "Incentives and stability in large two-sided
  matching markets"* (Section A.7; Appendix B.5, Lemma 11)][kojima2009incentivesappendix]
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order RuralHospitals

variable {S C : Type*}

-- The notions that `ResponsiveMarket.coalition` gives a coalition: when a profile of lists and
-- quotas is a joint report, whether the coalition manipulates, and when a profile is a dropping
-- strategy.
@[nolint docBlame]
structure CoalitionNotions (S C : Type*) where
  IsJointReport : (C → StrictTotalOrder (Option S)) → (C → ℕ) → Prop
  Manipulates : Prop
  IsDroppingStrategy : (C → StrictTotalOrder (Option S)) → (C → ℕ) → Prop

attribute [nolint docBlame] CoalitionNotions.IsJointReport CoalitionNotions.Manipulates
  CoalitionNotions.IsDroppingStrategy

namespace ResponsiveMarket

variable [Fintype S] [DecidableEq S] [DecidableEq C]

/-- **Coalitions of colleges and joint manipulation.** Let $M$ be a college-admissions market with
responsive preferences, with a finite set $S$ of students, a set $C$ of colleges and true lists
and quotas $(P, q)$; let $\varphi$ be a mechanism, mapping every reported profile of quotas,
students' lists and colleges' lists to a matching for those quotas; and let $\bar C \subseteq C$,
a finite set of colleges (possibly empty), be a *coalition*.

* A *joint report* of $\bar C$ is a list and a quota $(P'_c, q'_c)$ for each $c \in \bar C$, with
  $1 \le q'_c \le q_c$, the other colleges reporting their true lists and quotas.
* The coalition *manipulates* $(P, q)$ if some joint report makes at least one member strictly
  better off: for some $c \in \bar C$, college $c$ prefers, under its order on sets of students,
  the set of students that $\varphi$ assigns it under
  $((P'_{\bar C}, P_{-\bar C}), (q'_{\bar C}, q_{-\bar C}))$ to the set it assigns it under
  $(P, q)$. Other members may be worse off.
* A joint report is a *dropping strategy* of $\bar C$ if every member keeps its true quota,
  $q'_c = q_c$, and every member's list $P'_c$ is a dropping strategy: every student acceptable
  under $P'_c$ is acceptable under the true list $P_c$, and $P'_c$ ranks any two students
  acceptable under it as $P_c$ does.

Here a profile of reports gives a list $P'_c$ and a quota $q'_c$ to every college $c \in C$, and
only the entries of the members of $\bar C$ are used.

Source's version: Kojima and Pathak define manipulation by a coalition for the student-optimal
stable mechanism and joint reports of any quotas; here the mechanism is any mechanism, and the
reported quotas are those of their Definition 1 for one college, from $1$ to $q_c$. Their dropping
strategies of a coalition are those of their Lemma 11.

Source: [F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching
markets* (Section I.B, Definition 1)][kojima2009incentives]; [F. Kojima and P. A. Pathak,
*Online appendix to "Incentives and stability in large two-sided matching markets"* (Section A.7;
Appendix B.5, Lemma 11)][kojima2009incentivesappendix]. -/
def coalition (M : ResponsiveMarket S C)
    (φ : Mechanism S C) (K : Finset C) :
    CoalitionNotions S C where
  IsJointReport _ q' := ∀ c ∈ K, 1 ≤ q' c ∧ q' c ≤ M.quota c
  Manipulates := ∃ (P' : C → StrictTotalOrder (Option S)) (q' : C → ℕ),
    (∀ c ∈ K, 1 ≤ q' c ∧ q' c ≤ M.quota c) ∧
      ∃ c ∈ K, (M.setPrefs c).lt
        (roster (φ (K.piecewise q' M.quota) M.studentPrefs
          (K.piecewise P' M.collegePrefs)).assign c)
        (roster (φ M.quota M.studentPrefs M.collegePrefs).assign c)
  IsDroppingStrategy P' q' := ∀ c ∈ K, q' c = M.quota c ∧ M.IsDroppingStrategy c (P' c)

end ResponsiveMarket

end MathlibExt.GameTheory.Matching.CollegeAdmissions
