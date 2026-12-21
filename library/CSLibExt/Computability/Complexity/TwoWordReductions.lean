/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure

/-! # Polynomial-time reductions with two fixed outputs -/

public section

namespace Cslib.Complexity

open PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory (isPolyTime_singleton)

/-- **A polynomial-time reduction with prescribed yes and no outputs.**
Let $A$ and $B$ be Boolean predicates on finite binary words, with $A$ decidable in deterministic
polynomial time. Fix words $u,v$ such that $B(u)$ is true and $B(v)$ is false. The function $r$
that sends an accepted input of $A$ to $u$ and a rejected one to $v$ is polynomial-time computable
and satisfies $B(r(x))=A(x)$ for every input $x$. No algorithm for $B$ is required.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.5, Theorems 6.5.2 and 6.5.4, pp. 214–215,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source reduces a polynomial-time binary language to any nonempty, nonuniversal binary
target by choosing a member and a nonmember. The prescribed-output implementation and its time
certificate for this tape model are proved here. -/
theorem two_word_reduction {A B : DecisionProblem} (hA : A ∈ P) {u v : List Bool}
    (hu : B u = true) (hv : B v = false) :
    IsPolyTime (fun x => if A x then u else v) ∧
      ∀ x, A x = B (if A x then u else v) := by
  constructor
  · let step (_ : Unit) (b : Bool) := ((), if b then u else v)
    have hs := (show IsPolyTime A from hA).comp isPolyTime_singleton
    have h := hs.comp (polyScan step (fun _ => []) ())
    simpa only [Function.comp_def, scan, step, List.append_nil] using h
  · intro x
    cases A x <;> simp [hu, hv]

private theorem representatives {B : DecisionProblem} (hne : B ≠ fun _ => false)
    (hnu : B ≠ fun _ => true) : (∃ u, B u = true) ∧ ∃ v, B v = false := by
  constructor
  · by_contra! h
    exact hne (funext fun x => Bool.eq_false_iff.mpr (h x))
  · by_contra! h
    exact hnu (funext fun x => Bool.eq_true_of_not_eq_false (h x))

/-- **Every polynomial-time language reduces to any nontrivial target.**
For binary languages $A,B$, assume $A\in\mathsf P$ and that $B$ is neither empty nor universal.
There exists a deterministic polynomial-time map from bitstrings to bitstrings preserving the
membership answer from $A$ to $B$. The target need not be decidable.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.5, Theorems 6.5.2 and 6.5.4, pp. 214–215,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source reduces a polynomial-time binary language to any nonempty, nonuniversal binary
target by choosing a member and a nonmember. The theorem is proved here for the canonical
multistack polynomial-time relation; the source does not specify this implementation. -/
theorem PolyManyOneRed.of_mem_P_nontrivial {A B : DecisionProblem} (hA : A ∈ P)
    (hne : B ≠ fun _ => false) (hnu : B ≠ fun _ => true) : PolyManyOneRed A B := by
  obtain ⟨⟨u, hu⟩, v, hv⟩ := representatives hne hnu
  exact ⟨_, (two_word_reduction hA hu hv).1, (two_word_reduction hA hu hv).2⟩

/-- **Reductions to a fixed nontrivial language in polynomial time characterize P.**
Fix a binary language $B$ that has both a member and a nonmember and admits a deterministic
polynomial-time decider. For any binary language $A$, there is a polynomial-time many-one
reduction from $A$ to $B$ exactly when $A$ belongs to $\mathsf P$.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.5, Theorems 6.5.2 and 6.5.4, pp. 214–215,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source reduces a polynomial-time binary language to any nonempty, nonuniversal binary
target by choosing a member and a nonmember. The equivalence when the target also belongs to
$\mathsf P$ is proved here by combining the two textbook implications. -/
theorem polyManyOneRed_iff_mem_P_of_nontrivial {A B : DecisionProblem} (hB : B ∈ P)
    (hne : B ≠ fun _ => false) (hnu : B ≠ fun _ => true) : PolyManyOneRed A B ↔ A ∈ P :=
  ⟨fun h => h.mem_P hB, fun hA => .of_mem_P_nontrivial hA hne hnu⟩

end Cslib.Complexity
