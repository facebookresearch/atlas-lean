/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# A sentinel under uncertain priority orientation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, earliest witnesses for assignments, pp. 29–30. Vadhan assigns an input to its earliest
satisfying clause. The mixture of forward and reverse priorities and its exceptional fibers are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FirstLastSentinelWitnessInverse
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Sentinel ownership when the priority scan may run backward.** The other witnesses
form a random set with law $p$. Independently of that set, scan forward with probability
$t$ and backward otherwise. Put the labels in $S$ after the sentinel for the forward
order and before it for the reverse order. The sentinel is selected if every other witness lies on
the appropriate side, including when there are no other witnesses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, earliest witnesses for assignments, pp. 29–30. Vadhan assigns each covered assignment to
its earliest satisfied clause. The two-direction sentinel observation is defined here. -/
noncomputable def ownership (p : Finset I → ℝ) (t : ℝ) (S : Finset I) :=
  t*(∑ A ∈ S.powerset,p A)+(1-t)*(∑ A ∈ (univ\S).powerset,p A)

/-- **Sentinel-only mass and priority orientation are identifiable before the full inverse.**
Compare the same labelled $S$ in both experiments. The algebra allows normalized
signed witness-set weights and real orientation parameters. Suppose the reference
empty-set weight satisfies $p(\varnothing)\ne 1$. Equal readings force
the same empty-set weight and orientation parameter. At unequal forward and backward
weights they force the two complete laws to agree. At equal weights exactly the sums of
the two complementary containment masses are identifiable; neither bias nor input order
is assumed known when comparing the experiments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, earliest witnesses for assignments, pp. 29–30. Vadhan counts earliest witnesses. This
identifiability statement and its exceptional fair-orientation condition are proved here. -/
theorem fibers (p q : Finset I → ℝ) (t u : ℝ) (pn : ∑ A, p A = 1) (qn : ∑ A, q A = 1)
    (live : p ∅ ≠ 1) :
    let C := fun (v : Finset I → ℝ) (S : Finset I) ↦ ∑ A ∈ S.powerset,v A
    (∀ S,ownership p t S=ownership q u S) ↔ p ∅=q ∅ ∧ t=u ∧
      (if t=1/2 then ∀ S,C p S+C p (univ\S)=C q S+C q (univ\S) else p=q) := by
  intro C
  have emp (v : Finset I → ℝ) : C v ∅=v ∅ := by simp [C]
  have full (v : Finset I → ℝ) : C v univ=∑ A,v A := by simp [C]
  have line (v : Finset I → ℝ) z S : ownership v z S=z*C v S+(1-z)*C v (univ\S) := rfl
  constructor
  · intro same; have l := same ∅; have r := same univ
    simp only [line,sdiff_empty,sdiff_self,emp,full,pn,qn] at l r
    change t*1+(1-t)*C p ∅=u*1+(1-u)*C q ∅ at r
    rw [emp,emp] at r
    have e : p ∅=q ∅ := by linear_combination l+r
    have z : t=u := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr live); rw [← e] at l; linear_combination l
    refine ⟨e,z,?_⟩; subst u; split_ifs with fair
    · intro S; have h := same S; rw [line,line,fair] at h; linarith only [h]
    · have sums S : C p S=C q S := by
        have a := same S; have b := same (univ\S)
        rw [line,line] at a b; simp only [Finset.sdiff_sdiff_eq_self (subset_univ S)] at b
        apply mul_left_cancel₀ (show 2*t-1≠0 by intro eq; apply fair; linarith)
        linear_combination t*a-(1-t)*b
      funext S; induction S using Finset.strongInductionOn
      rename_i S ih; have ms := mem_powerset.mpr (Subset.rfl : S ⊆ S)
      have eq := sums S; have a := sum_erase_add S.powerset p ms
      have b := sum_erase_add S.powerset q ms
      have sub : ∀ T ∈ S.powerset.erase S,p T=q T := by
        intro T h; obtain ⟨ne,hm⟩ := mem_erase.mp h
        exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hm,ne⟩)
      rw [sum_congr rfl sub] at a; change (∑ A ∈ S.powerset,p A)=(∑ A ∈ S.powerset,q A) at eq
      linarith only [a,b,eq]
  · rintro ⟨_,rfl,info⟩ S; split_ifs at info with h
    · have v := info S; rw [line,line,h]; linarith only [v]
    · rw [info]

end MathlibExt.Combinatorics.FirstLastSentinelWitnessInverse
