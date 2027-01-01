/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98
import MathlibExt.GroupTheory.NovikovUnsolvable

/-!
# A finitely presented group with unsolvable conjugacy problem

Some finite presentation has an unsolvable conjugacy problem
(`exists_finite_not_conjugacyProblemSolvable`): no algorithm decides, given two words in its
generators and their inverses, whether they represent conjugate elements of the presented group.
For the quotient of a free group of finite rank by a normal subgroup, a solvable conjugacy problem
gives a solvable word problem (`wordProblemSolvable_of_conjugacyProblemSolvable`).

## Implementation notes

* A finite presentation is a natural number `n` with a finite set `rels` of elements of the free
  group on `Fin n`. The presented group is the quotient of the free group by the normal closure of
  `rels`, and its conjugacy problem is `ConjugacyProblemSolvable (Subgroup.normalClosure rels)`.
* The proof of `exists_finite_not_conjugacyProblemSolvable` combines the Novikov–Boone theorem
  (`novikov_unsolvable` in `MathlibExt.GroupTheory.NovikovUnsolvable`) with
  `wordProblemSolvable_of_conjugacyProblemSolvable`.

## References

* [B. Poonen, *Undecidable problems: a sampler*
  (arXiv:1204.0299v2, Section 6.3)][poonen2014undecidableProblemsSampler]
-/

public section

namespace MathlibExt.GroupTheory.UnsolvableConjugacyProblem

open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
  (WordProblemSolvable ConjugacyProblemSolvable)
open MathlibExt.GroupTheory.NovikovUnsolvableWanted.GroupTheory.NovikovUnsolvableProblem
  (novikov_unsolvable)

/-- **A solvable conjugacy problem gives a solvable word problem.** Let `n` be a natural number,
let `F` be the free group on the generators `x_0, …, x_{n-1}` and let `N` be a normal subgroup of
`F`. If the conjugacy problem for `F / N` is solvable, then so is its word problem; equivalently, if
the word problem for `F / N` is unsolvable, then so is its conjugacy problem.

Source: [B. Poonen, *Undecidable problems: a sampler* (arXiv:1204.0299v2, Section
6.3)][poonen2014undecidableProblemsSampler], which states it for finitely presented groups. The case
of an arbitrary normal subgroup is derived here. -/
theorem wordProblemSolvable_of_conjugacyProblemSolvable {n : ℕ}
    {N : Subgroup (FreeGroup (Fin n))} [N.Normal] (h : ConjugacyProblemSolvable N) :
    WordProblemSolvable N := by
  classical
  -- A word lies in `N` exactly when it is conjugate to the empty word modulo `N`.
  unfold ConjugacyProblemSolvable at h
  unfold WordProblemSolvable
  have hpair : Computable fun w : List (Fin n × Bool) => (w, ([] : List (Fin n × Bool))) :=
    Computable.pair Computable.id (Computable.const [])
  have hc : ComputablePred fun w : List (Fin n × Bool) =>
      ∃ u : FreeGroup (Fin n), u * FreeGroup.mk w * u⁻¹ * (FreeGroup.mk [])⁻¹ ∈ N :=
    ((ComputablePred.decide h).comp hpair).computablePred
  refine hc.of_eq fun w => ?_
  simp only [← FreeGroup.one_eq_mk, inv_one, mul_one]
  constructor
  · rintro ⟨u, hu⟩
    have h' := ‹N.Normal›.conj_mem _ hu u⁻¹
    simpa [mul_assoc] using h'
  · intro hw
    exact ⟨1, by simpa using hw⟩

/-- **Novikov's theorem (unsolvable conjugacy problem).** There exist a natural number `n` and a
finite set `R` of elements of the free group `F` on the generators `x_0, …, x_{n-1}` such that the
conjugacy problem for the group `F / ⟨⟨R⟩⟩` presented by these generators and relators is not
solvable: no algorithm decides, given two words `w` and `v` in the generators and their inverses,
whether their images in this group are conjugate.

Source: [B. Poonen, *Undecidable problems: a sampler* (arXiv:1204.0299v2, Section
6.3)][poonen2014undecidableProblemsSampler], which credits the theorem to P. S. Novikov,
*Unsolvability of the conjugacy problem in the theory of groups* (in Russian), Izv. Akad. Nauk SSSR
Ser. Mat. 18 (1954), 485–524 (not read; unverified). The proof is derived here from the
Novikov–Boone theorem. -/
theorem exists_finite_not_conjugacyProblemSolvable :
    ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))), rels.Finite ∧
      ¬ConjugacyProblemSolvable (Subgroup.normalClosure rels) := by
  obtain ⟨n, rels, hfin, hword⟩ := novikov_unsolvable
  refine ⟨n, rels, hfin, fun hconj => hword ?_⟩
  have h : WordProblemSolvable (Subgroup.normalClosure rels) :=
    wordProblemSolvable_of_conjugacyProblemSolvable hconj
  unfold WordProblemSolvable at h
  unfold MathlibExt.GroupTheory.WordProblemSolvableShared.WordProblemSolvable
  exact h.of_eq fun w => PresentedGroup.mk_eq_one_iff.symm

end MathlibExt.GroupTheory.UnsolvableConjugacyProblem
