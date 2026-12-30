/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Word problem for finitely presented groups of polynomial growth (Kourovka Notebook Problem 5.68)

Kourovka Notebook, Archive of Solved Problems, Problem 5.68 (P. E. Schupp): let G be a
finitely-presented group, and assume that G has polynomial growth in the sense of Milnor. Show that
G has soluble word problem.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import MathlibExt.GroupTheory.GroupGrowth
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.GroupTheory.Schreier
import MathlibExt.GroupTheory.GroupGrowthFreeAndSubgroups
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.KernelGrowth
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.VirtualCharacter
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.WordMachines

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.68 (P. E.
Schupp). UnsolvedMath record UM-00700346 (`KOU-5.68`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A finite presentation is a surjection `φ : FreeGroup (Fin n) →* G` whose kernel is the normal
closure of a finite set (Mathlib's `IsFinitelyNormallyGenerated`). Polynomial growth is
`Group.Generators.HasPolynomialGrowth` of `MathlibExt.GroupTheory.GroupGrowth` for some finite
generating family; soluble word problem is the shared `WordProblemSolvable φ`. The conclusion is
asserted for every finite presentation.
-/

open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)
open MathlibExt.GroupTheory.PolynomialGrowth

-- The induction uses arbitrary finite alphabets, not finite presentations: kernels of the
-- cyclic quotients only need to be finitely generated for the word algorithms.
private theorem words_of_growth (d : ℕ) {G : Type} [Group G] {n m C : ℕ}
    (P : Group.Generators G (Fin m)) (hg : ∀ r, P.growth r ≤ C * (r + 1) ^ d)
    (φ : FreeGroup (Fin n) →* G) : WordProblemSolvable φ := by
  induction d generalizing G n m C with
  | zero =>
    rcases finite_or_infinite G with h | h
    · exact finite_words φ
    obtain ⟨r, hr⟩ := large_ball P C
    rw [card_ball] at hr
    exact (hr.not_ge (by simpa using hg r)).elim
  | succ d ih =>
    rcases finite_or_infinite G with h | h
    · exact finite_words φ
    have := P.fg
    obtain ⟨H, hH, f, hf⟩ := virtual_character P ⟨P.finite_wordLength_le, C, d + 1, hg⟩
    obtain ⟨l, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG H)
    obtain ⟨C', hC'⟩ := P.exists_growth_le_of_injective Q H.subtype_injective
      P.finite_wordLength_le hg
    obtain ⟨k, A, D, hD⟩ := kernel_growth Q f hf hC'
    exact coset_words φ H Q.lift_surjective
      (cyclic_words Q.lift f hf A.lift_surjective (ih A hD A.lift))

/-- Kourovka 5.68 (P. E. Schupp): a finitely presented group of polynomial growth (with respect to
some finite generating family) has soluble word problem with respect to every finite
presentation. -/
def polynomialGrowthWordProblemSolvable : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ →
    φ.ker.IsFinitelyNormallyGenerated →
    (∃ (m : ℕ) (P : Group.Generators G (Fin m)), P.HasPolynomialGrowth) →
    WordProblemSolvable φ

/--
Resolved true: the Kourovka Archive records 5.68 as shown by Gromov (1981), whose theorem makes a
finitely generated group of polynomial growth virtually nilpotent (the open statement
`PolynomialGrowthWanted.virtuallyNilpotent_of_hasPolynomialGrowth`); finitely presented groups of
polynomial growth therefore have
soluble word problem with respect to every finite presentation. Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.68 (P. E. Schupp); resolution: M.
Gromov, Groups of polynomial growth and expanding maps, Publ. Math. IHES 53 (1981), 53-73, Kourovka
Archive, Problem 5.68: This has been shown (Gromov), https://arxiv.org/abs/1401.0300v49.
-/
public theorem polynomialGrowthWordProblemSolvable_holds :
    polynomialGrowthWordProblemSolvable := by
  rintro G _ n φ _ _ ⟨m, P, _, C, d, hg⟩
  exact words_of_growth d P hg φ

end MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68Wanted
