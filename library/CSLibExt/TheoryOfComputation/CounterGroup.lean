/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import CSLibExt.TheoryOfComputation.CounterGroup.Presentation
import CSLibExt.Computability.Decidability.Basic
import Mathlib.Data.Fintype.Perm

/-!
# An insoluble word problem with a non-trivial group law

A finitely presented group can have an insoluble word problem and obey a non-trivial law.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.3 (S. I.
Adian). UnsolvedMath record UM-00700214 (`KOU-4.3`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.FinitelyPresentedLawUnsolvableWordProblemKourovka4Problem3Wanted

open MathlibExt.GroupTheory.WordProblemSolvableShared
open Cslib.Decidability

private theorem exists_law_of_derivedSeries_eq_bot {G : Type*} [Group G] {d : ℕ}
    (h : Subgroup.derivedSeries G d = ⊥) :
    ∃ (k : ℕ) (w : FreeGroup (Fin k)), w ≠ 1 ∧ ∀ x : Fin k → G, FreeGroup.lift x w = 1 := by
  classical
  let e := Fintype.equivFin (Equiv.Perm (Fin 5))
  let φ : FreeGroup (Fin (Fintype.card (Equiv.Perm (Fin 5)))) →* Equiv.Perm (Fin 5) :=
    FreeGroup.lift e.symm
  have hφ : Function.Surjective φ := fun g => ⟨FreeGroup.of (e g), by simp [φ]⟩
  have hne :
      Subgroup.derivedSeries (FreeGroup (Fin (Fintype.card (Equiv.Perm (Fin 5))))) d ≠ ⊥ := by
    intro hbot
    apply Equiv.Perm.not_isSolvable_fin_5
    rw [Group.isSolvable_def]
    exact ⟨d, by rw [← Subgroup.map_derivedSeries_eq hφ d, hbot, Subgroup.map_bot]⟩
  obtain ⟨⟨w, hw⟩, hw1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  refine ⟨_, w, fun h => hw1 (Subtype.ext h), fun x => ?_⟩
  have hmem : FreeGroup.lift x w ∈ Subgroup.derivedSeries G d :=
    Subgroup.map_derivedSeries_le_derivedSeries (FreeGroup.lift x) d ⟨w, hw, rfl⟩
  rw [h] at hmem
  exact Subgroup.mem_bot.mp hmem

private theorem not_wordProblemSolvable_of_reduction {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) {p : ℕ → Prop} (hp : ¬ ComputablePred p)
    {f : ℕ → Word n} (hf : Computable f) (hpf : ∀ x, p x ↔ φ (FreeGroup.mk (f x)) = 1) :
    ¬ WordProblemSolvable φ := by
  rintro ⟨_, hc⟩
  classical
  exact hp ⟨inferInstance, (hc.comp hf).of_eq fun x => decide_eq_decide.mpr (hpf x).symm⟩

@[expose] public section

/-- Kourovka 4.3 (S. I. Adian): there is a finitely presented group
`⟨x₁, …, xₙ | R⟩ = F_n / ⟨⟨R⟩⟩` (`R` finite) with insoluble word problem satisfying a non-trivial
law: some non-trivial word `w` in `k` variables takes the value `1` under every substitution of
group elements. -/
def existsFinitelyPresentedLawUnsolvableWordProblem : Prop :=
  ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))),
    ¬ WordProblemSolvable
        (QuotientGroup.mk' (Subgroup.normalClosure (R : Set (FreeGroup (Fin n))))) ∧
      ∃ (k : ℕ) (w : FreeGroup (Fin k)), w ≠ 1 ∧
        ∀ x : Fin k → FreeGroup (Fin n) ⧸ Subgroup.normalClosure (R : Set (FreeGroup (Fin n))),
          FreeGroup.lift x w = 1

/--
Resolved true: Kharlampovich constructs a finitely presented soluble group with unsolvable word
problem; being soluble, it satisfies a non-trivial law.

Source: O. G. Kharlampovich, A finitely presented solvable group with unsolvable
word problem, Math. USSR-Izv. 19 (1982), 151-169, title and main result: a finitely presented
soluble group with unsolvable word problem, https://doi.org/10.1070/IM1982v019n01ABEH001405.
-/
public theorem existsFinitelyPresentedLawUnsolvableWordProblem_holds :
    existsFinitelyPresentedLawUnsolvableWordProblem := by
  obtain ⟨prog, h⟩ := exists_not_tm2Decidable_dom_counterEval
  have hprog : ¬ ComputablePred fun x : ℕ => (counterEval prog [x]).Dom :=
    fun hc => h (tm2Decidable_iff_computablePred.mpr hc)
  obtain ⟨n, R, f, hd, hf, hpf⟩ := CounterGroup.reduction prog
  exact ⟨n, R, not_wordProblemSolvable_of_reduction _ hprog hf hpf,
    exists_law_of_derivedSeries_eq_bot hd⟩

end

end MathlibExt.GroupTheory.FinitelyPresentedLawUnsolvableWordProblemKourovka4Problem3Wanted
