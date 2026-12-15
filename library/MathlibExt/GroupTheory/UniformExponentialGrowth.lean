/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GeneratorsGrowthRate

/-!
# Uniform exponential growth

A finitely generated group has uniform exponential growth if the infimum of its exponential
growth rates `ϱ_{G,S}`, over all finite generating sets `S ⊆ G`, is greater than one. The growth
rate of a generating family is `growthRate`, the `limsup` of `β(n) ^ (1 / n)`; it is a limit by
Proposition 5.4.1 of the source (recorded as the wanted statement
`MathlibExt.GroupTheory.ExponentialGrowthRateWanted.growthRate_tendsto_inf_and_exponential_iff`).
A group of uniform exponential growth has growth rate greater than one with respect to every finite
generating set.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.UniformExponentialGrowth

open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

variable {G : Type*} [Group G]

/-- The generating family indexed by `Fin S.card` that enumerates a finite generating set `S`. -/
noncomputable def finsetGenerators (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    Group.Generators G (Fin S.card) :=
  (Group.Generators.ofSet hS).reindex (e := fun i => S.equivFin.symm i)
    S.equivFin.symm.surjective

/-- **Uniform exponential growth.** A group `G` has uniform exponential growth if it is finitely
generated and
`1 < ⨅ S, ϱ_{G,S}`,
the infimum running over all finite generating sets `S ⊆ G` (as `Finset`s whose subgroup closure
is `⊤`), where `ϱ_{G,S}` is the exponential growth rate `growthRate` of `S` enumerated as a
generating family.

Source: [C. Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
2022, version of July 29, 2022 (Definition 5.4.3, p. 148)][loeh2022ggt]. -/
def HasUniformExponentialGrowth (G : Type*) [Group G] : Prop :=
  Group.FG G ∧
    1 < ⨅ S : {S : Finset G // Subgroup.closure (S : Set G) = ⊤},
      growthRate (finsetGenerators S.1 S.2)

/-- The growth rate of a finite generating family is nonnegative. -/
theorem growthRate_nonneg {k : ℕ} (P : Group.Generators G (Fin k)) : 0 ≤ growthRate P := by
  rw [growthRate, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
  obtain ⟨n, hn⟩ := ha
  have h0 : (0 : ℝ) ≤ (Nat.card {g : G // P.wordLength g ≤ n} : ℝ) ^ ((1 : ℝ) / n) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact h0.trans (hn n le_rfl)

/-- **A group of uniform exponential growth has exponential growth**: its growth rate with
respect to every finite generating set is greater than one.

Source: [C. Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
2022, version of July 29, 2022 (Definition 5.4.3, p. 148, with Proposition 5.4.1, p. 147)]
[loeh2022ggt]. -/
theorem HasUniformExponentialGrowth.one_lt_growthRate (h : HasUniformExponentialGrowth G)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    1 < growthRate (finsetGenerators S hS) := by
  have hb : BddBelow (Set.range fun T : {S : Finset G // Subgroup.closure (S : Set G) = ⊤} =>
      growthRate (finsetGenerators T.1 T.2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact growthRate_nonneg _
  exact lt_of_lt_of_le h.2 (ciInf_le hb ⟨S, hS⟩)

end MathlibExt.GroupTheory.UniformExponentialGrowth
