/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-!
# The birth–death tumour with neutral mutations

This file specializes the cell tree of `Domains.Biology.CancerGenomics.BirthDeathTumourTree` to the
stochastic model of Gunnarsson, Leder and Foo: one founder cell (`N₀ = 1`), division rate
`b = r₀` and death rate `d = d₀`. The potential cells `(i, p)`, their noise `(U, V, K)`, the
lifetime `-log U / (r₀ + d₀)`, division when `V < r₀ / (r₀ + d₀)`, birth, birth time, being alive,
the descendant relation and the number `K` of new mutations a cell acquires at its birth are those
of `BirthDeathTumourTree` with `N₀ = 1`, so that `(0, [])` is the only founder cell.

The law `noiseLaw μ` makes the noise of all potential cells independent, with `U` and `V` uniform
on `[0, 1]` and the mutation counts `K` of law `μ` on `ℕ`; for `μ = Poisson(m)` it is
`BirthDeathTumourTree.noiseLaw m` (`noiseLaw_poissonMeasure`). The wanted statements take `μ` of
mean `w / 2`, the source's mean number of new mutations of a daughter cell.

This file adds the counts and events of the source, with counts of cells in `ℕ∞` and counts of
mutations in `ℝ≥0∞`, so no value is truncated:

* `population P ω t`: the number `Z₀(t)` of cells alive at time `t`; it is positive exactly on
  `BirthDeathTumourTree.Survives 1 r₀ d₀ t` (`zero_lt_population_iff`), and it is
  `BirthDeathTumourTree.popSize 1 r₀ d₀ t ω` when finitely many cells are alive
  (`population_eq_popSize`);
* `IsSkeleton`: the skeleton cells at time `t`, alive cells with a living descendant at every later
  time;
* `cloneSize` and `skeletonCloneSize`: the numbers of cells and of skeleton cells at time `t` that
  descend from a cell (the cell included); when the first is finite it is
  `BirthDeathTumourTree.familySize` (`cloneSize_eq_familySize`);
* `siteFrequencySpectrum P ω t j` and `skeletonSiteFrequencySpectrum P ω t j`: the numbers `S_j(t)`
  and `S̃_j(t)` of new mutations of non-founder cells carried by exactly `j` cells, respectively
  `j` skeleton cells, at time `t`; for `j ≥ 1`, when finitely many cells are alive, `S_j(t)` is
  `BirthDeathTumourTree.sfsNewCount 1 r₀ d₀ t j ω` (`siteFrequencySpectrum_eq_sfsNewCount`);
* `survivalEvent`, `reachesSize` and `hittingTime`: the event `Ω∞` that some cell is alive at every
  time `t ≥ 0`, the event `{τ_N < ∞}` and the time `τ_N`.

The expectations of the spectra are stated in
`WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted`; that of `S_j(τ_N)` is proved in
`Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrumHittingTime`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving
tumors: a transition between power laws reveals a signature of cell viability", Theoretical
Population Biology 142 (2021), 67–90; arXiv:2102.11959v2, Sections 2.1–2.3, 3.2 (eqs. (10)–(11))
and 4.1 (eqs. (18)–(19)). <https://doi.org/10.48550/arXiv.2102.11959>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal NNReal
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (Cell Noise IsAlive IsDescendant
  newMutations Survives)

namespace Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-- The law of the noise for a law `μ` on `ℕ` of the mutation counts: independent copies, over all
potential cells, of `(U, V, K)` with `U` and `V` uniform on `[0, 1]` and `K` of law `μ`, all
independent.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Sections 2.1 and 2.3. -/
noncomputable def noiseLaw (μ : Measure ℕ) : Measure Noise :=
  Measure.infinitePi fun _ : Cell ↦ (volume : Measure I).prod ((volume : Measure I).prod μ)

instance isProbabilityMeasure_noiseLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (noiseLaw μ) := by
  unfold noiseLaw
  infer_instance

/-- With Poisson mutation counts the noise law is that of `BirthDeathTumourTree`:
`noiseLaw (Poisson(m)) = BirthDeathTumourTree.noiseLaw m`. -/
theorem noiseLaw_poissonMeasure (m : ℝ≥0) :
    noiseLaw (poissonMeasure m) = BirthDeathTumourTree.noiseLaw m :=
  rfl

namespace BirthDeathParams

variable (P : BirthDeathParams)

/-- The tumour size `Z₀(t)`: the number of cells alive at time `t` in the cell tree with one
founder, division rate `r₀` and death rate `d₀`, in `ℕ∞`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
noncomputable def population (ω : Noise) (t : ℝ) : ℕ∞ :=
  {c : Cell | IsAlive 1 P.divisionRate P.deathRate ω t c}.encard

/-- The tumour size is positive exactly when some cell is alive:
`0 < Z₀(t) ↔ ω ∈ BirthDeathTumourTree.Survives 1 r₀ d₀ t`. -/
theorem zero_lt_population_iff (ω : Noise) (t : ℝ) :
    0 < P.population ω t ↔ ω ∈ Survives 1 P.divisionRate P.deathRate t :=
  Set.encard_pos

/-- When finitely many cells are alive at time `t`, the tumour size is
`BirthDeathTumourTree.popSize 1 r₀ d₀ t ω`. -/
theorem population_eq_popSize {ω : Noise} {t : ℝ}
    (h : {c : Cell | IsAlive 1 P.divisionRate P.deathRate ω t c}.Finite) :
    P.population ω t = BirthDeathTumourTree.popSize 1 P.divisionRate P.deathRate t ω :=
  h.cast_ncard_eq.symm

/-- The cell `c` is a skeleton cell at time `t`: it is alive at `t`, and at every time `s ≥ t` some
descendant of `c` (`c` included) is alive.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.2. -/
def IsSkeleton (ω : Noise) (t : ℝ) (c : Cell) : Prop :=
  IsAlive 1 P.divisionRate P.deathRate ω t c ∧
    ∀ s, t ≤ s → ∃ c' : Cell, IsDescendant c c' ∧ IsAlive 1 P.divisionRate P.deathRate ω s c'

/-- The number of cells alive at time `t` that descend from `c` (`c` included), in `ℕ∞`. -/
noncomputable def cloneSize (ω : Noise) (t : ℝ) (c : Cell) : ℕ∞ :=
  {c' : Cell | IsAlive 1 P.divisionRate P.deathRate ω t c' ∧ IsDescendant c c'}.encard

/-- When finitely many cells alive at time `t` descend from `c`, `cloneSize c` is
`BirthDeathTumourTree.familySize 1 r₀ d₀ t ω c`. -/
theorem cloneSize_eq_familySize {ω : Noise} {t : ℝ} {c : Cell}
    (h : {c' : Cell | IsAlive 1 P.divisionRate P.deathRate ω t c' ∧ IsDescendant c c'}.Finite) :
    P.cloneSize ω t c = BirthDeathTumourTree.familySize 1 P.divisionRate P.deathRate t ω c :=
  h.cast_ncard_eq.symm

/-- The number of skeleton cells at time `t` that descend from `c` (`c` included), in `ℕ∞`. -/
noncomputable def skeletonCloneSize (ω : Noise) (t : ℝ) (c : Cell) : ℕ∞ :=
  {c' : Cell | P.IsSkeleton ω t c' ∧ IsDescendant c c'}.encard

/-- **The site frequency spectrum** `S_j(t)`: the sum of the new mutations `K` of the non-founder
cells `c` with `cloneSize c = j` at time `t`, `∑_{c, c ≠ founder} K_c · 1{cloneSize c = j}`, in
`ℝ≥0∞`. The source takes `j ≥ 1` (for `j = 0` the sum also counts the mutations of cells with no
living descendant).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1. -/
noncomputable def siteFrequencySpectrum (ω : Noise) (t : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑' c : Cell, if c.2 ≠ [] ∧ P.cloneSize ω t c = j then (newMutations ω c : ℝ≥0∞) else 0

private lemma isBorn_of_append {b d : ℝ} {ω : Noise} {i : ℕ} (p : List Bool) :
    ∀ s : List Bool, BirthDeathTumourTree.IsBorn 1 b d ω i (s ++ p) →
      BirthDeathTumourTree.IsBorn 1 b d ω i p
  | [], h => h
  | _ :: s, h => isBorn_of_append p s h.1

private lemma birthTime_le_append {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) (i : ℕ)
    (p : List Bool) : ∀ s : List Bool,
      BirthDeathTumourTree.birthTime b d ω i p ≤ BirthDeathTumourTree.birthTime b d ω i (s ++ p)
  | [] => le_rfl
  | _ :: s => by
      have h1 := birthTime_le_append hbd ω i p s
      have h2 := BirthDeathTumourTree.lifetime_nonneg hbd ω (i, s ++ p)
      simp only [List.cons_append, BirthDeathTumourTree.birthTime]
      linarith

private lemma bornBy_of_isDescendant {b d : ℝ} (hbd : 0 < b + d) {ω : Noise} {t : ℝ}
    {c c' : Cell} (hd : IsDescendant c c') (ha : IsAlive 1 b d ω t c') :
    BirthDeathTumourTree.BornBy 1 b d ω t c := by
  obtain ⟨h1, s, hs⟩ := hd
  obtain ⟨⟨hb, ht⟩, -⟩ := ha
  rw [← hs, h1] at hb ht
  exact ⟨isBorn_of_append c.2 s hb, (birthTime_le_append hbd ω c.1 c.2 s).trans ht⟩

/-- For `j ≥ 1`, when finitely many cells are alive at time `t`, `S_j(t)` is
`BirthDeathTumourTree.sfsNewCount 1 r₀ d₀ t j ω`. -/
theorem siteFrequencySpectrum_eq_sfsNewCount {ω : Noise} {t : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (h : {c : Cell | IsAlive 1 P.divisionRate P.deathRate ω t c}.Finite) :
    P.siteFrequencySpectrum ω t j =
      (BirthDeathTumourTree.sfsNewCount 1 P.divisionRate P.deathRate t j ω : ℝ≥0∞) := by
  have hj0 : j ≠ 0 := by omega
  have hbd : 0 < P.divisionRate + P.deathRate := by
    linarith [P.divisionRate_pos, P.deathRate_nonneg]
  have hD : ∀ c : Cell, {c' : Cell | IsAlive 1 P.divisionRate P.deathRate ω t c' ∧
      IsDescendant c c'}.Finite := fun c ↦ h.subset fun c' hc' ↦ hc'.1
  have hne : ∀ c : Cell,
      BirthDeathTumourTree.familySize 1 P.divisionRate P.deathRate t ω c = j →
        ∃ c', IsAlive 1 P.divisionRate P.deathRate ω t c' ∧ IsDescendant c c' := by
    intro c hf
    have h0 : BirthDeathTumourTree.familySize 1 P.divisionRate P.deathRate t ω c ≠ 0 := by
      rw [hf]
      exact hj0
    exact Set.nonempty_of_ncard_ne_zero h0
  have hmem : ∀ c : Cell, (c.2 ≠ [] ∧ P.cloneSize ω t c = j) ↔
      c ∈ BirthDeathTumourTree.branches 1 P.divisionRate P.deathRate t j ω := by
    intro c
    rw [P.cloneSize_eq_familySize (hD c), Nat.cast_inj]
    constructor
    · rintro ⟨h2, hf⟩
      obtain ⟨c', hc'⟩ := hne c hf
      exact ⟨h2, bornBy_of_isDescendant hbd hc'.2 hc'.1, hf⟩
    · rintro ⟨h2, -, hf⟩
      exact ⟨h2, hf⟩
  have hB : (BirthDeathTumourTree.branches 1 P.divisionRate P.deathRate t j ω).Finite := by
    refine (h.biUnion fun c' _ ↦
      (Set.finite_singleton c'.1).prod (List.finite_toSet c'.2.tails)).subset ?_
    intro c hc
    obtain ⟨c', hc'⟩ := hne c hc.2.2
    exact Set.mem_biUnion hc'.1
      ⟨Set.mem_singleton_iff.2 hc'.2.1.symm, (List.mem_tails _ _).2 hc'.2.2⟩
  rw [siteFrequencySpectrum, BirthDeathTumourTree.sfsNewCount,
    finsum_mem_eq_finite_toFinset_sum _ hB, Nat.cast_sum]
  refine (tsum_eq_sum (s := hB.toFinset) ?_).trans (Finset.sum_congr rfl fun c hc ↦ ?_)
  · intro c hc
    exact ite_eq_right fun h' ↦ hc (hB.mem_toFinset.2 ((hmem c).1 h'))
  · exact ite_eq_left ((hmem c).2 (hB.mem_toFinset.1 hc))

/-- **The skeleton site frequency spectrum** `S̃_j(t)`: the sum of the new mutations `K` of the
non-founder cells `c` with `skeletonCloneSize c = j` at time `t`,
`∑_{c, c ≠ founder} K_c · 1{skeletonCloneSize c = j}`, in `ℝ≥0∞`. The source takes `j ≥ 1`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 3.2. -/
noncomputable def skeletonSiteFrequencySpectrum (ω : Noise) (t : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑' c : Cell, if c.2 ≠ [] ∧ P.skeletonCloneSize ω t c = j then (newMutations ω c : ℝ≥0∞) else 0

/-- The non-extinction event `Ω∞ = {Z₀(t) > 0 for all t ≥ 0}`: for every `t ≥ 0`,
`ω ∈ BirthDeathTumourTree.Survives 1 r₀ d₀ t`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
def survivalEvent : Set Noise :=
  {ω | ∀ t, 0 ≤ t → ω ∈ Survives 1 P.divisionRate P.deathRate t}

/-- The event `{τ_N < ∞}` that the tumour has exactly `N` cells at some time `t ≥ 0`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eq. (19). -/
def reachesSize (N : ℕ) : Set Noise := {ω | ∃ t, 0 ≤ t ∧ P.population ω t = N}

/-- The hitting time `τ_N = inf {t ≥ 0 | Z₀(t) = N}`, a real infimum: it is meant on the event
`reachesSize P N`, and is `0` (`sInf ∅`) off it.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eq. (19). -/
noncomputable def hittingTime (ω : Noise) (N : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ P.population ω t = N}

end BirthDeathParams

end Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
