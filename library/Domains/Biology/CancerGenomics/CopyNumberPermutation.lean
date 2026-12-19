/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn

/-!
# A permutation null for co-occurrence in measured copy-number profiles

Zack et al., *Pan-cancer patterns of somatic copy number alteration*, Nature Genetics 45
(2013), 1134–1140, Online Methods §7, “Correlation analysis” (doi:10.1038/ng.2760).

A chromosome labels a block of columns of the observed sample-by-marker table. The same
permutation of sample labels is used for the whole block. Initial randomization respects both
lineage and sub-lineage; subsequent proposals exchange labels within a lineage. Use a constant
sub-lineage when only lineage is recorded. This preserves marker marginals within a lineage,
but can change cross-chromosome co-occurrences. The two sums in the displayed formula of §7
are signed, not absolute deviations.

The paper gives the acceptance weight `1 - E` without specifying what to do when it is not a
probability. We interpret it as the threshold `U < 1 - E` for a uniform draw on `[0,1]`:
negative weights never accept and weights above one always accept. We take a step with no
eligible proposal to leave the assignment unchanged. These explicit boundary conventions yield
a count on every run, without conditioning on successful draws or assuming stationarity.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopyNumberPermutation

/-- The two counted calls. A table entry of `none` means neither event was called. -/
inductive Event | amplification | deletion deriving DecidableEq

variable {S C M L : Type*}

/-- One stratum-preserving permutation of the sample labels per chromosome. -/
abbrev Assignment (C : Type*) {S L : Type*} (stratum : S → L) :=
  C → {e : Equiv.Perm S // ∀ j, stratum (e j) = stratum j}

/-- The reassigned call at sample `j`, marker `m` is `x ((σ (chr m)).val j) m`: change the
sample label for the whole chromosome, keeping the marker fixed (Zack et al. 2013, Methods §7). -/
def reassign {stratum : S → L} (chr : M → C) (x : S → M → Option Event)
    (σ : Assignment C stratum) (j : S) (m : M) : Option Event :=
  x ((σ (chr m)).val j) m

/-- Every event count at a fixed marker is unchanged even within a single stratum. -/
theorem marginal_reassign [Fintype S] [DecidableEq L] (stratum : S → L) (chr : M → C)
    (x : S → M → Option Event) (σ : Assignment C stratum) (l : L) (m : M) (k : Event) :
    (∑ j, if stratum j = l ∧ reassign chr x σ j m = some k then 1 else 0) =
      ∑ j, if stratum j = l ∧ x j m = some k then (1 : ℕ) else 0 := by
  let f := fun j => if stratum j = l ∧ x j m = some k then (1 : ℕ) else 0
  refine Eq.trans (Finset.sum_congr rfl (g := fun j => f ((σ (chr m)).val j)) ?_)
    (Equiv.sum_comp (σ (chr m)).val f)
  intro j _
  by_cases h : stratum j = l <;> simp [f, reassign, (σ (chr m)).property, h]

/-- Swap two sample labels on just one chromosome of an assignment. A swap is a proposal on
observations: it neither moves a marker nor splits a chromosome profile. -/
def swapOn [DecidableEq C] [DecidableEq S] {stratum : S → L} (σ : Assignment C stratum)
    (c : C) (a b : S) (hab : stratum a = stratum b) : Assignment C stratum := fun d =>
  if d = c then
    ⟨(Equiv.swap a b).trans (σ d).val, by
      intro j
      rw [Equiv.trans_apply, (σ d).property]
      by_cases ha : j = a
      · simpa [ha] using hab.symm
      by_cases hb : j = b
      · simpa [hb] using hab
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]⟩
  else σ d

/-- Number of markers in sample `j` with the specified observed event call. -/
def burden [Fintype M] (x : S → M → Option Event) (k : Event) (j : S) : ℕ :=
  (Finset.univ.filter fun m => x j m = some k).card

/-- For event kind `k`, let `b j = burden x k j` be the observed marker count and
`b' j = burden y k j` the proposed count. The dimensionless change is
`∑ j, (b' j - b j) / (b j + 1)`, with signed real subtraction, including when `b j = 0`
(Zack et al. 2013, Online Methods §7). -/
noncomputable def burdenChange [Fintype S] [Fintype M] (x y : S → M → Option Event)
    (k : Event) : ℝ :=
  ∑ j, ((burden y k j : ℝ) - burden x k j) / ((burden x k j : ℝ) + 1)

/-- The two positive temperature factors for amplification and deletion, respectively. -/
abbrev Temperatures := Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)

/-- The signed `E_tot` of Zack et al. (2013), Online Methods §7: for `t = (T_amp, T_del)` it is
`T_amp * burdenChange x y .amplification + T_del * burdenChange x y .deletion`. The reference
`x` is the original measured table, not the table at the previous step. -/
noncomputable def mismatch [Fintype S] [Fintype M] (t : Temperatures)
    (x y : S → M → Option Event) : ℝ :=
  t.1.val * burdenChange x y .amplification + t.2.val * burdenChange x y .deletion

/-- With unchanged burden profiles the signed mismatch is zero. The converse need not hold. -/
theorem mismatch_of_burden_eq [Fintype S] [Fintype M] (t : Temperatures)
    {x y : S → M → Option Event} (h : ∀ k j, burden y k j = burden x k j) : mismatch t x y = 0 := by
  simp [mismatch, burdenChange, h]

/-- `max 0 (min 1 (1 - e))`, the probability of `U < 1 - e` for a uniform `U` on `[0,1]`.
It agrees with the stated `1 - E_tot` of Zack et al. (2013), Online Methods §7, wherever that
weight is a probability. The uniform-threshold interpretation outside that range is a convention. -/
noncomputable def acceptanceProbability (e : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one (1 - e)

/-- An ordered pair of distinct sample labels in the same stratum. -/
abbrev SamplePair {S L : Type*} (stratum : S → L) :=
  {p : S × S // p.1 ≠ p.2 ∧ stratum p.1 = stratum p.2}

/-- The uniform probability mass function on a finite nonempty type `α`:
every element has mass `1 / card α`. -/
noncomputable def uniformDraw (α : Type*) [Finite α] [Nonempty α] : PMF α := by
  letI : MeasurableSpace α := ⊤
  exact (ProbabilityTheory.uniformOn (Set.univ : Set α)).toPMF

/-- Draw each chromosome's assignment independently and uniformly within strata: uniform
mass on the Cartesian product of their permutation sets. Distinct assignments are counted
even when the measured profiles they assign happen to coincide (Zack et al. 2013, Methods §7). -/
noncomputable def initialLaw [Finite C] [Fintype S] (stratum : S → L) :
    PMF (Assignment C stratum) := by
  letI : Nonempty (Assignment C stratum) := ⟨fun _ => ⟨Equiv.refl _, fun _ => rfl⟩⟩
  exact uniformDraw _

/-- Given current assignment `σ`, chromosome `c` and eligible pair `(a,b)`, propose
`τ = swapOn σ c a b` and set `e = mismatch t x (reassign chr x τ)`. Choose `τ` with probability
`max 0 (min 1 (1 - e))` and otherwise keep `σ` (the threshold interpretation of the swap in
Zack et al. 2013, Online Methods §7). -/
noncomputable def swapStep [DecidableEq C] [DecidableEq S] [Fintype S] [Fintype M]
    {stratum : S → L} (chr : M → C) (x : S → M → Option Event) (t : Temperatures)
    (σ : Assignment C stratum) (c : C) (pair : SamplePair stratum) : PMF (Assignment C stratum) :=
  let τ := swapOn σ c pair.val.1 pair.val.2 pair.property.2
  let p := acceptanceProbability (mismatch t x (reassign chr x τ))
  (ProbabilityTheory.bernoulliMeasure true false p).toPMF.map (fun b => if b then τ else σ)

/-- Count the samples with both specified calls at the two specified markers. -/
def cooccurrences [Fintype S] (x : S → M → Option Event) (m n : M) (k q : Event) : ℕ :=
  (Finset.univ.filter fun j => x j m = some k ∧ x j n = some q).card

/-- The law after a finite list of temperatures in chronological order (Zack et al. 2013,
Online Methods §7). Start uniformly within `(lineage, sublineage)` for each chromosome. At each
step draw a uniform chromosome and an independent uniform ordered pair of distinct samples
within one lineage and apply `swapStep`. Pooling eligible pairs fixes the lineage weights. If
there is no chromosome or no eligible pair, leave the current assignment unchanged. -/
noncomputable def assignmentLaw {U : Type*} [Finite C] [DecidableEq C] [Fintype S]
    [DecidableEq S] [Fintype M] (lineage : S → L) (sublineage : S → U) (chr : M → C)
    (x : S → M → Option Event) (temps : List Temperatures) : PMF (Assignment C lineage) := by
  classical
  let start := (initialLaw (C := C) fun j => (lineage j, sublineage j)).map fun σ =>
    (fun c => ⟨(σ c).val, fun j => congrArg Prod.fst ((σ c).property j)⟩ : Assignment C lineage)
  exact temps.foldl (init := start) fun law t =>
    if h : Nonempty (C × SamplePair lineage) then
      law.bind fun σ => (uniformDraw (C × SamplePair lineage)).bind fun p =>
        swapStep chr x t σ p.1 p.2
    else law

/-- **Disruption-preserving permutation null for co-occurrence of copy-number events**
(Zack et al. 2013, Online Methods §7). For markers `(m,n)` on distinct chromosomes and event
kinds `(k,q)`, this is the law of the number of samples with both calls after the given finite,
componentwise nondecreasing temperature schedule. The per-sample burdens enter the acceptance
probability; the null does not condition on their matching exactly. -/
noncomputable def disruptionPreservingPermutationNull {U : Type*} [Finite C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype M] (lineage : S → L) (sublineage : S → U) (chr : M → C)
    (x : S → M → Option Event) (temps : {ts : List Temperatures // ts.Pairwise (· ≤ ·)})
    (markers : {p : M × M // chr p.1 ≠ chr p.2}) (k q : Event) : PMF ℕ :=
  (assignmentLaw lineage sublineage chr x temps.val).map fun σ =>
    cooccurrences (reassign chr x σ) markers.val.1 markers.val.2 k q

end Domains.Biology.CancerGenomics.CopyNumberPermutation
