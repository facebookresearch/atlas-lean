/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import Domains.Biology.PopulationGenetics.EwensWatterson
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parsimony of an exchangeable six-leaf sample

We compare a caterpillar with a three-cherry tree under the Ewens law on allele sizes,
with uniform allocation to labelled leaves. The mean Fitch score of the caterpillar minus
that of the three-cherry tree is $θ/60 + O(θ^2)$ as $θ$ decreases to zero.
-/

@[expose] public section

open Finset Filter Asymptotics
open scoped Topology
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning Tree
open Cslib.Bioinformatics.Phylogenetics.Parsimony
open MathlibExt.Biology.PopulationGenetics.Ewens

namespace Biology.Phylogenetics.SixLeafParsimony

variable {S : Type} [DecidableEq S]

/-- Unit-cost caterpillar on leaves 0 through 5, rooted on the middle edge. The cherries
are the pairs 0, 1 and 4, 5. -/
def caterpillar : Tree (Fin 6) S Cost :=
  node unitCost (node unitCost (node unitCost (leaf 0) unitCost (leaf 1)) unitCost (leaf 2))
    unitCost (node unitCost (leaf 3) unitCost (node unitCost (leaf 4) unitCost (leaf 5)))

/-- Unit-cost tree with cherries 0, 1 and 2, 3 and 4, 5, rooted on the edge between
the first cherry and the central vertex. -/
def symmetric : Tree (Fin 6) S Cost :=
  node unitCost (node unitCost (leaf 0) unitCost (leaf 1)) unitCost
    (node unitCost (node unitCost (leaf 2) unitCost (leaf 3)) unitCost
      (node unitCost (leaf 4) unitCost (leaf 5)))

/-- Fitch score on the caterpillar minus the score on the three-cherry tree for a site
pattern on the six leaves. -/
def scoreGap (χ : Fin 6 → S) : ℤ :=
  ((fitch χ caterpillar).2 : ℤ) - (fitch χ symmetric).2

noncomputable section

/-- Mean score difference for a binary site whose true state occurs on a uniform subset of
$k$ of the six leaves. For $k>6$ the empty average is zero. -/
def splitMean (k : ℕ) : ℝ :=
  ((∑ s ∈ (univ : Finset (Fin 6)).powersetCard k,
    scoreGap (fun i => decide (i ∈ s)) : ℤ) : ℝ) / (Nat.choose 6 k : ℝ)

/-- The mean caterpillar excess is zero for constant and singleton patterns, $1/15$ for
a uniform two-leaf subset and $-1/10$ for a uniform three-leaf subset. -/
theorem splitMean_values :
    splitMean 0 = 0 ∧ splitMean 1 = 0 ∧ splitMean 2 = 1 / 15 ∧ splitMean 3 = -1 / 10 := by
  let total := fun k => ∑ s ∈ (univ : Finset (Fin 6)).powersetCard k,
    scoreGap (fun i => decide (i ∈ s))
  have h : total 0 = 0 ∧ total 1 = 0 ∧ total 2 = 1 ∧ total 3 = -2 := by decide +kernel
  dsimp only [total] at h
  unfold splitMean
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  norm_num [Nat.choose]

/-- Mean score gap given the allele sizes $π$. A single allele gives a constant site.
For two alleles, the smaller class (one designated class in a tie) is a uniform subset.
For three or more, order the parts by any fixed choice, give successive blocks distinct
states, and permute the six leaves uniformly. -/
def conditionalGap (π : Nat.Partition 6) : ℝ :=
  if π.parts.card ≤ 1 then splitMean 0
  else if π.parts.card = 2 then
    splitMean (if 1 ∈ π.parts then 1 else if 2 ∈ π.parts then 2 else 3)
  else
    let c := (Nat.Partition.ofComposition_surj π).choose
    (∑ σ : Equiv.Perm (Fin 6), (scoreGap (c.index ∘ σ) : ℝ)) /
      Fintype.card (Equiv.Perm (Fin 6))

/-- Expected caterpillar score minus three-cherry score for a six-leaf site with Ewens
allele sizes at rate $θ>0$ and uniform allocation conditional on sizes. At $θ=0$ the
formula gives zero, with division by zero interpreted as zero. -/
def expectedGap (θ : ℝ) : ℝ :=
  ∑ π : Nat.Partition 6, ewensProb θ π * conditionalGap π

/-- Six observations split into two alleles of sizes two and four. -/
def twoFour : Nat.Partition 6 where
  parts := {2, 4}
  parts_pos := by simp
  parts_sum := by simp

/-- Six observations split into two alleles of size three each. -/
def threeThree : Nat.Partition 6 where
  parts := {3, 3}
  parts_pos := by simp
  parts_sum := by simp

private def denom (θ : ℝ) : ℝ := (θ + 1) * (θ + 2) * (θ + 3) * (θ + 4) * (θ + 5)

/-- Under the Ewens law with $θ>0$ on six leaves, the probabilities of sizes $(2,4)$ and
$(3,3)$ are $90θ/D$ and $40θ/D$, respectively, where $D=(θ+1)(θ+2)(θ+3)(θ+4)(θ+5)$. -/
theorem informative_probabilities {θ : ℝ} (hθ : 0 < θ) :
    ewensProb θ twoFour = 90 * θ / ((θ + 1) * (θ + 2) * (θ + 3) * (θ + 4) * (θ + 5)) ∧
    ewensProb θ threeThree = 40 * θ / ((θ + 1) * (θ + 2) * (θ + 3) * (θ + 4) * (θ + 5)) := by
  constructor <;>
    norm_num [ewensProb, twoFour, threeThree, ascPochhammer_succ_eval, Nat.factorial,
      Multiset.count_cons] <;> field_simp <;> ring

private lemma other_small_gap (π : Nat.Partition 6) (hc : π.parts.card ≤ 2)
    (hne : π ∉ ({twoFour, threeThree} : Finset (Nat.Partition 6))) : conditionalGap π = 0 := by
  by_cases h : π.parts.card ≤ 1
  · rw [conditionalGap, ite_eq_left h, splitMean_values.1]
  have htwo : π.parts.card = 2 := by omega
  have hone : 1 ∈ π.parts := by
    obtain ⟨x, y, he⟩ := Multiset.card_eq_two.mp htwo
    have hs := π.parts_sum
    have hx : 0 < x := π.parts_pos (by simp [he])
    have hy : 0 < y := π.parts_pos (by simp [he])
    have hsum : x + y = 6 := by simpa [he] using hs
    suffices hxy : 1 = x ∨ 1 = y by simpa [he] using hxy
    by_contra hn
    apply hne
    have cases : x = 2 ∧ y = 4 ∨ x = 4 ∧ y = 2 ∨ x = 3 ∧ y = 3 := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_insert.mpr (Or.inl (Nat.Partition.ext he))
    · apply mem_insert.mpr
      exact Or.inl (Nat.Partition.ext (he.trans (Multiset.pair_comm 4 2)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Nat.Partition.ext he)))
  rw [conditionalGap, ite_eq_right h, ite_eq_left htwo, ite_eq_left hone, splitMean_values.2.1]

private lemma small_gap {θ : ℝ} (hθ : 0 < θ) :
    (∑ π : Nat.Partition 6 with π.parts.card ≤ 2, ewensProb θ π * conditionalGap π) =
      2 * θ / denom θ := by
  have hsub : ({twoFour, threeThree} : Finset (Nat.Partition 6)) ⊆
      univ.filter (fun π => π.parts.card ≤ 2) := by
    intro π hπ
    simp only [mem_insert, mem_singleton] at hπ
    rcases hπ with rfl | rfl <;> simp [twoFour, threeThree]
  rw [← sum_subset hsub (fun π hπ hn => by
    rw [other_small_gap π (mem_filter.mp hπ).2 hn, mul_zero]), sum_pair (by decide)]
  have h24 : conditionalGap twoFour = 1 / 15 := by
    simpa [conditionalGap, twoFour] using splitMean_values.2.2.1
  have h33 : conditionalGap threeThree = -1 / 10 := by
    simpa [conditionalGap, threeThree] using splitMean_values.2.2.2
  rw [h24, h33, (informative_probabilities hθ).1, (informative_probabilities hθ).2]
  unfold denom
  ring

private lemma quadratic {f : ℝ → ℝ} (p : ℝ → ℝ) (hp : ContinuousAt p 0)
    (hf : ∀ θ > 0, f θ = θ ^ 2 * p θ / denom θ) :
    f =O[𝓝[>] 0] (fun θ => θ ^ 2) := by
  have hd : ContinuousAt denom 0 := by unfold denom; fun_prop
  have h := (hp.div hd (by norm_num [denom])).tendsto.isBigO_one ℝ
  have ho := (isBigO_refl (fun θ : ℝ => θ ^ 2) (𝓝 0)).mul h
  refine (ho.mono nhdsWithin_le_nhds).congr' ?_ (.of_forall fun θ => mul_one _)
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [hf θ hθ, Pi.div_apply, mul_div_assoc]

/-- Under uniform allocation of Ewens allele sizes to six leaves, the expected Fitch score
on the caterpillar minus that on the three-cherry tree is $θ/60 + O(θ^2)$ as $θ → 0^+$. -/
theorem expectedGap_sub_linear_isBigO :
    (fun θ => expectedGap θ - θ / 60) =O[𝓝[>] 0] (fun θ : ℝ => θ ^ 2) := by
  have low : (fun θ => 2 * θ / denom θ - θ / 60) =O[𝓝[>] 0] (fun θ : ℝ => θ ^ 2) := by
    refine quadratic (fun θ => -(274 + 225 * θ + 85 * θ ^ 2 + 15 * θ ^ 3 + θ ^ 4) / 60)
      (by fun_prop) ?_
    intro θ hθ
    unfold denom
    field_simp
    ring
  have high : (fun θ => ∑ π : Nat.Partition 6 with ¬π.parts.card ≤ 2,
      ewensProb θ π * conditionalGap π) =O[𝓝[>] 0] (fun θ : ℝ => θ ^ 2) := by
    refine IsBigO.fun_sum fun π hπ => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ π.parts.card from
      Nat.lt_of_not_ge (mem_filter.mp hπ).2)
    refine quadratic (fun θ => θ ^ k * cycleTypeWeight π * conditionalGap π) (by fun_prop) ?_
    intro θ hθ
    rw [ewensProb_eq_mul_cycleTypeWeight, hk, pow_add]
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one,
      Nat.cast_zero, Nat.cast_succ, add_zero, one_mul, denom]
    field_simp
    ring
  refine (low.add high).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  unfold expectedGap
  rw [← sum_filter_add_sum_filter_not univ (fun π : Nat.Partition 6 => π.parts.card ≤ 2),
    small_gap hθ]
  ring

end

end Biology.Phylogenetics.SixLeafParsimony
