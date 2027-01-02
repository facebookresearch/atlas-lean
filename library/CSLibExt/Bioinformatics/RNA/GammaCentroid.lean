/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.GammaCentroid
public import CSLibExt.Bioinformatics.RNA.SparseSankoff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# γ-centroid estimators of RNA secondary structure

The γ-centroid estimator of Hamada, Kiryu, Iwasaki and Asai (`Cslib.Bioinformatics.GammaCentroid`)
for RNA secondary structure. A structure ensemble `E` of a sequence `s`
(`SparseSankoff.Ensemble pair m s ℝ`) puts nonnegative weights `E.weight P` on finitely many
secondary structures `P` of `s` (`Nussinov.IsStructure pair m s`): when the total weight
`Z = ∑_P E.weight P` is positive, the structure `P` has probability `E.weight P / Z` and the pair
`(i, j)` has the base-pair probability `E.pairProb (i, j)`, the probability of the structures
containing it. Representing a set of pairs by its binary vector over the ordered pairs of positions
of `s` turns `E` into weights on binary vectors (a posterior when `Z > 0`) whose marginals are the
base-pair probabilities. For `Z > 0` and `0 ≤ γ ≤ 1`, the pairs of base-pair probability greater
than `1 / (γ + 1)` form a secondary structure whose vector is a γ-centroid estimator over the
vectors of all secondary structures of `s`, and the only one when no base-pair probability equals
`1 / (γ + 1)`: the γ-centroid structure is found by thresholding the base-pair probabilities.

McCaskill's product-weight ensemble (`SparseSankoff.ofWeight`: each secondary structure weighted
by the product of nonnegative base-pair weights, the additive energy model of the McCaskill module;
its base-pair probabilities are `PartitionFunction.pairProb` by `SparseSankoff.pairProb_ofWeight`)
and the Boltzmann ensemble of a loop energy model (`SparseSankoff.boltzmann`) have `Z > 0`
(`sum_weight_ofWeight_pos`, `sum_weight_boltzmann_pos`);
`thresholdStructure_ofWeight_isGammaCentroidEstimator` states the thresholding for McCaskill's
product-weight ensemble with `PartitionFunction.pairProb`.

* `toVector s P`: the binary vector of a set `P` of pairs, over the ordered pairs of positions of
  `s`; `structureVectors pair m s`: the vectors of the secondary structures of `s`.
* `structurePosterior E`: a binary vector gets `E.prob` of the structures of `E` it represents
  (their weight divided by `Z`, and `0` when `Z = 0`); this is nonnegative, vanishes off
  `structureVectors pair m s`, and has total weight `1` when `Z > 0` (`structurePosterior_nonneg`,
  `structurePosterior_eq_zero`, `sum_structurePosterior`).
* `thresholdStructure E t`: the ordered pairs of positions of base-pair probability greater than
  `t`; for `t ≥ 1/2` it is a secondary structure (`isStructure_thresholdStructure`).

## Main results

* `marginal_structurePosterior`: the marginals of `structurePosterior E` are the base-pair
  probabilities `E.pairProb`.
* `thresholdStructure_isGammaCentroidEstimator`: for `Z > 0` and `0 ≤ γ ≤ 1`, the threshold
  structure at `1 / (γ + 1)` is a secondary structure whose vector is a γ-centroid estimator over
  `structureVectors pair m s`, and the only secondary structure with that property when no
  base-pair probability equals `1 / (γ + 1)`.

## References

* M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
  bioinformatics*, PLoS ONE 6 (2011), e16450, Corollary 1 and Appendix, "Secondary structure
  prediction of an RNA sequence (Problem 2)", Estimator 2 and Property 6.
* J. S. McCaskill, *The equilibrium partition function and base pair binding probabilities for
  RNA secondary structure*, Biopolymers 29 (1990), 1105–1119.
-/

@[expose] public section

set_option autoImplicit false

open Finset Cslib.Bioinformatics.GammaCentroid Cslib.Bioinformatics.RNA.Nussinov
  Cslib.Bioinformatics.RNA.PartitionFunction
open Cslib.Bioinformatics.RNA.SparseSankoff (Ensemble ofWeight boltzmann)

namespace Cslib.Bioinformatics.RNA.GammaCentroid

variable {B : Type*} (pair : B → B → Prop) (m : ℕ) (s : List B)

/-- **Binary vector of a set of pairs.** For a sequence $s$ and a set $P$ of pairs of natural
numbers, the binary vector of $P$ is indexed by the ordered pairs $(i, j)$ of positions of $s$ and
is $1$ exactly at the pairs $(i, j)$ that lie in $P$.

Source: as stated on the repository page `threshold-structure-is-gamma-centroid-es.md` in the
folder `mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Appendix, "Secondary structure prediction of an RNA sequence (Problem 2)",
Property 6, from Corollary 1; the uniqueness clause is derived on the page), and gives no full
reference for it (not read; unverified). -/
def toVector (P : Finset (ℕ × ℕ)) : Fin s.length × Fin s.length → Bool :=
  fun q => decide ((q.1.val, q.2.val) ∈ P)

/-- **Vectors of the secondary structures.** For a relation saying which bases can pair, a minimum
hairpin size $m$ and a sequence $s$, this is the set of the binary vectors, over the ordered pairs
of positions of $s$, of the secondary structures of $s$.

Source: as stated on the repository page `threshold-structure-is-gamma-centroid-es.md` in the
folder `mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Appendix, "Secondary structure prediction of an RNA sequence (Problem 2)",
Property 6, from Corollary 1; the uniqueness clause is derived on the page), and gives no full
reference for it (not read; unverified). -/
def structureVectors : Set (Fin s.length × Fin s.length → Bool) :=
  {y | ∃ P ∈ structures pair m s, toVector s P = y}

variable {pair m s}

/-- **Posterior on binary vectors of a structure ensemble.** For a structure ensemble $E$ of a
sequence $s$, with weights $w(P)$ on the secondary structures $P$ of its support and total weight
$Z = \sum_P w(P)$, a binary vector $y$ over the ordered pairs of positions of $s$ gets the weight
$\pi(y) = (\sum_{P : \text{the vector of } P \text{ is } y} w(P)) / Z$, the probability of the
structures of $E$ that $y$ represents, with $x / 0$ read as $0$.

Source: as stated on the repository page `marginal-structure-posterior.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Eq. (7) and Appendix, "Secondary structure prediction of an RNA sequence
(Problem 2)" (the marginalized probability is the base-pairing probability)), and gives no full
reference for it (not read; unverified). -/
noncomputable def structurePosterior (E : Ensemble pair m s ℝ)
    (y : Fin s.length × Fin s.length → Bool) : ℝ :=
  E.prob fun P => toVector s P = y

/-- **Threshold structure.** For a structure ensemble $E$ of a sequence $s$, with weights $w(P)$
on the secondary structures $P$ of its support and total weight $Z = \sum_P w(P)$, and a real
number $t$, the threshold structure is the set of the ordered pairs $(i, j)$ of positions of $s$
whose base-pair probability $(\sum_{P \ni (i, j)} w(P)) / Z$ is greater than $t$, with $x / 0$
read as $0$.

Allowing any real $t$ is introduced here; the page takes $t = 1 / (\gamma + 1)$ with
$0 \le \gamma \le 1$.

Source: as stated on the repository page `threshold-structure-is-gamma-centroid-es.md` in the
folder `mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Appendix, "Secondary structure prediction of an RNA sequence (Problem 2)",
Property 6, from Corollary 1; the uniqueness clause is derived on the page), and gives no full
reference for it (not read; unverified). -/
noncomputable def thresholdStructure (E : Ensemble pair m s ℝ) (t : ℝ) : Finset (ℕ × ℕ) :=
  {q ∈ range s.length ×ˢ range s.length | t < E.pairProb q}

-- Both positions of a pair of a secondary structure of `s` lie in `s`.
private theorem lt_length_of_mem {P : Finset (ℕ × ℕ)} (hP : IsStructure pair m s P)
    {p : ℕ × ℕ} (hp : p ∈ P) : p.1 < s.length ∧ p.2 < s.length := by
  obtain ⟨a, b, ha, hb, _⟩ := hP.compl p hp
  exact ⟨(List.getElem?_eq_some_iff.mp ha).choose, (List.getElem?_eq_some_iff.mp hb).choose⟩

-- Secondary structures with the same vector are equal.
theorem toVector_injOn :
    Set.InjOn (toVector s) (structures pair m s : Set (Finset (ℕ × ℕ))) := by
  intro P hP Q hQ h
  rw [Finset.mem_coe, mem_structures] at hP hQ
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := lt_length_of_mem hP hp
    simpa [toVector, hp] using congrFun h (⟨p.1, h1⟩, ⟨p.2, h2⟩)
  · intro hq
    obtain ⟨h1, h2⟩ := lt_length_of_mem hQ hq
    simpa [toVector, hq] using congrFun h (⟨p.1, h1⟩, ⟨p.2, h2⟩)

-- The posterior is nonnegative.
theorem structurePosterior_nonneg (E : Ensemble pair m s ℝ)
    (y : Fin s.length × Fin s.length → Bool) : 0 ≤ structurePosterior E y :=
  E.prob_nonneg _

-- When the total weight of `E` is positive, the posterior has total weight `1`.
theorem sum_structurePosterior (E : Ensemble pair m s ℝ)
    (hE : 0 < ∑ P ∈ E.support, E.weight P) : ∑ y, structurePosterior E y = 1 := by
  simp only [structurePosterior, Ensemble.prob, ← sum_div, sum_fiberwise]
  exact div_self hE.ne'

-- The posterior vanishes off the vectors of secondary structures.
theorem structurePosterior_eq_zero (E : Ensemble pair m s ℝ)
    {y : Fin s.length × Fin s.length → Bool} (hy : y ∉ structureVectors pair m s) :
    structurePosterior E y = 0 := by
  rw [structurePosterior, Ensemble.prob, sum_eq_zero, zero_div]
  intro P hP
  rw [mem_filter] at hP
  exact absurd ⟨P, (mem_structures pair m s P).mpr (E.isStructure P hP.1), hP.2⟩ hy

/-- **Marginals of an RNA structure ensemble are its base-pair probabilities.** Let `E` be a
structure ensemble of a sequence `s` (`SparseSankoff.Ensemble pair m s ℝ`), with weights
`E.weight P` on the secondary structures `P` of its support and total weight
`Z = ∑_P E.weight P`. Index binary vectors by the ordered pairs `(i, j)` of positions of `s`
(`i, j < |s|`), and give each binary vector `y` the weight
`π(y) = (∑_{P : vector of P = y} E.weight P) / Z`, where the vector of `P` is `1` exactly at the
pairs of `P` and `x/0` is read as `0`. Then for every ordered pair `(i, j)` of positions of `s`,
the marginal weight `∑_{y : y (i, j) = 1} π(y)` equals
`E.pairProb (i, j) = (∑_{P ∋ (i, j)} E.weight P) / Z`, so both are `0` when `Z = 0`; when `Z > 0`
this is the base-pair probability of `(i, j)`, the probability that a structure of `E` contains it.
For McCaskill's product-weight ensemble (`SparseSankoff.ofWeight`), whose structures are weighted
by products of nonnegative base-pair weights, the base-pair probabilities are
`PartitionFunction.pairProb` (`SparseSankoff.pairProb_ofWeight`).

The source's version: Hamada et al. take a probability distribution `p⁽ˢ⁾(θ | x)` (from the
McCaskill, SCFG or CONTRAfold model) on the pseudoknot-free secondary structures of `x`, whose
marginal `p_ij = ∑_θ I(θ_ij = 1) p⁽ˢ⁾(θ | x)` at a base pair `(i, j)`, `i < j`, is the
base-pairing probability.

Source: M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
bioinformatics*, PLoS ONE 6 (2011), e16450, Eq. (7) and Appendix, "Secondary structure
prediction of an RNA sequence (Problem 2)" (the marginalized probability is the base-pairing
probability). -/
theorem marginal_structurePosterior (E : Ensemble pair m s ℝ) (q : Fin s.length × Fin s.length) :
    marginal (structurePosterior E) q = E.pairProb (q.1.val, q.2.val) := by
  rw [marginal, Ensemble.pairProb, Ensemble.prob]
  simp only [structurePosterior, Ensemble.prob, ← sum_div]
  congr 1
  rw [sum_fiberwise_eq_sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext P
  simp [toVector]

-- A pair of positive base-pair probability lies in some structure of the ensemble.
private theorem exists_mem_of_pairProb_pos (E : Ensemble pair m s ℝ) {p : ℕ × ℕ}
    (h : 0 < E.pairProb p) : ∃ P ∈ E.support, p ∈ P := by
  by_contra hne
  have h0 : ∑ P ∈ E.support with p ∈ P, E.weight P = 0 := by
    refine sum_eq_zero fun P hP => ?_
    rw [mem_filter] at hP
    exact absurd ⟨P, hP.1, hP.2⟩ hne
  rw [Ensemble.pairProb, Ensemble.prob, h0, zero_div] at h
  exact lt_irrefl 0 h

-- For `t ≥ 1/2`, any two pairs of the threshold structure lie together in some structure of the
-- ensemble: otherwise their base-pair probabilities, both greater than `t`, would sum to at most
-- `1` (`SparseSankoff.Ensemble.sum_prob_le_one`).
private theorem exists_mem_and_mem (E : Ensemble pair m s ℝ) {t : ℝ} (ht : 1 / 2 ≤ t)
    {p q : ℕ × ℕ} (hp : p ∈ thresholdStructure E t) (hq : q ∈ thresholdStructure E t) :
    ∃ P ∈ E.support, p ∈ P ∧ q ∈ P := by
  have hpt : t < E.pairProb p := (mem_filter.mp hp).2
  have hqt : t < E.pairProb q := (mem_filter.mp hq).2
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨P, hP, hpP⟩ := exists_mem_of_pairProb_pos E (by linarith)
    exact ⟨P, hP, hpP, hpP⟩
  · by_contra hne
    have hsum := E.sum_prob_le_one {p, q} (fun x P => x ∈ P) (by
      intro P hP x hx x' hx' hxP hx'P
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
      · rfl
      · exact absurd ⟨P, hP, hxP, hx'P⟩ hne
      · exact absurd ⟨P, hP, hx'P, hxP⟩ hne
      · rfl)
    rw [Finset.sum_pair hpq] at hsum
    have h2 : E.pairProb p + E.pairProb q ≤ 1 := hsum
    linarith

-- For `t ≥ 1/2`, the threshold structure is a secondary structure.
theorem isStructure_thresholdStructure (E : Ensemble pair m s ℝ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    IsStructure pair m s (thresholdStructure E t) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp q hq => ?_⟩
  · obtain ⟨P, hP, hpP, -⟩ := exists_mem_and_mem E ht hp hp
    exact (E.isStructure P hP).loop p hpP
  · obtain ⟨P, hP, hpP, -⟩ := exists_mem_and_mem E ht hp hp
    exact (E.isStructure P hP).compl p hpP
  · obtain ⟨P, hP, hpP, hqP⟩ := exists_mem_and_mem E ht hp hq
    exact (E.isStructure P hP).disjoint p hpP q hqP hpq
  · obtain ⟨P, hP, hpP, hqP⟩ := exists_mem_and_mem E ht hp hq
    exact (E.isStructure P hP).noncrossing p hpP q hqP

-- The vector of the threshold structure at `1 / (γ + 1)` is the consensus estimator of the
-- posterior.
theorem toVector_thresholdStructure (E : Ensemble pair m s ℝ) (γ : ℝ) :
    toVector s (thresholdStructure E (1 / (γ + 1))) = consensus (structurePosterior E) γ := by
  funext q
  simp [toVector, thresholdStructure, consensus, marginal_structurePosterior]

/-- **γ-centroid RNA secondary structures by thresholding base-pair probabilities.** Let `E` be a
structure ensemble of a sequence `s` (`SparseSankoff.Ensemble pair m s ℝ`): nonnegative weights
`E.weight P` on finitely many secondary structures `P` of `s` (`Nussinov.IsStructure pair m s`),
of positive total weight `Z`, so that `P` has probability `E.weight P / Z` and the pair `(i, j)`
has the base-pair probability `E.pairProb (i, j)`, the probability of the structures containing it.
Represent a set of pairs by its binary vector over the ordered pairs of positions of `s`, which is
`1` exactly at its pairs, and give each binary vector the probability of the structures of `E` it
represents (`structurePosterior`). Let `0 ≤ γ ≤ 1` and let `T` be the set of ordered pairs
`(i, j)` of positions of `s` with base-pair probability greater than `1 / (γ + 1)`. Then `T` is a
secondary structure; its vector is a γ-centroid estimator (`IsGammaCentroidEstimator`) over the
vectors of all secondary structures of `s`; and if no ordered pair of positions has base-pair
probability exactly `1 / (γ + 1)`, every secondary structure whose vector is a γ-centroid estimator
equals `T`. McCaskill's product-weight ensemble (`SparseSankoff.ofWeight`, whose structures are
weighted by products of nonnegative base-pair weights) and the Boltzmann ensemble of a loop energy
model (`SparseSankoff.boltzmann`) have positive total weight (`sum_weight_ofWeight_pos`,
`sum_weight_boltzmann_pos`).

The source's version: Hamada et al. take `γ ∈ [0, 1]` and a probability distribution (from the
McCaskill, SCFG or CONTRAfold model) on all pseudoknot-free secondary structures of the sequence,
whose base pairs `(i, j)`, `i < j`, need not be complementary; those structures are the case of
`Nussinov.IsStructure` where `pair` relates every two bases and `m = 0`.

Source: M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
bioinformatics*, PLoS ONE 6 (2011), e16450, Appendix, "Secondary structure prediction of an RNA
sequence (Problem 2)", Property 6, from Corollary 1; the uniqueness clause is derived here. -/
theorem thresholdStructure_isGammaCentroidEstimator (E : Ensemble pair m s ℝ)
    (hE : 0 < ∑ P ∈ E.support, E.weight P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsStructure pair m s (thresholdStructure E (1 / (γ + 1))) ∧
      IsGammaCentroidEstimator (structurePosterior E) γ (structureVectors pair m s)
        (toVector s (thresholdStructure E (1 / (γ + 1)))) ∧
      ((∀ i j, i < s.length → j < s.length → E.pairProb (i, j) ≠ 1 / (γ + 1)) →
        ∀ P ∈ structures pair m s,
          IsGammaCentroidEstimator (structurePosterior E) γ (structureVectors pair m s)
              (toVector s P) →
            P = thresholdStructure E (1 / (γ + 1))) := by
  have ht : 1 / 2 ≤ 1 / (γ + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hT := isStructure_thresholdStructure E ht
  have hTmem : thresholdStructure E (1 / (γ + 1)) ∈ structures pair m s :=
    (mem_structures pair m s _).mpr hT
  have hc : consensus (structurePosterior E) γ ∈ structureVectors pair m s :=
    ⟨_, hTmem, toVector_thresholdStructure E γ⟩
  have hsum := sum_structurePosterior E hE
  refine ⟨hT, ?_, fun hne P hP hPc => ?_⟩
  · rw [toVector_thresholdStructure]
    exact isGammaCentroidEstimator_consensus _ hsum (by linarith) hc
  · have hne' (q : Fin s.length × Fin s.length) :
        marginal (structurePosterior E) q ≠ 1 / (γ + 1) := by
      rw [marginal_structurePosterior]
      exact hne _ _ q.1.isLt q.2.isLt
    have h := eq_consensus_of_isGammaCentroidEstimator _ hsum (by linarith) hc hne' hPc
    rw [← toVector_thresholdStructure] at h
    exact toVector_injOn hP hTmem h

/-! ### McCaskill's ensemble and the Boltzmann ensemble -/

-- McCaskill's product-weight ensemble of nonnegative base-pair weights has total weight at least
-- `1`, the weight of the empty structure, so positive total weight.
theorem sum_weight_ofWeight_pos {w : ℕ → ℕ → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    0 < ∑ P ∈ (ofWeight pair m s w hw).support, (ofWeight pair m s w hw).weight P :=
  lt_of_lt_of_le one_pos (one_le_sum_weight pair m s w hw)

-- The Boltzmann ensemble of a loop energy model has positive total weight: its weights are
-- exponentials and its support contains the empty structure.
theorem sum_weight_boltzmann_pos (L : Zuker.LoopEnergy) (RT : ℝ) :
    0 < ∑ P ∈ (boltzmann pair m s L RT).support, (boltzmann pair m s L RT).weight P := by
  have he : (∅ : Finset (ℕ × ℕ)) ∈ structures pair m s :=
    (mem_structures pair m s ∅).mpr ⟨by simp, by simp, by simp, by simp⟩
  exact sum_pos (fun _ _ => Real.exp_pos _) ⟨_, he⟩

-- The thresholding for McCaskill's product-weight ensemble of nonnegative base-pair weights `w`,
-- with its base-pair probabilities `PartitionFunction.pairProb`: for `0 ≤ γ ≤ 1`, the ordered
-- pairs of positions with `pairProb pair m s w i j > 1 / (γ + 1)` form a secondary structure whose
-- vector is a γ-centroid estimator, the only secondary structure with that property when no
-- ordered pair of positions has `pairProb pair m s w i j = 1 / (γ + 1)`.
theorem thresholdStructure_ofWeight_isGammaCentroidEstimator {w : ℕ → ℕ → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    thresholdStructure (ofWeight pair m s w hw) (1 / (γ + 1)) =
        {q ∈ range s.length ×ˢ range s.length | 1 / (γ + 1) < pairProb pair m s w q.1 q.2} ∧
      IsStructure pair m s (thresholdStructure (ofWeight pair m s w hw) (1 / (γ + 1))) ∧
      IsGammaCentroidEstimator (structurePosterior (ofWeight pair m s w hw)) γ
        (structureVectors pair m s)
        (toVector s (thresholdStructure (ofWeight pair m s w hw) (1 / (γ + 1)))) ∧
      ((∀ i j, i < s.length → j < s.length → pairProb pair m s w i j ≠ 1 / (γ + 1)) →
        ∀ P ∈ structures pair m s,
          IsGammaCentroidEstimator (structurePosterior (ofWeight pair m s w hw)) γ
              (structureVectors pair m s) (toVector s P) →
            P = thresholdStructure (ofWeight pair m s w hw) (1 / (γ + 1))) :=
  ⟨rfl, thresholdStructure_isGammaCentroidEstimator _ (sum_weight_ofWeight_pos hw) hγ0 hγ1⟩

end Cslib.Bioinformatics.RNA.GammaCentroid
