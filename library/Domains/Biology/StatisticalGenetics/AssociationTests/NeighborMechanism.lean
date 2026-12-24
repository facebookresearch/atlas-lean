/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.Privacy.ExponentialWithoutReplacement
public import Domains.Biology.StatisticalGenetics.AssociationTests.CochranArmitageFixedMargin
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Mathlib.InformationTheory.Hamming

/-!
# The neighbor mechanism for differentially private selection of SNPs

A case–control genome-wide association study records, for `R` cases and `S` controls, the genotype
of every individual at `K` SNPs: the number `0`, `1` or `2` of copies of a fixed allele. Two such
databases are neighbours if they differ in exactly one individual. A SNP is significant when its
allelic test statistic exceeds a threshold `ω`, and its neighbor distance counts how many
individuals would have to change for it to switch between significant and not significant. The
neighbor mechanism releases `m` SNPs, drawn one after the other without replacement with
probabilities proportional to `exp (ε d_i / (2 m))`, where `d_i` is the neighbor distance of SNP
`i`.

## Main results

* `abs_neighborDistance_sub_le`: changing one individual changes every neighbor distance by at
  most `1`.
* `neighborMechanism_differentiallyPrivate`: the neighbor mechanism is `ε`-differentially
  private for neighbouring genotype databases.

## Implementation notes

* The allelic test statistic is `ArmitageTrend.allelicStat` of
  `Domains.Biology.StatisticalGenetics.GenomicPrediction`, applied to the genotype counts, which are
  `CochranArmitageFixedMargin.classCount` of
  `Domains.Biology.StatisticalGenetics.AssociationTests.CochranArmitageFixedMargin`;
  `snpStatistic_eq` gives the closed form of the source. As on the ATLAS roadmap page *Neighbor
  mechanism for differentially private selection of associated SNPs*, `R` is the size of the
  cohort whose genotype counts are `r₀, r₁, r₂` (the cases) and `S` that of the controls.
  Section 3.2 of the source names the two sizes the other way round, which does not fit its
  formula for the statistic.
* Algorithm 1 of the source writes the distance of a significant SNP with databases on which the
  statistic is below `ω`; its text defines the neighbor distance as the distance to a database on
  which the SNP switches between significant and not significant. `neighborDistance` follows the
  text. The two agree when no database has the statistic exactly equal to `ω`.

## References

* S. Simmons and B. Berger, "Realizing privacy preserving genome-wide association studies",
  Bioinformatics 32 (2016), 1293–1300, Definition 1, Sections 3.1–3.3 and 3.5, and Algorithm 1,
  https://doi.org/10.1093/bioinformatics/btw009.
-/

public section

open MeasureTheory Cslib.Crypto.Privacy MathlibExt.Biology.StatisticalGenetics
  MathlibExt.Biology.StatisticalGenetics.GenomicPrediction

namespace Domains.Biology.StatisticalGenetics.NeighborMechanism

/-- **Genotype databases.** A case–control study with `R` cases and `S` controls, genotyped at `K`
SNPs: `D (.inl j) i` is the number of copies (`0`, `1` or `2`) of a fixed allele that case `j`
carries at SNP `i`, and `D (.inr j) i` is the same for control `j`. The cohort of each individual
is part of its index, so the cohort sizes `R` and `S` are fixed.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Sections 3.2 and 3.3. -/
abbrev GenotypeDatabase (R S K : ℕ) := Fin R ⊕ Fin S → Fin K → Fin 3

variable {R S K : ℕ}

/-- **Neighbouring genotype databases.** Two genotype databases are neighbours if they differ in
exactly one individual: their Hamming distance, the number of individuals whose genotypes differ at
some SNP, is `1`.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Section 3.1, with the cohort sizes fixed as in Section 3.3. -/
def Neighbors (D D' : GenotypeDatabase R S K) : Prop :=
  hammingDist D D' = 1

-- Unfolds `Neighbors`.
theorem neighbors_iff (D D' : GenotypeDatabase R S K) : Neighbors D D' ↔ hammingDist D D' = 1 := by
  rw [Neighbors]

/-- **Genotype counts of the cases.** `caseCount D i g` is the number `r_g` of cases that carry
`g` copies of the counted allele at SNP `i`: `CochranArmitageFixedMargin.classCount` of the
genotypes of the cases at SNP `i`.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Section 3.2. -/
def caseCount (D : GenotypeDatabase R S K) (i : Fin K) (g : Fin 3) : ℕ :=
  CochranArmitageFixedMargin.classCount (fun j : Fin R ↦ D (.inl j) i) g

-- Unfolds `caseCount`.
theorem caseCount_def (D : GenotypeDatabase R S K) (i : Fin K) (g : Fin 3) :
    caseCount D i g = CochranArmitageFixedMargin.classCount (fun j : Fin R ↦ D (.inl j) i) g := by
  rw [caseCount]

/-- **Genotype counts of the controls.** `controlCount D i g` is the number `s_g` of controls that
carry `g` copies of the counted allele at SNP `i`: `CochranArmitageFixedMargin.classCount` of the
genotypes of the controls at SNP `i`.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Section 3.2. -/
def controlCount (D : GenotypeDatabase R S K) (i : Fin K) (g : Fin 3) : ℕ :=
  CochranArmitageFixedMargin.classCount (fun j : Fin S ↦ D (.inr j) i) g

-- Unfolds `controlCount`.
theorem controlCount_def (D : GenotypeDatabase R S K) (i : Fin K) (g : Fin 3) :
    controlCount D i g =
      CochranArmitageFixedMargin.classCount (fun j : Fin S ↦ D (.inr j) i) g := by
  rw [controlCount]

/-- **Allelic test statistic of a SNP.** `snpStatistic D i` is the allelic test statistic of SNP
`i` on `D`, Pearson's statistic of the `2 × 2` table of allele counts of the cases and the controls
(`ArmitageTrend.allelicStat` of the genotype counts `r_g` and `s_g`).

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Section 3.2. -/
noncomputable def snpStatistic (D : GenotypeDatabase R S K) (i : Fin K) : ℝ :=
  ArmitageTrend.allelicStat (fun g ↦ (caseCount D i g : ℝ)) (fun g ↦ (controlCount D i g : ℝ))

-- Unfolds `snpStatistic`.
theorem snpStatistic_def (D : GenotypeDatabase R S K) (i : Fin K) :
    snpStatistic D i =
      ArmitageTrend.allelicStat (fun g ↦ (caseCount D i g : ℝ))
        (fun g ↦ (controlCount D i g : ℝ)) := by
  rw [snpStatistic]

/-- **The allelic test statistic in closed form.** For `R` cases and `S` controls, `N = R + S`,
the numbers `r_g` and `s_g` of cases and of controls that carry `g` copies of the counted allele at
SNP `i`, and `x = 2 r₀ + r₁` and `y = 2 s₀ + s₁`, the numbers of copies of the allele not counted
by the genotypes in the cases and in the controls,
`snpStatistic D i = 2 N (x S - y R)² / (R S (x + y) (2 N - x - y))`, with `x / 0` read as `0`.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Section 3.2, which names `S` the number of cases and `R` that
of controls; here `R` is the size of the cohort of `r₀, r₁, r₂`, as on the ATLAS roadmap page
*Neighbor mechanism for differentially private selection of associated SNPs* and in Section 3.5. -/
theorem snpStatistic_eq (D : GenotypeDatabase R S K) (i : Fin K) :
    snpStatistic D i =
      2 * (R + S) * ((2 * caseCount D i 0 + caseCount D i 1) * S -
          (2 * controlCount D i 0 + controlCount D i 1) * R) ^ 2 /
        (R * S * ((2 * caseCount D i 0 + caseCount D i 1) +
            (2 * controlCount D i 0 + controlCount D i 1)) *
          (2 * (R + S) - (2 * caseCount D i 0 + caseCount D i 1) -
            (2 * controlCount D i 0 + controlCount D i 1))) := by
  have hR : ((caseCount D i 0 : ℕ) : ℝ) + caseCount D i 1 + caseCount D i 2 = R := by
    have h := CochranArmitageFixedMargin.sum_classCount fun j : Fin R ↦ D (.inl j) i
    rw [Fin.sum_univ_three] at h
    simp only [caseCount_def]
    exact_mod_cast h
  have hS : ((controlCount D i 0 : ℕ) : ℝ) + controlCount D i 1 + controlCount D i 2 = S := by
    have h := CochranArmitageFixedMargin.sum_classCount fun j : Fin S ↦ D (.inr j) i
    rw [Fin.sum_univ_three] at h
    simp only [controlCount_def]
    exact_mod_cast h
  rw [snpStatistic_def, ArmitageTrend.allelicStat, ArmitageTrend.pearson2x2]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add]
  rw [← hR, ← hS]
  generalize ((caseCount D i 0 : ℕ) : ℝ) = r₀
  generalize ((caseCount D i 1 : ℕ) : ℝ) = r₁
  generalize ((caseCount D i 2 : ℕ) : ℝ) = r₂
  generalize ((controlCount D i 0 : ℕ) : ℝ) = s₀
  generalize ((controlCount D i 1 : ℕ) : ℝ) = s₁
  generalize ((controlCount D i 2 : ℕ) : ℝ) = s₂
  have key (n X Q : ℝ) : n * (4 * X) / (4 * Q) = n * X / Q := by
    rw [mul_left_comm, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  convert (key (2 * (r₀ + r₁ + r₂ + (s₀ + s₁ + s₂)))
    (((2 * r₀ + r₁) * (s₀ + s₁ + s₂) - (2 * s₀ + s₁) * (r₀ + r₁ + r₂)) ^ 2)
    ((r₀ + r₁ + r₂) * (s₀ + s₁ + s₂) * ((2 * r₀ + r₁) + (2 * s₀ + s₁)) *
      (2 * (r₀ + r₁ + r₂ + (s₀ + s₁ + s₂)) - (2 * r₀ + r₁) - (2 * s₀ + s₁)))) using 2 <;> ring

/-- **Neighbor distance.** Fix a threshold `ω`; SNP `i` is significant on `D` when its allelic test
statistic exceeds `ω`. If SNP `i` is significant, `neighborDistance ω D i` is the least Hamming
distance from `D` to a database on which it is not significant; otherwise it is `1` minus the least
Hamming distance from `D` to a database on which it is significant. So it counts the fewest
individuals whose genotypes must change, with the cohorts fixed, for SNP `i` to switch between
significant and not significant, positively for significant SNPs and as `1 - d` for the others.
If no database lies on the other side of `ω`, the least distance is taken to be `0`, for every
database.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Section 3.3 and Algorithm 1; Algorithm 1 writes the
significant case with databases on which the statistic is below `ω`, and the definition follows
the text of Section 3.3. -/
noncomputable def neighborDistance (ω : ℝ) (D : GenotypeDatabase R S K) (i : Fin K) : ℤ :=
  if ω < snpStatistic D i then
    ((sInf {k : ℕ | ∃ D' : GenotypeDatabase R S K, snpStatistic D' i ≤ ω ∧
      hammingDist D D' = k} : ℕ) : ℤ)
  else
    1 - ((sInf {k : ℕ | ∃ D' : GenotypeDatabase R S K, ω < snpStatistic D' i ∧
      hammingDist D D' = k} : ℕ) : ℤ)

-- Unfolds `neighborDistance`.
theorem neighborDistance_def (ω : ℝ) (D : GenotypeDatabase R S K) (i : Fin K) :
    neighborDistance ω D i =
      if ω < snpStatistic D i then
        ((sInf {k : ℕ | ∃ D' : GenotypeDatabase R S K, snpStatistic D' i ≤ ω ∧
          hammingDist D D' = k} : ℕ) : ℤ)
      else
        1 - ((sInf {k : ℕ | ∃ D' : GenotypeDatabase R S K, ω < snpStatistic D' i ∧
          hammingDist D D' = k} : ℕ) : ℤ) := by
  rw [neighborDistance]

private theorem sInf_le_hammingDist {P : GenotypeDatabase R S K → Prop}
    (D : GenotypeDatabase R S K) {D' : GenotypeDatabase R S K} (h : P D') :
    sInf {k : ℕ | ∃ E, P E ∧ hammingDist D E = k} ≤ hammingDist D D' :=
  Nat.sInf_le ⟨D', h, rfl⟩

private theorem one_le_sInf {P : GenotypeDatabase R S K → Prop} {D : GenotypeDatabase R S K}
    (hD : ¬ P D) {D' : GenotypeDatabase R S K} (hD' : P D') :
    1 ≤ sInf {k : ℕ | ∃ E, P E ∧ hammingDist D E = k} := by
  obtain ⟨F, hF, hk⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ E, P E ∧ hammingDist D E = k})
    ⟨_, D', hD', rfl⟩
  rw [← hk, Nat.one_le_iff_ne_zero, Ne, hammingDist_eq_zero]
  rintro rfl
  exact hD hF

private theorem sInf_le_sInf_add_one {P : GenotypeDatabase R S K → Prop}
    {D D' : GenotypeDatabase R S K} (h : hammingDist D D' ≤ 1) :
    sInf {k : ℕ | ∃ E, P E ∧ hammingDist D E = k} ≤
      sInf {k : ℕ | ∃ E, P E ∧ hammingDist D' E = k} + 1 := by
  by_cases hP : ∃ E, P E
  · obtain ⟨E, hE⟩ := hP
    obtain ⟨F, hF, hk⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ E, P E ∧ hammingDist D' E = k})
      ⟨_, E, hE, rfl⟩
    have h₁ := sInf_le_hammingDist D hF
    have h₂ := hammingDist_triangle D D' F
    omega
  · simp only [not_exists] at hP
    have : {k : ℕ | ∃ E, P E ∧ hammingDist D E = k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨E, hE, _⟩ ↦ hP E hE
    rw [this, Nat.sInf_empty]
    exact Nat.zero_le _

/-- **The neighbor distance has sensitivity one.** If two genotype databases differ in at most one
individual, the neighbor distances of every SNP on them differ by at most `1`.

Source: the ATLAS roadmap page *Neighbor mechanism for differentially private selection of
associated SNPs* (its Expansion); the proof is derived here. -/
theorem abs_neighborDistance_sub_le (ω : ℝ) {D D' : GenotypeDatabase R S K}
    (h : hammingDist D D' ≤ 1) (i : Fin K) :
    |neighborDistance ω D i - neighborDistance ω D' i| ≤ 1 := by
  -- On one side of the threshold, the triangle inequality for the Hamming distance moves the
  -- least distance by at most one; across it, the two distances are `1` and `0`.
  have h' : hammingDist D' D ≤ 1 := by rwa [hammingDist_comm]
  rw [abs_le]
  by_cases hD : ω < snpStatistic D i <;> by_cases hD' : ω < snpStatistic D' i <;>
    simp only [neighborDistance, hD, hD', ↓reduceIte]
  · have h₁ := sInf_le_sInf_add_one (P := fun E ↦ snpStatistic E i ≤ ω) h
    have h₂ := sInf_le_sInf_add_one (P := fun E ↦ snpStatistic E i ≤ ω) h'
    beta_reduce at h₁ h₂
    omega
  · have hle : snpStatistic D' i ≤ ω := not_lt.mp hD'
    have a₁ := sInf_le_hammingDist (P := fun E ↦ snpStatistic E i ≤ ω) D hle
    have a₂ := one_le_sInf (P := fun E ↦ snpStatistic E i ≤ ω) (not_le.mpr hD) hle
    have b₁ := sInf_le_hammingDist (P := fun E ↦ ω < snpStatistic E i) D' hD
    have b₂ := one_le_sInf (P := fun E ↦ ω < snpStatistic E i) hD' hD
    beta_reduce at a₁ a₂ b₁ b₂
    omega
  · have hle : snpStatistic D i ≤ ω := not_lt.mp hD
    have a₁ := sInf_le_hammingDist (P := fun E ↦ ω < snpStatistic E i) D hD'
    have a₂ := one_le_sInf (P := fun E ↦ ω < snpStatistic E i) hD hD'
    have b₁ := sInf_le_hammingDist (P := fun E ↦ snpStatistic E i ≤ ω) D' hle
    have b₂ := one_le_sInf (P := fun E ↦ snpStatistic E i ≤ ω) (not_le.mpr hD') hle
    beta_reduce at a₁ a₂ b₁ b₂
    omega
  · have h₁ := sInf_le_sInf_add_one (P := fun E ↦ ω < snpStatistic E i) h
    have h₂ := sInf_le_sInf_add_one (P := fun E ↦ ω < snpStatistic E i) h'
    beta_reduce at h₁ h₂
    omega

/-- **Significant SNPs have positive neighbor distance.** If SNP `i` is significant on `D` and some
database makes it not significant, its neighbor distance is at least `1`.

Source: derived here. -/
theorem one_le_neighborDistance {ω : ℝ} {D : GenotypeDatabase R S K} {i : Fin K}
    (hD : ω < snpStatistic D i) {D' : GenotypeDatabase R S K} (hD' : snpStatistic D' i ≤ ω) :
    1 ≤ neighborDistance ω D i := by
  have := one_le_sInf (P := fun E ↦ snpStatistic E i ≤ ω) (not_le.mpr hD) hD'
  beta_reduce at this
  simp only [neighborDistance, hD, ↓reduceIte]
  exact_mod_cast this

/-- **SNPs that are not significant have nonpositive neighbor distance.** If SNP `i` is not
significant on `D` and some database makes it significant, its neighbor distance is at most `0`.

Source: derived here. -/
theorem neighborDistance_nonpos {ω : ℝ} {D : GenotypeDatabase R S K} {i : Fin K}
    (hD : snpStatistic D i ≤ ω) {D' : GenotypeDatabase R S K} (hD' : ω < snpStatistic D' i) :
    neighborDistance ω D i ≤ 0 := by
  have := one_le_sInf (P := fun E ↦ ω < snpStatistic E i) (not_lt.mpr hD) hD'
  beta_reduce at this
  have hD₂ : ¬ ω < snpStatistic D i := not_lt.mpr hD
  simp only [neighborDistance, hD₂, ↓reduceIte]
  omega

/-- **Neighbor mechanism.** On genotype database `D`, draw `m` SNPs one after the other without
replacement, each among the SNPs not drawn before with probability proportional to
`exp (ε d_i / (2 m))`, where `d_i = neighborDistance ω D i`, and release them in order. If `m`
exceeds the number `K` of SNPs there is no such draw and the measure is `0`; for `m = 0` it is the
unit mass on the empty list.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Algorithm 1. -/
noncomputable def neighborMechanism (ε ω : ℝ) (m : ℕ) (D : GenotypeDatabase R S K) :
    Measure (Fin m → Fin K) :=
  expMechWithoutReplacement (ε / m) 1 m (fun D i ↦ (neighborDistance ω D i : ℝ)) D

-- Unfolds `neighborMechanism`.
theorem neighborMechanism_def (ε ω : ℝ) (m : ℕ) (D : GenotypeDatabase R S K) :
    neighborMechanism ε ω m D =
      expMechWithoutReplacement (ε / m) 1 m (fun D i ↦ (neighborDistance ω D i : ℝ)) D := by
  rw [neighborMechanism]

/-- **Weights of the neighbor mechanism.** The neighbor mechanism draws SNP `i` with weight
`exp (ε d_i / (2 m))`, where `d_i = neighborDistance ω D i` is the neighbor distance of SNP `i` on
`D` at the threshold `ω`, with `x / 0` read as `0` (for `m = 0`).

Source: derived here. -/
theorem neighborMechanism_weight (ε ω : ℝ) (m : ℕ) (D : GenotypeDatabase R S K) (i : Fin K) :
    expMechWeight (ε / m) 1 (fun D i ↦ (neighborDistance ω D i : ℝ)) D i =
      Real.exp (ε * neighborDistance ω D i / (2 * m)) := by
  rw [expMechWeight]
  congr 1
  ring

/-- **The neighbor mechanism releases a list of `m` SNPs.** If `m ≤ K`, the neighbor mechanism is
a probability measure on the ordered lists of `m` SNPs.

Source: derived here. -/
theorem isProbabilityMeasure_neighborMechanism (ε ω : ℝ) {m : ℕ} (hm : m ≤ K)
    (D : GenotypeDatabase R S K) : IsProbabilityMeasure (neighborMechanism ε ω m D) :=
  isProbabilityMeasure_expMechWithoutReplacement _ _ (by simpa using hm) _ _

/-- **The neighbor mechanism is differentially private.** Consider `R` cases and `S` controls
genotyped at `K` SNPs, two genotype databases being neighbours when exactly one individual's
genotypes differ, with the cohorts fixed. For every threshold `ω`, every `ε ≥ 0` and every `m`,
drawing `m` SNPs without replacement with weights `exp (ε d_i / (2 m))`, where `d_i` is the
neighbor distance of SNP `i`, is `ε`-differentially private (for `m > K` the measure is `0` and the
bound is trivial).

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Definition 1 and Algorithm 1, stated there for `ε > 0`. -/
theorem neighborMechanism_differentiallyPrivate (ω : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    DifferentiallyPrivate (Neighbors (R := R) (S := S) (K := K)) (neighborMechanism ε ω m) ε 0 := by
  -- Each draw is the exponential mechanism with parameter `ε / m` for a utility of sensitivity
  -- `1`, and the `m` draws without replacement compose to `m (ε / m) ≤ ε`.
  have h := expMechWithoutReplacement_differentiallyPrivate
    (Adj := Neighbors (R := R) (S := S) (K := K)) (u := fun D i ↦ (neighborDistance ω D i : ℝ))
    (div_nonneg hε m.cast_nonneg) one_pos (fun D D' hDD' i ↦ by
      have := abs_neighborDistance_sub_le ω (show hammingDist D D' = 1 from hDD').le i
      exact_mod_cast this) m
  refine h.mono ?_ le_rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hε
  · rw [mul_div_cancel₀ ε (by exact_mod_cast hm.ne')]

end Domains.Biology.StatisticalGenetics.NeighborMechanism
