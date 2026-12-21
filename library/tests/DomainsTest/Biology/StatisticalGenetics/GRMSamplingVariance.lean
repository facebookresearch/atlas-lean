/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GRMSamplingVariance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-! # Tests for `Domains.Biology.StatisticalGenetics.GRMSamplingVariance` -/

open MeasureTheory ProbabilityTheory MathlibExt.Biology.StatisticalGenetics.Relatedness
open MathlibExt.Biology.StatisticalGenetics.GREML (grm)
open Domains.Biology.StatisticalGenetics.GRMSamplingVariance

namespace DomainsTest.GRMSamplingVariance

/-! ### Non-vacuity: two unrelated individuals at two independent SNPs

Eight independent fair coins `ω (s, i, c)`, one for each gene copy `c` of each individual `i` at
each SNP `s` (all three in `Fin 2`). At each SNP the allele frequency is `1/2`, nobody is inbred
and the two individuals' allele counts are independent, and the two SNPs are independent: every
hypothesis of `relationship_sampling_variance` holds, with `M = 2` SNPs. -/

/-- A fair coin on `Fin 2`. -/
noncomputable def coin : Measure (Fin 2) := (2 : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_mul_cancel]⟩

theorem integral_coin (g : Fin 2 → ℝ) : ∫ b, g b ∂coin = (g 0 + g 1) / 2 := by
  simp [coin, integral_smul_measure, Fin.sum_univ_two]
  ring

/-- Eight independent fair coins, indexed by (SNP, individual, copy). -/
noncomputable def coins : Measure (Fin 2 × Fin 2 × Fin 2 → Fin 2) := Measure.pi fun _ => coin

instance : IsProbabilityMeasure coins := by
  unfold coins
  infer_instance

theorem iIndepFun_coins :
    iIndepFun (fun k (ω : Fin 2 × Fin 2 × Fin 2 → Fin 2) => ω k) coins :=
  iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id

theorem integral_coins (k : Fin 2 × Fin 2 × Fin 2) (g : Fin 2 → ℝ) :
    ∫ ω, g (ω k) ∂coins = (g 0 + g 1) / 2 := by
  rw [← integral_coin g, ← (measurePreserving_eval (μ := fun _ => coin) k).map_eq,
    integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_countable g).aestronglyMeasurable]
  rfl

/-- The allele indicator of copy `c.2` of individual `c.1` at SNP `s`. -/
noncomputable def coinAllele (s : Fin 2) (c : Fin 2 × Fin 2)
    (ω : Fin 2 × Fin 2 × Fin 2 → Fin 2) : ℝ :=
  ((ω (s, c.1, c.2) : ℕ) : ℝ)

/-- SNP `s`: two unrelated, non-inbred individuals at allele frequency `1/2`. -/
noncomputable def snp (s : Fin 2) : IBDModel coins (Fin 2) where
  p := 1 / 2
  p_pos := by norm_num
  p_lt_one := by norm_num
  allele := coinAllele s
  measurable_allele c :=
    (measurable_of_countable fun b : Fin 2 => ((b : ℕ) : ℝ)).comp
      (measurable_pi_apply (s, c.1, c.2))
  allele_mem c ω := by
    simp only [coinAllele]
    generalize ω (s, c.1, c.2) = b
    fin_cases b <;> simp
  ibd c d := if c = d then 1 else 0
  integral_allele c := by
    simp only [coinAllele]
    rw [integral_coins (s, c.1, c.2) fun b => ((b : ℕ) : ℝ)]
    norm_num
  integral_allele_mul c d := by
    by_cases hcd : c = d
    · subst hcd
      simp only [coinAllele]
      rw [integral_coins (s, c.1, c.2) fun b => ((b : ℕ) : ℝ) * ((b : ℕ) : ℝ)]
      norm_num
    · have hk : (s, c.1, c.2) ≠ (s, d.1, d.2) := fun h => hcd <| by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2
      have hind : (fun ω : Fin 2 × Fin 2 × Fin 2 → Fin 2 => ((ω (s, c.1, c.2) : ℕ) : ℝ)) ⟂ᵢ[coins]
          fun ω => ((ω (s, d.1, d.2) : ℕ) : ℝ) :=
        (iIndepFun_coins.indepFun hk).comp (φ := fun b : Fin 2 => ((b : ℕ) : ℝ))
          (ψ := fun b : Fin 2 => ((b : ℕ) : ℝ)) (measurable_of_countable _)
          (measurable_of_countable _)
      simp only [coinAllele]
      rw [hind.integral_fun_mul_eq_mul_integral
          ((measurable_of_countable fun b : Fin 2 => ((b : ℕ) : ℝ)).comp
            (measurable_pi_apply (s, c.1, c.2))).aestronglyMeasurable
          ((measurable_of_countable fun b : Fin 2 => ((b : ℕ) : ℝ)).comp
            (measurable_pi_apply (s, d.1, d.2))).aestronglyMeasurable,
        integral_coins (s, c.1, c.2) fun b => ((b : ℕ) : ℝ),
        integral_coins (s, d.1, d.2) fun b => ((b : ℕ) : ℝ)]
      norm_num [hcd]

theorem inbreeding_snp (s i : Fin 2) : (snp s).inbreeding i = 0 := by
  simp [IBDModel.inbreeding, snp]

theorem indepFun_genotype (s : Fin 2) : (snp s).genotype 0 ⟂ᵢ[coins] (snp s).genotype 1 := by
  let S : Finset (Fin 2 × Fin 2 × Fin 2) := {(s, 0, 0), (s, 0, 1)}
  let T : Finset (Fin 2 × Fin 2 × Fin 2) := {(s, 1, 0), (s, 1, 1)}
  have hST : Disjoint S T := by simp [S, T]
  have hS : ∀ c : Fin 2, (s, 0, c) ∈ S := fun c => by fin_cases c <;> simp [S]
  have hT : ∀ c : Fin 2, (s, 1, c) ∈ T := fun c => by fin_cases c <;> simp [T]
  exact (iIndepFun_coins.indepFun_finset S T hST fun k => measurable_pi_apply k).comp
    (φ := fun y : S → Fin 2 => ((y ⟨(s, 0, 0), hS 0⟩ : ℕ) : ℝ) + ((y ⟨(s, 0, 1), hS 1⟩ : ℕ) : ℝ))
    (ψ := fun y : T → Fin 2 => ((y ⟨(s, 1, 0), hT 0⟩ : ℕ) : ℝ) + ((y ⟨(s, 1, 1), hT 1⟩ : ℕ) : ℝ))
    (measurable_of_countable _) (measurable_of_countable _)

theorem indepFun_pairs {s t : Fin 2} (hst : s ≠ t) :
    (fun ω => ((snp s).genotype 0 ω, (snp s).genotype 1 ω)) ⟂ᵢ[coins]
      fun ω => ((snp t).genotype 0 ω, (snp t).genotype 1 ω) := by
  let S : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ.filter fun k => k.1 = s
  let T : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ.filter fun k => k.1 = t
  have hST : Disjoint S T := Finset.disjoint_filter.2 fun k _ h1 h2 => hst (h1.symm.trans h2)
  have hS : ∀ i c : Fin 2, (s, i, c) ∈ S := fun i c => by simp [S]
  have hT : ∀ i c : Fin 2, (t, i, c) ∈ T := fun i c => by simp [T]
  exact (iIndepFun_coins.indepFun_finset S T hST fun k => measurable_pi_apply k).comp
    (φ := fun y : S → Fin 2 =>
      (((y ⟨(s, 0, 0), hS 0 0⟩ : ℕ) : ℝ) + ((y ⟨(s, 0, 1), hS 0 1⟩ : ℕ) : ℝ),
        ((y ⟨(s, 1, 0), hS 1 0⟩ : ℕ) : ℝ) + ((y ⟨(s, 1, 1), hS 1 1⟩ : ℕ) : ℝ)))
    (ψ := fun y : T → Fin 2 =>
      (((y ⟨(t, 0, 0), hT 0 0⟩ : ℕ) : ℝ) + ((y ⟨(t, 0, 1), hT 0 1⟩ : ℕ) : ℝ),
        ((y ⟨(t, 1, 0), hT 1 0⟩ : ℕ) : ℝ) + ((y ⟨(t, 1, 1), hT 1 1⟩ : ℕ) : ℝ)))
    (measurable_of_countable _) (measurable_of_countable _)

/-- The standardized genotype matrix of the two individuals at the two SNPs. -/
noncomputable def stdGenotypes (ω : Fin 2 × Fin 2 × Fin 2 → Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i s =>
    ((snp s).genotype i ω - 2 * (snp s).p) / √(2 * (snp s).p * (1 - (snp s).p))

/-- With two independent SNPs, the off-diagonal GRM entry of the two individuals has variance
`1 / 2`, and so does the average of the GCTA diagonal estimators. -/
example : Var[fun ω => grm (stdGenotypes ω) 0 1; coins] = 1 / 2 ∧
    Var[fun ω => (∑ s, (snp s).grmDiag 0 ω) / 2; coins] = 1 / 2 := by
  have h := (relationship_sampling_variance snp stdGenotypes (fun _ _ _ => rfl) (j := 0) (k := 1)
    (fun s => inbreeding_snp s 0) (fun s => inbreeding_snp s 1) indepFun_genotype).2.2
    fun s t hst => indepFun_pairs hst
  simp only [Nat.cast_ofNat] at h
  exact h

/-- At allele frequency `1/2` the naive diagonal has variance
`(1 - 2 * (1/2) * (1/2)) / (2 * (1/2) * (1/2)) = 1`, the variance of the GCTA estimator. -/
example : Var[fun ω => stdGenotypes ω 0 0 ^ 2; coins] = 1 := by
  rw [((relationship_sampling_variance snp stdGenotypes (fun _ _ _ => rfl) (j := 0) (k := 1)
    (fun s => inbreeding_snp s 0) (fun s => inbreeding_snp s 1) indepFun_genotype).1 0).2.1.2]
  norm_num [snp]

end DomainsTest.GRMSamplingVariance
