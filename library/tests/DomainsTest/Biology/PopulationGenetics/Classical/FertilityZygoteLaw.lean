/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.Dioecy
import Domains.Biology.PopulationGenetics.Classical.FertilityZygoteLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the fertility-weighted zygote law -/

open scoped NNReal
open Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot (freqSimplex)
open Domains.Biology.PopulationGenetics.FertilitySelection
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit transmit_apply)
open MathlibExt.Biology.PopulationGenetics.Classical.Dioecy (bind_map_prodMk_apply)

-- A parent with genotype `h` transmits `A` with probability `q h`, and the two gametes are
-- independent.
private noncomputable def q : Fin 3 → ℝ := ![1, 1 / 2, 0]

private theorem transmit_alleles (h : Fin 3) (a : Bool) :
    (transmit (zygoteLaw.alleles h) a).toReal = cond a (q h) (1 - q h) := by
  fin_cases h <;> cases a <;>
    norm_num [zygoteLaw.alleles, q, transmit_apply, ENNReal.inv_two_add_inv_two]

private theorem cross_apply (i j : Fin 3) :
    (fun g => (zygoteLaw.cross i j g).toReal) =
      ![q i * q j, q i * (1 - q j) + (1 - q i) * q j, (1 - q i) * (1 - q j)] := by
  have h (g : Fin 3) : (zygoteLaw.cross i j g).toReal = ∑ p : Bool × Bool,
      if g = zygoteLaw.genotype p then cond p.1 (q j) (1 - q j) * cond p.2 (q i) (1 - q i)
      else 0 := by
    rw [zygoteLaw.cross, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun p _ => by
      split_ifs
      exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [← Prod.mk.eta (p := p), bind_map_prodMk_apply, ENNReal.toReal_mul, transmit_alleles,
        transmit_alleles]
    · simp
  funext g
  rw [h]
  fin_cases g <;> simp [Fintype.sum_prod_type, zygoteLaw.genotype] <;> ring

-- Adults of both sexes in Hardy–Weinberg proportions, where only the matings between opposite
-- homozygotes are fertile: every zygote is a heterozygote.
private noncomputable def x : freqSimplex 3 :=
  ⟨![1 / 4, 1 / 2, 1 / 4], fun i => by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_succ]⟩

private def f : Fin 3 → Fin 3 → ℝ≥0 := ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]]

example (hf : 0 < ∑ i, ∑ j, x.1 i * x.1 j * f i j) : (zygoteLaw x x f hf).1 = ![0, 1, 0] := by
  funext g
  have h (i j : Fin 3) := congrFun (cross_apply i j) g
  simp only [zygoteLaw, h]
  fin_cases g <;> norm_num [Fin.sum_univ_succ, x, f, q]

-- The two sexes may differ: `AA` males and `Aa` females with constant fertility.
example (c : ℝ≥0) (u v : freqSimplex 3) (hu : u.1 = ![1, 0, 0]) (hv : v.1 = ![0, 1, 0])
    (hf : 0 < ∑ i, ∑ j, u.1 i * v.1 j * (fun _ _ => c : Fin 3 → Fin 3 → ℝ≥0) i j) :
    (zygoteLaw u v (fun _ _ => c) hf).1 = ![1 / 2, 1 / 2, 0] := by
  have hc : (c : ℝ) ≠ 0 := by
    rintro h
    simp [h] at hf
  funext g
  have h (i j : Fin 3) := congrFun (cross_apply i j) g
  simp only [zygoteLaw, h, hu, hv]
  fin_cases g <;> simp [Fin.sum_univ_succ, q, hc]
  norm_num
