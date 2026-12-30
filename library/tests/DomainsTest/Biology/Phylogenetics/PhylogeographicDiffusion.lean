/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GTRTwoStateSampling
import Domains.Biology.Phylogenetics.PhylogeographicDiffusion

/-!
# Tests for discrete-trait phylogeographic diffusion

* A tree with two tips: its tip labels, and a negative branch length that `NonnegativeLengths`
  rejects. A tree with three tips: each branch has a driver of its own.
* Two locations with frequencies `(1/3, 2/3)` and exchangeability `9/4`, on the tree with two
  branches of length `t`. The tips are in the two different locations with probability
  `2/9 * (1 - exp (-(9/2 * (μ * t))))`, which is `0` at `t = 0`. The stationary mean number of
  jumps in time `3` is `3 * μ`. The unnormalized posterior contains each prior density once.
* The zero generator, whose rate graph is not connected: its transition function does not converge
  to the frequencies.
-/

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Cslib.Bioinformatics.Phylogenetics Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open MathlibExt.Biology.Phylogenetics.GTRTwoStateSampling
open MathlibExt.Biology.Phylogenetics.SubstitutionModels
open WantedExt.Biology.PhylogeographicDiffusionWanted
open scoped NNReal

namespace DomainsTest.Biology.Phylogenetics.PhylogeographicDiffusion

/-- The tree with tips `0` and `1` on branches of lengths `t` and `u`. -/
def cherry (t u : ℝ) : BranchLengthTree (Fin 2) := .node t (.leaf 0) u (.leaf 1)

example (t u : ℝ) : tipLabels (cherry t u) = [0, 1] := rfl

example : NonnegativeLengths (cherry 0 2) := ⟨le_rfl, trivial, zero_le_two, trivial⟩

example : ¬ NonnegativeLengths (cherry (-1) 2) := fun h => absurd h.1 (by norm_num)

/-- In a tree with three tips, the four branches use the different drivers `1`, `2`, `3` and `4`. -/
example (Q : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 3 → Fin 2) (a : Fin 2)
    (ω : ℕ → ℕ → (Fin 2 → Fin 2) × ℝ) (t u v w : ℝ) :
    tipsMatch Q Y (.node t (.node v (.leaf 0) w (.leaf 1)) u (.leaf 2)) a ω 0 ↔
      (ctmcPath Q (ctmcPath Q a (ω 1) t.toNNReal) (ω 3) v.toNNReal = Y 0 ∧
        ctmcPath Q (ctmcPath Q a (ω 1) t.toNNReal) (ω 4) w.toNNReal = Y 1) ∧
          ctmcPath Q a (ω 2) u.toNNReal = Y 2 :=
  Iff.rfl

/-- The frequencies of the two locations. -/
noncomputable def freq : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- The exchangeability for which the stationary jump rate of `gtrRate freq exch` is `1`. -/
noncomputable def exch : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 9 / 4

theorem freq_pos (a : Fin 2) : 0 < freq a := by fin_cases a <;> norm_num [freq]

theorem sum_freq : ∑ a, freq a = 1 := by norm_num [freq, Fin.sum_univ_two]

theorem sum_freq_mul : ∑ a, freq a * ∑ b ∈ Finset.univ.erase a, exch a b * freq b = 1 := by
  norm_num [freq, exch, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

/-- Felsenstein's likelihood of two different tips, from the closed form of the two-state
transition function. -/
theorem likelihood_cherry (μ t : ℝ) :
    likelihood (fun l => Pi.single ((![0, 1] : Fin 2 → Fin 2) l) 1)
      ((cherry t t).toTree (μ • gtrRate freq exch)) freq =
        2 / 9 * (1 - Real.exp (-(9 / 2 * (μ * t)))) := by
  have h : Real.exp (-(9 / 2 * (μ * t))) = Real.exp (-(9 / 4 * (μ * t))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [likelihood_eq_sum_prune, h]
  simp only [cherry, BranchLengthTree.toTree, prune, Fin.sum_univ_two, ctmcTransition_smul,
    ctmcTransition_gtrRate_two sum_freq (s := exch) fun _ _ => rfl]
  simp [exch, freq]
  ring

/-- The theorem for the two locations above, with one alignment column over two letters. -/
theorem model (μ t : ℝ) (hμ : 0 < μ) (ht : 0 ≤ t) :
    ∃ (hQ : IsRateMatrix (μ • gtrRate freq exch)) (hSeq : IsRateMatrix (gtrRate freq exch))
      (ρ ρseq : PMF (Fin 2)),
      (∀ a, ρ a = ENNReal.ofReal (freq a)) ∧ (∀ a, ρseq a = ENNReal.ofReal (freq a)) ∧
      (treeInputLaw hQ ρ).real (observedTips (μ • gtrRate freq exch) (cherry t t) ![0, 1]) =
        2 / 9 * (1 - Real.exp (-(9 / 2 * (μ * t)))) ∧
      ∑ a, freq a * ∫ ω, (jumpCount (μ • gtrRate freq exch) a ω 3 : ℝ) ∂ctmcInputMeasure hQ =
        3 * μ ∧
      posteriorWeight hQ hSeq ρ ρseq (cherry t t) (fun _ : Fin 1 => ![0, 1]) ![0, 1] 2 3 5 7 =
        210 * (2 / 9 * (1 - Real.exp (-(9 / 2 * t)))) *
          (2 / 9 * (1 - Real.exp (-(9 / 2 * (μ * t))))) := by
  have hSeq : IsRateMatrix (gtrRate freq exch) :=
    isRateMatrix_gtrRate (fun a => (freq_pos a).le) fun _ _ _ => by norm_num [exch]
  obtain ⟨hQ, ρ, ρseq, hρ, hρseq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hjump, -, -, -, -,
    hgeo, -, hpost, -⟩ :=
    phylogeographicDiffusion 2 2 2 1 le_rfl one_le_two one_le_two μ hμ freq exch freq_pos sum_freq
      (fun _ _ => rfl) (fun _ _ _ => by norm_num [exch]) sum_freq_mul (gtrRate freq exch) hSeq freq
      (fun a => (freq_pos a).le) sum_freq (cherry t t) ⟨ht, trivial, ht, trivial⟩ (by rfl) ![0, 1]
      (fun _ => ![0, 1]) Unit () (fun _ _ => 2) (fun _ => 3) (fun _ => 5) (fun _ => 7)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hone := likelihood_cherry 1 t
  rw [one_smul, one_mul] at hone
  refine ⟨hQ, hSeq, ρ, ρseq, hρ, hρseq, hgeo.trans (likelihood_cherry μ t), ?_, hpost.trans ?_⟩
  · rw [(hjump 3).2, mul_comm, NNReal.coe_ofNat]
  · rw [Fin.prod_univ_one, likelihood_cherry, hone]
    ring

/-- Two tips on branches of length zero are never in different locations. -/
example : ∃ (hQ : IsRateMatrix ((1 : ℝ) • gtrRate freq exch)) (ρ : PMF (Fin 2)),
    (∀ a, ρ a = ENNReal.ofReal (freq a)) ∧
      (treeInputLaw hQ ρ).real (observedTips ((1 : ℝ) • gtrRate freq exch) (cherry 0 0) ![0, 1]) =
        0 := by
  obtain ⟨hQ, -, ρ, -, hρ, -, h, -⟩ := model 1 0 one_pos le_rfl
  exact ⟨hQ, ρ, hρ, by rw [h]; simp⟩

example : ¬ (rateGraph (0 : Matrix (Fin 2) (Fin 2) ℝ)).Connected := by
  intro h
  obtain ⟨b, hb⟩ := h.preconnected.exists_adj_of_nontrivial 0
  simp [rateGraph] at hb

example : ¬ ∀ a b, Tendsto (fun t : ℝ => ctmcTransition (0 : Matrix (Fin 2) (Fin 2) ℝ) t a b)
    atTop (𝓝 (freq b)) := by
  intro h
  have h1 : ∀ t : ℝ, ctmcTransition (0 : Matrix (Fin 2) (Fin 2) ℝ) t 0 0 = 1 := fun t => by
    simp [ctmcTransition]
  have h0 := h 0 0
  simp only [h1, tendsto_const_nhds_iff] at h0
  norm_num [freq] at h0

end DomainsTest.Biology.Phylogenetics.PhylogeographicDiffusion
