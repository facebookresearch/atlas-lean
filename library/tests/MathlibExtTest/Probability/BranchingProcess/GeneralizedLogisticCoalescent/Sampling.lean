/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Sampling
import MathlibExt.Probability.Process.PoissonProcess

open ProbabilityTheory.SizeDependentBranching

example (m : ℕ) : treeWeight (r := 0) (m := m) (fun _ ↦ {[]}) (fun _ ↦ ⊤) (fun _ ↦ 1) = 1 := by
  classical
  simp [treeWeight, treeEvent, ancestralPartition_root]

example (Z : Finset (List ℕ)) :
    iidTreeProb (r := 0) (m := 2) (fun _ ↦ {[]}) (fun _ ↦ ⊤) Z =
      treeWeight (r := 0) (m := 2) (fun _ ↦ {[]}) (fun _ ↦ ⊤) (fun v ↦ frequency v Z) := by
  have h (A : Finset (List ℕ)) : HasAncestors {[]} A := by
    intro v _
    exact ⟨[], ⟨Finset.mem_singleton_self _, List.nil_prefix⟩, fun u hu ↦
      Finset.mem_singleton.mp hu.1⟩
  exact iidTreeProb_eq_treeWeight _ _ (fun _ ↦ h _) (fun _ ↦ h _)

open Filter MeasureTheory ProbabilityTheory Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal

-- No observation after the founding population. A single sampled individual always gives top.
example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) :
    Tendsto (fun κ ↦ ∫ ω, sampleTreeProb (r := 0) (m := 1) (population (Λ κ) ω) (T κ ω)
      (fun _ ↦ 0) (fun _ ↦ ⊤) ∂(stepLaw (Λ κ))[|{ω | 1 ≤ size (Λ κ) ω (T κ ω)}])
      atTop (𝓝 1) := by
  apply Sampling.tendsto_of_intrinsic _ _ h monotone_const (U := fun n ↦ (n : ℝ≥0) + 1)
    (fun n ↦ by positivity)
  · apply NNReal.tendsto_coe_atTop.mp
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right one_pos.le)
      tendsto_natCast_atTop_atTop
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    let L := fun _ : ℕ ↦ ρ
    have he : ∀ᵐ ω ∂stepLaw L, iidTreeProb (r := 0) (m := 1)
        (population L ω ∘ fun _ ↦ 0) (fun _ ↦ ⊤) (population L ω (n + 1)) = 1 := by
      filter_upwards [h.intrinsic_nonexplosion {[]},
        PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L),
        h.ae_nonempty_intrinsic, ae_strictMono_jumpTime L {[]}] with ω ht hp hn hm
      have h₀ : population L ω 0 = {[]} := by
        have hzero : JumpHold.jumpTime (holdRate L) {[]} ω 0 = 0 := by simp [JumpHold.jumpTime]
        exact JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le)
          hzero.le (hzero.symm.trans_lt (hm (Nat.zero_lt_one)))
      obtain ⟨i, _, hi, hj⟩ := ht.exists_le_lt_succ (a := 0) (x := ((n : ℝ≥0) + 1 : ℝ≥0))
        (by simp [JumpHold.jumpTime]; positivity)
      have hs : (population L ω (n + 1)).Nonempty := by
        rw [population, JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le) hi hj]
        exact hn i
      have hn' := hs.card_pos.ne'
      classical
      simp [iidTreeProb, treeEvent, h₀, ancestralPartition_root,
        Nat.card_eq_fintype_card, hn']
    simpa using (integral_congr_ae he).symm
