/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StochasticImmunotherapy
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Domains.Biology.Epidemiology.StochasticSIRKurtz
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost-sure large-population limit of the immunotherapy model

`ae_tendstoUniformlyOn` proves almost-sure uniform convergence on bounded time intervals.
A summable estimate at dyadic scales controls each shared Poisson clock at every scale.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.StochasticImmunotherapyWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open Domains.Biology.CancerGenomics.StochasticImmunotherapy
open MathlibExt.Biology.Dynamics

section Helpers

open StochasticCRNLLN StochasticCRNNonExplosion ComplexBalanced Real
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem clock_bound {Y : ℝ≥0 → Ω → ℕ} (hY : IsPoissonProcess Y 1 μ)
    (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂μ, ∀ᶠ K : ℕ in atTop, ∀ a ∈ Icc 0 B,
      |(Y (toNNReal (K * a)) ω : ℝ) / K - a| ≤ η := by
  obtain ⟨C, hC⟩ :=
    MathlibExt.Biology.Epidemiology.StochasticSIR.exists_measure_poissonClock_le
      (μ := μ) (2 * B) hη
  let bad (n : ℕ) := {ω | ∃ a ∈ Icc 0 (2 * B),
    η < |(Y (toNNReal (↑(2 ^ n : ℕ) * a)) ω : ℝ) / ↑(2 ^ n : ℕ) - a|}
  have hs : Summable (fun n : ℕ => C / ↑(2 ^ n : ℕ)) := by
    simpa [div_eq_mul_inv] using
      (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left C
  have hf : (∑' n, μ (bad n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
      (tsum_le_tsum fun n => hC Y hY (2 ^ n) (by positivity))
  filter_upwards [ae_eventually_notMem hf] with ω hω
  obtain ⟨m, hm⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (2 ^ m), eventually_gt_atTop 0] with K hKm hK a ha
  -- At scale D ≤ K < 2D the same clock reading occurs at argument K a / D.
  let n := Nat.log 2 K
  let D : ℕ := 2 ^ n
  have hD : (0 : ℝ) < D := by positivity
  have hKr : (0 : ℝ) < K := by positivity
  have hlo : (D : ℝ) ≤ K := by exact_mod_cast Nat.pow_log_le_self 2 hK.ne'
  have hhi : (K : ℝ) ≤ 2 * D := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
    rw [pow_succ'] at h
    exact_mod_cast h.le
  have ha' : K * a / D ∈ Icc (0 : ℝ) (2 * B) := by
    refine ⟨div_nonneg (mul_nonneg hKr.le ha.1) hD.le, (div_le_iff₀ hD).2 ?_⟩
    calc
      _ ≤ 2 * D * B := mul_le_mul hhi ha.2 ha.1 (by positivity)
      _ = _ := by ring
  have hb : |(Y (toNNReal (D * (K * a / D))) ω : ℝ) / D - K * a / D| ≤ η :=
    le_of_not_gt fun h => hm n (Nat.le_log_of_pow_le (by decide) hKm) ⟨_, ha', h⟩
  rw [mul_div_cancel₀ _ hD.ne', ← sub_div, abs_div, abs_of_pos hD] at hb
  have hdiv (z : ℝ) : z / K - a = (z - K * a) / K := by
    rw [sub_div, mul_div_cancel_left₀ _ hKr.ne']
  rw [hdiv, abs_div, abs_of_pos hKr]
  exact (div_le_iff₀ hKr).2 (((div_le_iff₀ hD).1 hb).trans
    (mul_le_mul_of_nonneg_left hlo hη.le))

variable {S ρ : Type*} [Fintype S] [Fintype ρ] {G : ReactionNetwork S ρ}
  {C : ℕ → StochasticCRN S ρ} {β : ρ → (S → ℝ) → ℝ} {Y : ρ → ℝ≥0 → Ω → ℕ}
  {X : ℕ → Ω → ℝ → S → ℕ} {x : ℝ → S → ℝ}

private theorem uniform_limit (hnet : ∀ N, (C N).network = G)
    (hβ : ∀ r, LocallyLipschitz (β r))
    (hprop : ∀ N, 0 < N → ∀ r (z : S → ℕ), (C N).propensity r z = N * β r (scaled N z))
    (hY : ∀ r, IsPoissonProcess (Y r) 1 μ)
    (hchain : ∀ N, ∀ᵐ ω ∂μ, IsChainPath (C N) (fun r u => Y r u ω) (X N ω))
    (hode : IsSolution G β x)
    (hinit : ∀ᵐ ω ∂μ, Tendsto (fun N => scaled N (X N ω 0)) atTop (𝓝 (x 0)))
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun N t => scaled N (X N ω t)) x atTop (Icc 0 T) := by
  have hxc : ContinuousOn x (Icc 0 T) := hode.continuousOn.mono fun _ ht => ht.1
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  let ball := Metric.closedBall (0 : S → ℝ) (R + 1)
  have hxball (s) (hs : s ∈ Icc 0 T) : x s ∈ ball :=
    mem_closedBall_zero_iff.2 ((hR s hs).trans (le_add_of_nonneg_right one_pos.le))
  have hc : IsCompact ball := isCompact_closedBall _ _
  choose k hk using fun r =>
    (hβ r).locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  choose b hb using fun r => hc.exists_bound_of_continuousOn (hβ r).continuous.continuousOn
  let L := ∑ r, (k r : ℝ)
  let B := ∑ r, |b r|
  have hL : 0 ≤ L := Finset.sum_nonneg fun r _ => (k r).2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have tube (s) (hs : s ∈ Icc 0 T) (u : S → ℝ) (hu : l1Norm (u - x s) < 1) :
      u ∈ ball := by
    apply mem_closedBall_zero_iff.2
    calc
      ‖u‖ = ‖x s + (u - x s)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ R + 1 := add_le_add (hR s hs) ((norm_le_l1Norm _).trans hu.le)
  let Z := stoichNorm G
  have hZ : 0 ≤ Z := stoichNorm_nonneg G
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have clocks := ae_all_iff.2 fun n => ae_all_iff.2 fun r =>
    clock_bound (hY r) ((B + 1) * T) (hu n)
  filter_upwards [clocks, ae_all_iff.2 hchain, hinit] with ω hclock hpath hi
  have hd : Tendsto (fun N => deviation N (X N ω) x 0) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset S) fun i _ =>
      ((tendsto_pi_nhds.1 hi i).sub_const (x 0 i)).abs
    simpa [deviation, l1Norm] using h
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min one_pos hε
  have hsmall : Tendsto (fun n => (u n + Z * (u n + 0 * T)) * exp (L * Z * T) +
      2 * u n * Z) atTop (𝓝 0) := by
    simpa using ((hlim.add (hlim.const_mul Z)).mul_const (exp (L * Z * T))).add
      ((hlim.const_mul 2).mul_const Z)
  obtain ⟨n, hn⟩ := (hsmall.eventually (gt_mem_nhds hδ)).exists
  have hη := hu n
  filter_upwards [eventually_gt_atTop 0, hd.eventually (gt_mem_nhds hη),
    eventually_all.2 (hclock n)] with N hN hinitN hcl t ht
  have heq (r) (z) : (C N).propensity r z / N = β r (scaled N z) := by
    rw [hprop N hN, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN.ne')]
  have hodeN : IsSolution (C N).network β x := by rw [hnet]; exact hode
  have hs : (deviation N (X N ω) x 0 + stoichNorm (C N).network * (u n + 0 * T)) *
      exp (L * stoichNorm (C N).network * T) + 2 * u n * stoichNorm (C N).network < δ := by
    rw [hnet]
    exact lt_trans (add_lt_add_left (mul_lt_mul_of_pos_right
      (add_lt_add_left hinitN _) (exp_pos _)) _) hn
  have hbound := (hpath N).deviation_le hN hodeN hT hL hη.le (le_refl 0) hB
    (fun r => (hβ r).continuous.comp_continuousOn hxc) (by
      intro r s hs z hz
      rw [heq, zero_add]
      have h := (hk r).dist_le_mul _ (tube s hs _ (hz.trans_le (min_le_left _ _)))
        _ (hxball s hs)
      rw [Real.dist_eq, dist_eq_norm] at h
      have hl : (k r : ℝ) ≤ L := Finset.single_le_sum (f := fun i => (k i : ℝ))
        (fun i _ => (k i).2) (Finset.mem_univ r)
      exact h.trans (mul_le_mul hl (norm_le_l1Norm _) (norm_nonneg _) hL)) (by
      intro r s hs z hz
      rw [heq]
      have h := hb r _ (tube s hs _ (hz.trans_le (min_le_left _ _)))
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ r))))) hcl hs t ht
  rw [hnet] at hbound hs
  have ht' := exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL hZ))
  have ha : 0 ≤ deviation N (X N ω) x 0 + Z * (u n + 0 * T) :=
    add_nonneg (deviation_nonneg _ _ _ _) (mul_nonneg hZ (by simpa using hη.le))
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt ((norm_le_l1Norm _).trans (hbound.trans
    ((mul_le_mul_of_nonneg_left ht' ha).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) hη.le) hZ))))) (hs.trans_le (min_le_right _ _))

end Helpers

/-- **Almost-sure large-population limit of the immunotherapy model.** Let `M` be the parameters
of the model on finite genotype, phenotype, T-cell and cytokine types and `Pr` a probability
measure. For every event `r` let `Y r` be a Poisson process of rate `1` under `Pr`, the same for
every scale `K`, and for every scale `K` let almost every sample path `X K ω` of the counts solve
the random time-change equations of the model at scale `K` driven by the paths of the `Y r`
(`StochasticCRNLLN.IsChainPath (M.chain K)`). Suppose that almost surely the rescaled initial
counts `X K ω 0 / K` converge to `v₀` as `K → ∞`, and let `x` be a solution of the system of
Proposition 1 (`Params.IsSolution`) with `x 0 = v₀`. Then for every `T > 0`, almost surely the
rescaled counts `X K ω t / K` converge to `x t` uniformly in `t ∈ [0, T]` as `K → ∞`.

Source: M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier,
*A stochastic model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169,
Section 2.3, Proposition 1 (numbering of the preprint arXiv:1505.00452v3); the source derives it
from S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
(1986), ch. 11, Theorem 2.1 (not read; unverified). -/
public theorem ae_tendstoUniformlyOn {G P Z W : Type*} [Fintype G] [Fintype P]
    [Fintype Z] [Fintype W] [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (M : Params G P Z W) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Y : Event G P Z W → ℝ≥0 → Ω → ℕ}
    {X : ℕ → Ω → ℝ → Trait G P Z W → ℕ} {v₀ : Trait G P Z W → ℝ} {x : ℝ → Trait G P Z W → ℝ}
    (hY : ∀ r, IsPoissonProcess (Y r) 1 Pr)
    (hchain : ∀ K, ∀ᵐ ω ∂Pr,
      StochasticCRNLLN.IsChainPath (M.chain K) (fun r u => Y r u ω) (X K ω))
    (hinit : ∀ᵐ ω ∂Pr, Tendsto (fun K => StochasticCRNLLN.scaled K (X K ω 0)) atTop (𝓝 v₀))
    (hx : M.IsSolution x) (hx0 : x 0 = v₀) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂Pr,
      TendstoUniformlyOn (fun K t => StochasticCRNLLN.scaled K (X K ω t)) x atTop (Icc 0 T)
    := by
  subst v₀
  exact uniform_limit (C := M.chain) (β := M.rate) (fun _ => rfl) M.locallyLipschitz_rate
    (fun _ _ _ _ => rfl) hY hchain hx.toCRN hinit hT.le

end WantedExt.Biology.CancerGenomics.StochasticImmunotherapyWanted
