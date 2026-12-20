/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
import Domains.Biology.Dynamics.ReplicatorStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix

/-!
# Limits of interior replicator orbits

If a pure reply were profitable at the limit, its payoff advantage would eventually stay
above some positive constant. This advantage is the derivative of the log frequency of
the reply. On a sufficiently long interval the mean value theorem would then force the
frequency above one. The argument allows the limit to lie on the boundary of the simplex.
-/

namespace WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open MathlibExt.Biology.Dynamics.Replicator (continuous_mulVec_fitness)

variable {ι : Type*} [Fintype ι]

/-- **Folk theorem (c)** (Hofbauer and Sigmund 2003, §2.3). For every payoff matrix `A`, if a
solution `x` of the replicator equation starts at an interior state (`x 0 ∈ Δ` and `x 0 i > 0`
for all `i`) and converges to `p` as `t → ∞`, then `p` is a Nash equilibrium of `A`.

Source: Hofbauer and Sigmund (2003), §2.3, p. 482. -/
public theorem isNash_of_tendsto {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {p : ι → ℝ}
    (hx : IsReplicatorSolution A x) (hx₀ : x 0 ∈ simplex ι) (hpos : ∀ i, 0 < x 0 i)
    (hlim : Tendsto x atTop (𝓝 p)) : IsNash A p := by
  have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
  have hf := continuous_mulVec_fitness A
  have hmem {t : ℝ} (ht : 0 ≤ t) : x t ∈ simplex ι :=
    hsol.mem_simplex hf hx₀.1 hx₀.2 ht
  have hp : p ∈ simplex ι := by
    have hcoord := tendsto_pi_nhds.mp hlim
    refine ⟨fun i => ge_of_tendsto (hcoord i)
      ((eventually_ge_atTop 0).mono fun t ht => (hmem ht).1 i), ?_⟩
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => hcoord i)
      tendsto_const_nhds ((eventually_ge_atTop 0).mono fun t ht => (hmem ht).2)
  refine isNash_iff_forall_pure_payoff_le.mpr ⟨hp, fun i => ?_⟩
  by_contra! hi
  let gain (y : ι → ℝ) := (A *ᵥ y) i - y ⬝ᵥ A *ᵥ y
  obtain ⟨c, hc, hcp⟩ := exists_between (show 0 < gain p from sub_pos.mpr hi)
  have hgain : Continuous gain :=
    ((continuous_apply i).comp hf).sub (continuous_id.dotProduct hf)
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((hgain.tendsto p |>.comp hlim).eventually (lt_mem_nhds hcp)))
  have ha₀ := (ha a le_rfl).1
  have hlog (t : ℝ) (ht : a ≤ t) :
      HasDerivAt (fun s => Real.log (x s i)) (gain (x t)) t := by
    have hne := (hsol.pos_of_pos hf (hpos i) (ha₀.trans ht)).ne'
    simpa only [replicatorField_apply, mul_div_cancel_left₀ _ hne, gain] using
      (hx i t (ha₀.trans ht)).log hne
  obtain ⟨b, hb⟩ := exists_gt (max a (a + -Real.log (x a i) / c))
  obtain ⟨hab, hlong⟩ := max_lt_iff.mp hb
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => Real.log (x s i))
    (fun s => gain (x s)) hab (fun s hs => (hlog s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => hlog s hs.1.le)
  have hgrowth := (lt_div_iff₀ (sub_pos.mpr hab)).mp (lt_of_lt_of_eq (ha t ht.1.le).2 hslope)
  have htime := (div_lt_iff₀ hc).mp (lt_sub_iff_add_lt'.mpr hlong)
  have hxb := hmem (ha₀.trans hab.le)
  have hle : x b i ≤ 1 := (Finset.single_le_sum (f := x b) (fun j _ => hxb.1 j)
    (Finset.mem_univ i)).trans_eq hxb.2
  linarith only [hgrowth, htime, Real.log_nonpos (hxb.1 i) hle]

end WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted
