/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.CanningsKingman
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import MathlibExt.Probability.Process.IteratedRandomMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Order.Hom.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Cadlag

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Probability.ConvexDistanceFinite
import MathlibExt.Probability.Statistics.GoodnessOfFit.Pearson

/-!
# Kingman limit of the neutral serial-transfer Cannings model

Fix $r>0$ and $\gamma>1$: on independent days the $N$ founders produce independent geometric
family sizes of mean $\gamma$, and exactly $N$ individuals are sampled uniformly without
replacement for the next day. With $s=2(1-1/\gamma)$, every fixed sample's genealogy on the
$N/s$ time scale converges to Kingman in J1 on $[0,T]$ for $T>0$ and in finite-dimensional
distributions at nonnegative, nondecreasing times; $N c_N\to s$ and $N_e s/N\to 1$.

## References

* [A. González Casanova, N. Kurt, A. Wakolbinger and L. Yuan, *An individual-based model for the
  Lenski experiment, and the deceleration of the relative fitness* (Theorem 2.5 and Appendix A,
  preprint numbering)][gonzalezCasanovaKurtWakolbingerYuan2016].
-/

@[expose] public section

namespace WantedExt.Biology.SerialTransferKingmanWanted

open Filter Topology
open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.CanningsKingman
open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings
open scoped ENNReal

/-- The deterministic intraday stopping time `σ = log γ / r`: the time at which a Yule process
with reproduction rate `r`, started from `N` founders, reaches expected size `γ * N`. It does
not depend on `N`. At this time each founder's family size is geometric with parameter
`exp (-r * σ)` (Lemma A.3 of González Casanova, Kurt, Wakolbinger and Yuan 2016, arXiv:1505.01751
numbering), and `exp (-r * σ) = 1 / γ`. -/
noncomputable def serialTransferStop (r γ : ℝ) : ℝ := Real.log γ / r

/-- The one-day family-size mass of a single founder: `p * (1 - p) ^ (k - 1)` for `k ≥ 1`
(and `0` at `0`), where `p = exp (-r * σ)` is the Yule parameter at the stopping time. This is
the geometric law with mean `γ` of Lemma A.3 of González Casanova, Kurt, Wakolbinger and Yuan
2016 (arXiv:1505.01751 numbering) under its stopping rule 2. The
source's end-of-day size is the sum of `N` independent copies, hence negative binomial with
parameters `N` and `1 / γ`. -/
noncomputable def yuleFamilyMass (r γ : ℝ) (k : ℕ) : ℝ :=
  let p := Real.exp (-r * serialTransferStop r γ)
  if k = 0 then 0 else p * (1 - p) ^ (k - 1)

/-- The multivariate-hypergeometric mass of drawing the offspring-count vector `ν` when sampling
`N` founders uniformly without replacement from family sizes `K₀`: the product of the binomial
terms `C(K₀ i, ν i)` over the total `(∑ i, K₀ i).choose N` when `∑ i, ν i = N`, else `0`. Real
division is totalized at `(∑ i, K₀ i).choose N = 0` (in particular when the total is below `N`,
where sampling is impossible); such family sizes carry zero mixture weight since some founder
has size `0`. -/
noncomputable def sampleCountMass {N : ℕ} (K₀ ν : Fin N → ℕ) : ℝ :=
  if ∑ i, ν i = N then (∏ i, ((K₀ i).choose (ν i) : ℝ)) / ((∑ i, K₀ i).choose N : ℝ)
  else 0

/-- The mass of the offspring-count vector `ν` under a Cannings one-day law: the total real mass
of the parent maps `f` whose offspring numbers `(offspring f i)ᵢ` equal `ν`. -/
noncomputable def offspringLawMass {N : ℕ} (M : CanningsModel N) (ν : Fin N → ℕ) : ℝ :=
  ∑ f, (M.law f).toReal * (if (fun i => CanningsModel.offspring f i) = ν then 1 else 0)

/-- The coalescent time-scale constant `2 * (1 - 1 / γ)` of the serial-transfer model: the
denominator of the rescaled observation generations `⌊N * t / (2 * (1 - 1 / γ))⌋`. Positive
for `γ > 1`. In González Casanova, Kurt, Wakolbinger and Yuan 2016 (proof of Theorem 2.5,
arXiv:1505.01751 numbering) `N * c_{γ,N} → 2 * (1 - 1 / γ)`; this is the
third conclusion of `tendsto_serialTransfer_kingman`, not proved here. -/
noncomputable def serialTransferScale (γ : ℝ) : ℝ := 2 * (1 - 1 / γ)

/-- The coalescent effective population size `N_e = 1 / c_N` of a Cannings one-day law, in
generations (days in the serial-transfer model). Real division is totalized at `c_N = 0`. -/
noncomputable def coalEffectiveSize {N : ℕ} (M : CanningsModel N) : ℝ :=
  1 / M.pairCoalescence

/-- Discrete 0-1 extended distance on sample partitions: distinct partitions are at distance
`1`. It induces the discrete topology, matching the discrete σ-algebra on
`SamplePartition n`. -/
noncomputable instance instPseudoEMetricSpaceSamplePartition (n : ℕ) :
    PseudoEMetricSpace (SamplePartition n) where
  edist x y := if x = y then 0 else 1
  edist_self x := by
    show (if x = x then (0 : ℝ≥0∞) else 1) = 0
    exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  edist_comm x y := by
    by_cases h : x = y
    · subst h
      rfl
    · show (if x = y then (0 : ℝ≥0∞) else 1) = if y = x then 0 else 1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
  edist_triangle x y z := by
    show (if x = z then (0 : ℝ≥0∞) else 1) ≤
      (if x = y then 0 else 1) + (if y = z then 0 else 1)
    by_cases hxz : x = z
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxz)]
      exact zero_le
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxz)]
      by_cases hxy : x = y
      · have hyz : y ≠ z := fun h => hxz (hxy.trans h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hyz)]
        exact le_add_self
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
        exact le_self_add

/-- Skorokhod J1 extended distance between partition-valued paths on `[0, T]`: the infimum
over increasing bijections `φ` of `[0, T]` of
`max (sup_t edist (φ t) t) (sup_t edist (f t) (g (φ t)))`, with the discrete 0-1 distance on
partitions. Same formula as the real J1 distance of
`MathlibExt.Probability.Martingale.FunctionalCLT`, for finite-state paths. -/
noncomputable def skorokhodPartitionEDist {n : ℕ} {T : ℝ}
    (f g : Set.Icc (0 : ℝ) T → SamplePartition n) : ℝ≥0∞ :=
  ⨅ φ : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T,
    max (⨆ t, edist (φ t) t) (⨆ t, edist (f t) (g (φ t)))

/-- The J1 distance from a partition path to itself is `0`. -/
theorem skorokhodPartitionEDist_self {n : ℕ} {T : ℝ}
    (f : Set.Icc (0 : ℝ) T → SamplePartition n) :
    skorokhodPartitionEDist f f = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le (OrderIso.refl _) ?_
  simp

/-- The J1 distance on partition paths is symmetric. -/
theorem skorokhodPartitionEDist_comm {n : ℕ} {T : ℝ}
    (f g : Set.Icc (0 : ℝ) T → SamplePartition n) :
    skorokhodPartitionEDist f g = skorokhodPartitionEDist g f := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ψ => iInf_le_of_le ψ.symm ?_
    refine max_le_max (iSup_le fun t => ?_) (iSup_le fun t => ?_)
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]
  · refine le_iInf fun ψ => iInf_le_of_le ψ.symm ?_
    refine max_le_max (iSup_le fun t => ?_) (iSup_le fun t => ?_)
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]

/-- Triangle inequality for the J1 distance on partition paths. -/
theorem skorokhodPartitionEDist_triangle {n : ℕ} {T : ℝ}
    (f g h : Set.Icc (0 : ℝ) T → SamplePartition n) :
    skorokhodPartitionEDist f h ≤
      skorokhodPartitionEDist f g + skorokhodPartitionEDist g h := by
  refine ENNReal.le_iInf_add_iInf fun φ₁ φ₂ => iInf_le_of_le (φ₁.trans φ₂) ?_
  refine max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · calc edist ((φ₁.trans φ₂) t) t
        ≤ edist (φ₂ (φ₁ t)) (φ₁ t) + edist (φ₁ t) t := edist_triangle _ _ _
      _ ≤ (⨆ s, edist (φ₁ s) s) + ⨆ s, edist (φ₂ s) s := by
          exact add_le_add (le_iSup (fun s => edist (φ₂ s) s) (φ₁ t))
            (le_iSup (fun s => edist (φ₁ s) s) t) |>.trans_eq (add_comm _ _)
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc edist (f t) (h ((φ₁.trans φ₂) t))
        ≤ edist (f t) (g (φ₁ t)) + edist (g (φ₁ t)) (h (φ₂ (φ₁ t))) :=
          edist_triangle _ _ _
      _ ≤ (⨆ s, edist (f s) (g (φ₁ s))) + ⨆ s, edist (g s) (h (φ₂ s)) :=
          add_le_add (le_iSup (fun s => edist (f s) (g (φ₁ s))) t)
            (le_iSup (fun s => edist (g s) (h (φ₂ s))) (φ₁ t))
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Skorokhod space of partition-valued càdlàg paths on `[0, T]`: functions
`Set.Icc 0 T → SamplePartition n` that are right-continuous with left limits
(Mathlib's `IsCadlag`, for the discrete topology on partitions), with the J1 extended
pseudo-metric and its Borel σ-algebra. -/
def SkorokhodPartitionSpace (n : ℕ) (T : ℝ) : Type :=
  {f : Set.Icc (0 : ℝ) T → SamplePartition n // IsCadlag f}

namespace SkorokhodPartitionSpace

instance coeFun {n : ℕ} {T : ℝ} :
    CoeFun (SkorokhodPartitionSpace n T)
      (fun _ => Set.Icc (0 : ℝ) T → SamplePartition n) :=
  ⟨fun f => f.1⟩

noncomputable instance pseudoEMetricSpace {n : ℕ} {T : ℝ} :
    PseudoEMetricSpace (SkorokhodPartitionSpace n T) where
  edist f g := skorokhodPartitionEDist f.1 g.1
  edist_self f := skorokhodPartitionEDist_self f.1
  edist_comm f g := skorokhodPartitionEDist_comm f.1 g.1
  edist_triangle f g h := skorokhodPartitionEDist_triangle f.1 g.1 h.1

noncomputable instance measurableSpace {n : ℕ} {T : ℝ} :
    MeasurableSpace (SkorokhodPartitionSpace n T) :=
  borel _

instance borelSpace {n : ℕ} {T : ℝ} : BorelSpace (SkorokhodPartitionSpace n T) :=
  ⟨rfl⟩

end SkorokhodPartitionSpace

/-- Constant singleton path in Skorokhod space, used as the fallback where a rescaled or
limit path is not càdlàg. -/
noncomputable def constBotPath (n : ℕ) (T : ℝ) : SkorokhodPartitionSpace n T :=
  ⟨fun _ => ⊥, IsCadlag.const⟩

/-- One generation of the ancestral process, totalized at `n > N`: where the partition has
more blocks than the population (so `step` is undefined), it stays put, matching the identity
rows of `ancestralMatrix`. -/
noncomputable def ancestralStep {N n : ℕ} (ξ : SamplePartition n)
    (f : Fin N → Fin N) : SamplePartition n :=
  if h : ξ.parts.card ≤ N then step ξ h f else ξ

/-- Ancestral partition after `g` generations, from singletons, driven by the parent-map
sequence `ω` (one map per generation): iteration of `ancestralStep` via
`IteratedRandomMap.run`. -/
noncomputable def ancestralChain {N n : ℕ} (ω : ℕ → (Fin N → Fin N)) (g : ℕ) :
    SamplePartition n :=
  ProbabilityTheory.IteratedRandomMap.run (fun ξ f => ancestralStep ξ f) ⊥ ω g

/-- Rescaled ancestral path as a plain function on `[0, T]`: at time `t` the ancestral
partition after `⌊N * t / s⌋₊` generations, where `s` is the time-scale constant. -/
noncomputable def rescaledAncestralFun {N n : ℕ} (s : ℝ)
    (ω : ℕ → (Fin N → Fin N)) (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    SamplePartition n :=
  ancestralChain ω ⌊(N : ℝ) * (t : ℝ) / s⌋₊

open scoped Classical in
/-- Rescaled ancestral process as a Skorokhod-space-valued random variable: the plain
rescaled path wrapped with its càdlàg proof, or the constant singleton path where it is not
càdlàg. For each `N`, `ω` is drawn from the i.i.d. parent-map law
`pathMeasure (W N).law.toMeasure`. -/
noncomputable def rescaledAncestralPath {N n : ℕ} (s : ℝ) (T : ℝ)
    (ω : ℕ → (Fin N → Fin N)) : SkorokhodPartitionSpace n T :=
  if h : IsCadlag (rescaledAncestralFun (N := N) (n := n) s ω T) then ⟨_, h⟩
  else constBotPath n T

/-- Kingman `n`-coalescent path as a plain function on `[0, T]`: the continuous-time Markov
chain with generator `partitionRate n` started from singletons, via the `ctmcPath`
jump-chain construction, evaluated at `t`. -/
noncomputable def kingmanPathFun (n : ℕ) (T : ℝ)
    (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ)
    (t : Set.Icc (0 : ℝ) T) : SamplePartition n :=
  ctmcPath (partitionRate n) ⊥ ω ⟨(t : ℝ), t.property.1⟩

open scoped Classical in
/-- Kingman `n`-coalescent as a Skorokhod-space-valued random variable: the plain CTMC path
wrapped with its càdlàg proof, or the constant singleton path where it is not càdlàg. `ω` is
drawn from
`ctmcInputMeasure isRateMatrix_partitionRate`. -/
noncomputable def kingmanPath (n : ℕ) (T : ℝ)
    (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ) :
    SkorokhodPartitionSpace n T :=
  if h : IsCadlag (kingmanPathFun n T ω) then ⟨_, h⟩ else constBotPath n T


section

open PowerSeries Set
open scoped NNReal

section

open Finset
-- Extract binomial moments from the product generating series for the family counts.
private lemma coeff_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → PowerSeries ℝ) (n : ℕ) :
    coeff n (∏ i, f i) = ∑ k ∈ univ.piAntidiag n, ∏ i, coeff (k i) (f i) := by
  rw [coeff_prod, finsuppAntidiag, sum_map]
  exact sum_attach _ (fun k : ι → ℕ => ∏ i, coeff (k i) (f i))

private noncomputable def chooseSeries : PowerSeries ℝ :=
  ↑(Polynomial.X + 1 : Polynomial ℝ)

private lemma coeff_chooseSeries (m n : ℕ) : coeff n (chooseSeries ^ m) = m.choose n := by
  rw [chooseSeries, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow]

private lemma coeff_marked (K b d : ℕ) :
    coeff d (C (K.choose b : ℝ) * (X ^ b * chooseSeries ^ (K - b))) =
      (d.choose b : ℝ) * K.choose d := by
  rw [coeff_C_mul, coeff_X_pow_mul']
  by_cases h : b ≤ d
  · rw [ite_eq_left h, coeff_chooseSeries, mul_comm (d.choose b : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := K) h).symm
  · simp [h, Nat.choose_eq_zero_of_lt (not_le.mp h)]

private lemma sum_marked_choose {N : ℕ} (K : Fin N → ℕ) (j : Fin N) (d b : ℕ) (hbd : b ≤ d) :
    ∑ v ∈ univ.piAntidiag d, (v j).choose b * (∏ i, ((K i).choose (v i) : ℝ)) =
      ((K j).choose b : ℝ) * ((∑ i, K i) - b).choose (d - b) := by
  classical
  let F (i : Fin N) : PowerSeries ℝ := if i = j then
    C ((K j).choose b : ℝ) * (X ^ b * chooseSeries ^ (K j - b)) else chooseSeries ^ K i
  have hprod : ∀ v : Fin N → ℕ, ∏ i, coeff (v i) (F i) =
      ((v j).choose b : ℝ) * ∏ i, ((K i).choose (v i) : ℝ) := by
    intro v
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i =>
      ((K i).choose (v i) : ℝ)) (mem_univ j)]
    simp only [F, ite_true, coeff_marked, mul_assoc]
    congr 2
    exact prod_congr rfl fun i hi => by simp [ne_of_mem_erase hi, coeff_chooseSeries]
  rw [← sum_congr rfl (fun v _ => hprod v), ← coeff_product,
    ← mul_prod_erase univ F (mem_univ j)]
  have he : ∏ i ∈ univ.erase j, F i = chooseSeries ^ (∑ i ∈ univ.erase j, K i) := by
    rw [Finset.prod_congr rfl (g := fun i => chooseSeries ^ K i) fun i hi => by
      simp only [F, ne_of_mem_erase hi, ite_false], prod_pow_eq_pow_sum]
  rw [he, show F j = _ from ite_eq_left rfl, mul_assoc, mul_assoc, ← pow_add, coeff_C_mul,
    coeff_X_pow_mul', ite_eq_left hbd, coeff_chooseSeries]
  by_cases hj : b ≤ K j
  · rw [← add_sum_erase univ K (mem_univ j), Nat.sub_add_comm hj]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hj)]

private lemma sample_choose_moment {N : ℕ} (K : Fin N → ℕ) (j : Fin N) {b : ℕ}
    (hb : b ≤ N) (hK : N ≤ ∑ i, K i) :
    ∑ v ∈ univ.piAntidiag N, ((v j).choose b : ℝ) * sampleCountMass K v =
      (N.choose b : ℝ) * (K j).choose b / (∑ i, K i).choose b := by
  have hsum : ∀ v ∈ (univ : Finset (Fin N)).piAntidiag N, ∑ i, v i = N :=
    fun _ hv => (mem_piAntidiag.1 hv).1
  have h := sum_congr (s₁ := (univ : Finset (Fin N)).piAntidiag N) rfl fun v hv =>
    show ((v j).choose b : ℝ) * sampleCountMass K v =
      ((v j).choose b * ∏ i, ((K i).choose (v i) : ℝ)) / (∑ i, K i).choose N by
      rw [sampleCountMass, ite_eq_left (hsum v hv), mul_div_assoc]
  rw [h, ← sum_div, sum_marked_choose K j N b hb]
  have hN' : (0 : ℝ) < (∑ i, K i).choose N := by exact_mod_cast Nat.choose_pos hK
  have hb' : (0 : ℝ) < (∑ i, K i).choose b := by exact_mod_cast Nat.choose_pos (hb.trans hK)
  have he : ((∑ i, K i).choose N : ℝ) * N.choose b =
      ((∑ i, K i).choose b : ℝ) * ((∑ i, K i) - b).choose (N - b) := by
    exact_mod_cast Nat.choose_mul (n := ∑ i, K i) hb
  rw [div_eq_div_iff hN'.ne' hb'.ne']
  linear_combination -((K j).choose b : ℝ) * he

private noncomputable def geomSeries : PowerSeries ℝ := (invOneSubPow ℝ 1).val

private lemma coeff_geom_pow (m k : ℕ) : coeff k (geomSeries ^ (m + 1)) = (m + k).choose m := by
  have h : geomSeries ^ (m + 1) = (invOneSubPow ℝ (m + 1)).val := by
    simp [geomSeries, invOneSubPow_eq_inv_one_sub_pow]
  rw [h, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]

private lemma coeff_pos_series (k : ℕ) : coeff k (X * geomSeries) = if k = 0 then 0 else 1 := by
  have hk := coeff_X_pow_mul' geomSeries 1 k
  have hg : coeff (k - 1) geomSeries = 1 := by simpa using coeff_geom_pow 0 (k - 1)
  rw [pow_one, hg] at hk
  rcases k with _ | k
  · simp
  · simpa using hk

private lemma coeff_pos_marked (m k : ℕ) :
    coeff k ((X : PowerSeries ℝ) ^ (m + 1) * geomSeries ^ (m + 1 + 1)) =
      (k.choose (m + 1) : ℝ) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_geom_pow, Nat.add_sub_of_le h]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

-- Conditional on total size, all positive compositions have the same family weight.
private lemma sum_composition_choose (L m S : ℕ) (j : Fin (L + 1)) :
    ∑ K ∈ (univ : Finset (Fin (L + 1))).piAntidiag S,
      (if ∀ i, K i ≠ 0 then ((K j).choose (m + 1) : ℝ) else 0) = S.choose (L + m + 1) := by
  classical
  let A : PowerSeries ℝ := X * geomSeries
  let B : PowerSeries ℝ := X ^ (m + 1) * geomSeries ^ (m + 1 + 1)
  let F (i : Fin (L + 1)) := if i = j then B else A
  have hprod (K : Fin (L + 1) → ℕ) : ∏ i, coeff (K i) (F i) =
      if ∀ i, K i ≠ 0 then ((K j).choose (m + 1) : ℝ) else 0 := by
    by_cases hp : ∀ i, K i ≠ 0
    · rw [ite_eq_left hp, prod_eq_single j]
      · simp [F, B, coeff_pos_marked]
      · intro i _ hi
        simp [F, hi, A, coeff_pos_series, hp i]
      · simp
    · rw [ite_eq_right hp]
      push Not at hp
      obtain ⟨i, hi⟩ := hp
      apply prod_eq_zero (mem_univ i)
      by_cases e : i = j
      · subst i
        simp [F, hi, B, coeff_pos_marked]
      · simp [F, e, hi, A, coeff_pos_series]
  rw [← sum_congr rfl (fun K _ => hprod K), ← coeff_product,
    ← mul_prod_erase univ F (mem_univ j)]
  have he : ∏ i ∈ univ.erase j, F i = A ^ L := by
    rw [prod_congr rfl (g := fun _ => A) fun i hi => ite_eq_right (ne_of_mem_erase hi), prod_const]
    simp
  rw [he, show F j = B from ite_eq_left rfl]
  have hp : B * A ^ L = X ^ (L + m + 1) * geomSeries ^ (L + m + 1 + 1) := by
    simp only [B, A, mul_pow, pow_add, pow_one]
    ring
  rw [hp, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_geom_pow, Nat.add_sub_of_le h]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

private lemma family_product {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) {N : ℕ}
    (K : Fin N → ℕ) : ∏ i, yuleFamilyMass r γ (K i) =
    if ∀ i, K i ≠ 0 then γ⁻¹ ^ N * (1 - γ⁻¹) ^ ((∑ i, K i) - N) else 0 := by
  have hp : Real.exp (-r * serialTransferStop r γ) = γ⁻¹ := by
    rw [serialTransferStop, show -r * (Real.log γ / r) = -Real.log γ by field_simp,
      Real.exp_neg, Real.exp_log (by linarith)]
  split_ifs with h
  · have hs : (∑ i, (K i - 1)) + N = ∑ i, K i := by
      have hs := sum_congr (s₁ := univ) rfl fun i (_ : i ∈ (univ : Finset (Fin N))) =>
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (h i))
      simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        using hs
    simp only [yuleFamilyMass, hp, h, ite_false, prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]
    rw [show (∑ i, (K i - 1)) = (∑ i, K i) - N by omega]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [yuleFamilyMass, hi])

private noncomputable def sampledMoment {N : ℕ} (r γ : ℝ) (j : Fin N) (b : ℕ)
    (K : Fin N → ℕ) : ℝ := (∏ i, yuleFamilyMass r γ (K i)) *
      ∑ v ∈ univ.piAntidiag N, ((v j).choose b : ℝ) * sampleCountMass K v

private lemma sum_sampledMoment {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) (L m S : ℕ)
    (j : Fin (L + 1)) (hb : m ≤ L) :
    ∑ K ∈ univ.piAntidiag S, sampledMoment r γ j (m + 1) K =
      γ⁻¹ ^ (L + 1) * (1 - γ⁻¹) ^ (S - (L + 1)) * (L + 1).choose (m + 1) /
        S.choose (m + 1) * S.choose (L + m + 1) := by
  rw [← sum_composition_choose L m S j, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  have hS := (mem_piAntidiag.1 hK).1
  rw [sampledMoment, family_product hr hγ, hS]
  split_ifs with hp
  · have htotal : L + 1 ≤ ∑ i, K i := by
      simpa using sum_le_sum (s := univ) fun i _ => Nat.one_le_iff_ne_zero.2 (hp i)
    rw [sample_choose_moment K j (Nat.succ_le_succ hb) htotal, hS]
    ring
  · simp

private lemma hasSum_of_antidiag {N : ℕ} {f : (Fin N → ℕ) → ℝ} {a : ℝ} (hf : ∀ K, 0 ≤ f K)
    (ha : HasSum (fun s : ℕ => ∑ K ∈ univ.piAntidiag s, f K) a) : HasSum f a := by
  classical
  let D (s : ℕ) : Finset (Fin N → ℕ) := univ.piAntidiag s
  have hu (K : Fin N → ℕ) : ∃! s, K ∈ D s := by simp [D]
  let e := Set.sigmaEquiv (fun s => (D s : Set (Fin N → ℕ))) hu
  apply e.hasSum_iff.1
  have hh (s : ℕ) : HasSum (fun K : D s => f K) (∑ K ∈ D s, f K) := by
    simpa only [sum_coe_sort] using hasSum_fintype (fun K : D s => f K)
  apply ha.sigma_of_hasSum hh
  apply (summable_sigma_of_nonneg fun _ => hf _).2
  exact ⟨fun s => (hh s).summable, ha.summable.congr fun s => (hh s).tsum_eq.symm⟩

private lemma family_product_nonneg {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) {N : ℕ}
    (K : Fin N → ℕ) : 0 ≤ ∏ i, yuleFamilyMass r γ (K i) := by
  have hq := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)).le
  have hγ' : 0 < γ := by linarith
  rw [family_product hr hγ]
  split_ifs <;> positivity

private lemma sample_nonneg {N : ℕ} (K v : Fin N → ℕ) : 0 ≤ sampleCountMass K v := by
  unfold sampleCountMass
  split_ifs <;> positivity

private lemma hasSum_sampledMoment {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) (L m : ℕ)
    (j : Fin (L + 1)) (hb : m ≤ L) : HasSum (sampledMoment r γ j (m + 1))
      ((L + 1).choose (m + 1) * (1 - γ⁻¹) ^ m / ((L + m + 1).choose (m + 1) : ℝ)) := by
  apply hasSum_of_antidiag
  · intro K
    exact mul_nonneg (family_product_nonneg hr hγ K)
      (sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (sample_nonneg K v))
  simp_rw [sum_sampledMoment hr hγ L m _ j hb]
  set p := γ⁻¹
  set q := 1 - p with hqdef
  have hp : 0 < p := inv_pos.mpr (by linarith)
  have hq : 0 < q := sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.le, hqdef]; linarith
  let d := L + m + 1
  have hd : m + 1 ≤ d := by dsimp [d]; omega
  have hden : (0 : ℝ) < d.choose (m + 1) := by exact_mod_cast Nat.choose_pos hd
  let A : ℝ := (L + 1).choose (m + 1) * q ^ m / d.choose (m + 1)
  have hh := (hasSum_choose_mul_geometric_of_norm_lt_one L hnorm).mul_left (p ^ (L + 1) * A)
  have hval : p ^ (L + 1) * A * (1 / (1 - q) ^ (L + 1)) = A := by
    rw [show 1 - q = p by rw [hqdef]; ring]; field_simp
  rw [hval] at hh
  rw [← hasSum_nat_add_iff' d]
  have hzero : (∑ i ∈ range d, p ^ (L + 1) * q ^ (i - (L + 1)) * (L + 1).choose (m + 1) /
      (i.choose (m + 1) : ℝ) * i.choose d) = 0 := sum_eq_zero fun i hi => by
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  change HasSum _ (A - _)
  rw [hzero, sub_zero]
  refine hh.congr_fun fun l => ?_
  have hnum : ((l + d).choose d : ℝ) * d.choose (m + 1) =
      ((l + d).choose (m + 1) : ℝ) * (l + L).choose L := by
    have he := Nat.choose_mul (n := l + d) hd
    rw [show l + d - (m + 1) = l + L by dsimp [d]; omega,
      show d - (m + 1) = L by dsimp [d]; omega] at he
    exact_mod_cast he
  have hden' : (0 : ℝ) < (l + d).choose (m + 1) := by
    exact_mod_cast Nat.choose_pos (hd.trans (Nat.le_add_left _ _))
  have hrat : ((l + L).choose L : ℝ) / d.choose (m + 1) =
      ((l + d).choose d : ℝ) / (l + d).choose (m + 1) := by
    rw [div_eq_div_iff hden.ne' hden'.ne']
    linear_combination -hnum
  rw [show l + d - (L + 1) = l + m by dsimp [d]; omega, pow_add q]
  dsimp only [A]
  linear_combination -(p ^ (L + 1) * q ^ m * q ^ l * (L + 1).choose (m + 1)) * hrat

private lemma expect_offspringLaw {N : ℕ} (M : CanningsModel N) (F : (Fin N → ℕ) → ℝ) :
    M.expect (fun f => F (CanningsModel.offspring f)) =
      ∑ v ∈ univ.piAntidiag N, F v * offspringLawMass M v := by
  classical
  simp only [CanningsModel.expect, offspringLawMass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  have hm : CanningsModel.offspring f ∈ univ.piAntidiag N := by
    simp [CanningsModel.sum_offspring]
  rw [sum_eq_single_of_mem _ hm]
  · simp [mul_comm]
  · intro v _ hv
    simp [Ne.symm hv]

private lemma factorialMoment_exact {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) {L m : ℕ}
    (W : CanningsModel (L + 1))
    (hMech : ∀ v, offspringLawMass W v =
      ∑' K, (∏ i, yuleFamilyMass r γ (K i)) * sampleCountMass K v)
    (hm : m ≤ L) : W.factorialMoment (m + 1) =
      (m + 1).factorial * ((L + 1).choose (m + 1) * (1 - γ⁻¹) ^ m /
        ((L + m + 1).choose (m + 1) : ℝ)) := by
  let j : Fin (L + 1) := 0
  let b := m + 1
  let D := (univ : Finset (Fin (L + 1))).piAntidiag (L + 1)
  let f (v K : Fin (L + 1) → ℕ) : ℝ := ((v j).choose b : ℝ) *
    ((∏ i, yuleFamilyMass r γ (K i)) * sampleCountMass K v)
  have hnn (v K) : 0 ≤ f v K := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (family_product_nonneg hr hγ K) (sample_nonneg K v))
  have hrow (K) : ∑ v ∈ D, f v K = sampledMoment r γ j b K := by
    rw [sampledMoment, mul_sum]
    exact sum_congr rfl fun v _ => by simp only [f]; ring
  have htotal := hasSum_sampledMoment hr hγ L m j hm
  have hs (v) (hv : v ∈ D) : Summable (f v) :=
    Summable.of_nonneg_of_le (hnn v) (fun K => (single_le_sum (fun i _ => hnn i K) hv).trans_eq
      (hrow K)) htotal.summable
  have hid : ∑ v ∈ D, ((v j).choose b : ℝ) * offspringLawMass W v =
      ∑' K, sampledMoment r γ j b K := by
    simp_rw [hMech, ← tsum_mul_left]
    change ∑ v ∈ D, ∑' K, f v K = _
    rw [← Summable.tsum_finsetSum hs]
    exact tsum_congr hrow
  rw [W.factorialMoment_eq (m + 1) j,
    expect_offspringLaw W (fun v => ((v j).descFactorial (m + 1) : ℝ))]
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc, ← mul_sum]
  rw [hid, htotal.tsum_eq]

private lemma pair_exact {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) {N : ℕ} (hN : 2 ≤ N)
    (W : CanningsModel N)
    (hMech : ∀ v, offspringLawMass W v =
      ∑' K, (∏ i, yuleFamilyMass r γ (K i)) * sampleCountMass K v) :
    W.pairCoalescence = serialTransferScale γ / ((N : ℝ) + 1) := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  rw [CanningsModel.pairCoalescence, factorialMoment_exact hr hγ (m := 1) W hMech (by omega)]
  have hch : (0 : ℝ) < (L + 1 + 1).choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have he := Nat.choose_mul_succ_eq (L + 1) 2
  rw [show L + 1 + 1 - 2 = L by omega] at he
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at he'
  norm_num [Nat.factorial_succ, serialTransferScale]
  field_simp
  exact he'

private lemma triple_bound {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) {N : ℕ} (hN : 3 ≤ N)
    (W : CanningsModel N)
    (hMech : ∀ v, offspringLawMass W v =
      ∑' K, (∏ i, yuleFamilyMass r γ (K i)) * sampleCountMass K v) :
    W.factorialMoment 3 ≤ 6 * (1 - γ⁻¹) ^ 2 := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  rw [factorialMoment_exact hr hγ (m := 2) W hMech (by omega)]
  norm_num [Nat.factorial_succ]
  have hd : (0 : ℝ) < (L + 2 + 1).choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
  have hle : ((L + 1).choose 3 : ℝ) ≤ (L + 2 + 1).choose 3 := by
    exact_mod_cast Nat.choose_le_choose 3 (by omega : L + 1 ≤ L + 2 + 1)
  rw [div_le_iff₀ hd, mul_comm _ ((L + 2 + 1).choose 3 : ℝ)]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma mechanism_limits {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ)
    (W : (N : ℕ) → CanningsModel N)
    (hMech : ∀ N v, offspringLawMass (W N) v =
      ∑' K, (∏ i, yuleFamilyMass r γ (K i)) * sampleCountMass K v) :
    MohleSagitov W ∧ Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop
      (𝓝 (serialTransferScale γ)) := by
  set a := serialTransferScale γ
  have ha : 0 < a := by
    simpa [a, serialTransferScale, one_div] using (sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ))
  have hN : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hN
  have hc (N : ℕ) (h : 2 ≤ N) := pair_exact hr hγ h (W N) (hMech N)
  have hlim : Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop (𝓝 a) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hi |>.const_mul a
    rw [sub_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [hc N hN]; change a * (1 - ((N : ℝ) + 1)⁻¹) = a / (N + 1) * N
    field_simp
    ring
  have hpos : ∀ᶠ N in atTop, 0 < (W N).pairCoalescence := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [hc N hN]; exact div_pos ha (by positivity)
  refine ⟨⟨hpos, ?_, ?_⟩, hlim⟩
  · refine ((tendsto_const_nhds (x := a)).div_atTop hN).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN using (hc N hN).symm
  · set B := 6 * (1 - γ⁻¹) ^ 2
    have hzero := (tendsto_const_div_atTop_nhds_zero_nat B).div hlim ha.ne'
    rw [zero_div] at hzero
    refine squeeze_zero' ?_ ?_ hzero
    · filter_upwards [hpos] with N hp
      exact div_nonneg ((W N).factorialMoment_nonneg 3) (by positivity)
    · filter_upwards [eventually_ge_atTop 3, hpos] with N hN hp
      have hle := triple_bound hr hγ hN (W N) (hMech N)
      calc _ ≤ B / ((N : ℝ) ^ 2 * (W N).pairCoalescence) := by gcongr
           _ = _ := by dsimp; ring
end

private theorem scaled_floor {c : ℕ → ℝ} {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hc : Tendsto (fun N => c N * (N : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => (⌊(N : ℝ) * t / a⌋₊ : ℝ) * c N) atTop (𝓝 t) := by
  have hd := tendsto_const_div_atTop_nhds_zero_nat a
  have hp : ∀ᶠ N : ℕ in atTop, 0 < a / N := by
    filter_upwards [eventually_gt_atTop 0] with N hN using div_pos ha (Nat.cast_pos.mpr hN)
  have hf := (tendsto_floor_div_mul hp hd ht).mul (hc.div_const a)
  rw [div_self ha.ne', mul_one] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h : t / (a / (N : ℝ)) = (N : ℝ) * t / a := by rw [div_div_eq_mul_div, mul_comm t]
  rw [h]
  field_simp

private theorem scaled_matrixPow {W : ∀ N, CanningsModel N} (hW : MohleSagitov W)
    {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ)
    (hc : Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N => ancestralMatrix (W N) n ^
      (⌊(N : ℝ) * t / a⌋₊ - ⌊(N : ℝ) * s / a⌋₊)) atTop
      (𝓝 (NormedSpace.exp ((t - s) • partitionRate n))) := by
  have hm := (scaled_floor ha (hs.trans hst) hc).sub (scaled_floor ha hs hc)
  have hm' : Tendsto (fun N : ℕ =>
      ((⌊(N : ℝ) * t / a⌋₊ - ⌊(N : ℝ) * s / a⌋₊ : ℕ) : ℝ) * (W N).pairCoalescence)
      atTop (𝓝 (t - s)) := hm.congr fun N => by
    rw [Nat.cast_sub (Nat.floor_le_floor (by gcongr)), sub_mul]
  open scoped Matrix.Norms.Operator in
  refine (NormedSpace.tendsto_one_add_smul_pow hW.tendsto_pairCoalescence hW.pairCoalescence_pos
    (hW.tendsto_generator n) hm').congr' ?_
  filter_upwards [hW.pairCoalescence_pos] with N hp
  rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]

private theorem scaled_chainFDD {W : ∀ N, CanningsModel N} (hW : MohleSagitov W)
    {a : ℝ} (ha : 0 < a)
    (hc : Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop (𝓝 a))
    (n : ℕ) {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) :
    Tendsto (fun N => chainFDD (ancestralMatrix (W N) n) ⊥
      (fun i => ⌊(N : ℝ) * t i / a⌋₊) x) atTop (𝓝 (kingmanFDD n t x)) := by
  have h₀ := scaled_matrixPow hW ha (s := 0) le_rfl ht0 n hc
  simp only [mul_zero, zero_div, Nat.floor_zero, Nat.sub_zero, sub_zero] at h₀
  unfold chainFDD kingmanFDD timeLaw
  refine (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h₀ ⊥) (x 0)).mul
    (tendsto_finsetProd _ fun i _ => ?_)
  have hm := scaled_matrixPow hW ha (ht0.trans (ht (Fin.zero_le i.castSucc)))
    (ht (Fin.castSucc_le_succ i)) n hc
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hm (x i.castSucc)) (x i.succ)

private theorem effectiveSize_of_pairLimit {W : ∀ N, CanningsModel N}
    {a : ℝ} (ha : 0 < a)
    (hc : Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N => coalEffectiveSize (W N) * a / (N : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := a) |>.div hc ha.ne'
  rw [div_self ha.ne'] at h
  refine h.congr fun N => ?_
  change a / ((W N).pairCoalescence * N) = 1 / (W N).pairCoalescence * a / N
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma grid_isCadlag {S : Type*} [TopologicalSpace S] (X : ℕ → S)
    {N : ℕ} {a T : ℝ} (ha : 0 < a) :
    IsCadlag (fun t : Icc (0 : ℝ) T => X ⌊(N : ℝ) * (t : ℝ) / a⌋₊) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  let f (t : Icc (0 : ℝ) T) := (N : ℝ) * (t : ℝ) / a
  have hf : Continuous f := (continuous_const.mul continuous_subtype_val).div_const _
  have hmono : StrictMono f := fun _ _ h => div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left h (by positivity)) ha
  have hright t : Tendsto f (𝓝[>] t) (𝓝[≥] (f t)) := tendsto_nhdsWithin_iff.2
    ⟨hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun _ h => (hmono h).le⟩
  have hleft t : Tendsto f (𝓝[<] t) (𝓝[<] (f t)) := tendsto_nhdsWithin_iff.2
    ⟨hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun _ h => hmono h⟩
  constructor
  · intro t
    have he := tendsto_pure.1 ((tendsto_floor_right_pure_floor (f t)).comp (hright t))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with u hu
    change X ⌊f t⌋₊ = X ⌊f u⌋₊
    rw [← Int.floor_toNat, ← Int.floor_toNat, ← show ⌊f u⌋ = ⌊f t⌋ from hu]
  · intro t
    refine ⟨X (⌈f t⌉ - 1).toNat, tendsto_const_nhds.congr' ?_⟩
    have he := tendsto_pure.1 ((tendsto_floor_left_pure_ceil_sub_one (f t)).comp (hleft t))
    filter_upwards [he] with u hu
    change X (⌈f t⌉ - 1).toNat = X ⌊f u⌋₊
    rw [← Int.floor_toNat, show ⌊f u⌋ = ⌈f t⌉ - 1 from hu]

private lemma rescaled_isCadlag {N n : ℕ} {a : ℝ} (ha : 0 < a) (T : ℝ)
    (ω : ℕ → (Fin N → Fin N)) : IsCadlag (rescaledAncestralFun (n := n) a ω T) :=
  grid_isCadlag (ancestralChain ω) ha

private lemma cadlag_at_endpoint {S : Type*} [TopologicalSpace S] {T : ℝ} {f : Icc 0 T → S}
    (hf : IsCadlag f) (z : S) : IsCadlag (fun t : Icc 0 T => if (t : ℝ) = T then z else f t) := by
  constructor
  · intro t
    by_cases ht : (t : ℝ) = T
    · have hE : Ioi t = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
        (lt_of_le_of_lt (u.2.2.trans ht.ge : u.val ≤ t.val) hu).false
      simp [hE, ContinuousWithinAt]
    · apply (hf.1 t).congr_of_eventuallyEq
      · have he := (continuous_subtype_val.continuousAt (x := t)).tendsto.eventually
          (gt_mem_nhds (lt_of_le_of_ne t.2.2 ht))
        filter_upwards [he.filter_mono nhdsWithin_le_nhds] with u hu
        exact ite_eq_right (ne_of_lt hu)
      · simp [ht]
  · intro t
    obtain ⟨y, hy⟩ := hf.2 t
    refine ⟨y, hy.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with u hu
    exact (ite_eq_right (ne_of_lt (lt_of_lt_of_le hu t.2.2))).symm

-- Extend the displacements of finitely many jump times with Lipschitz constant less than one.
private lemma small_time_change {T : ℝ} (hT : 0 ≤ T) (D : Finset ℝ)
    {g : ℕ → ℝ → ℝ} (hg : ∀ t ∈ D, Tendsto (g · t) atTop (𝓝 0))
    (h₀ : 0 ∈ D) (h₁ : T ∈ D) (g₀ : ∀ N, g N 0 = 0) (g₁ : ∀ N, g N T = 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
      ∃ φ : Icc 0 T ≃o Icc 0 T, (∀ t : Icc 0 T, dist (φ t) t ≤ ε) ∧
        ∀ t : Icc 0 T, (t : ℝ) ∈ D → (φ t : ℝ) = t + g N t := by
  let c : ℝ≥0 := ⟨min (1 / 2) (ε / (T + 1)), le_min (by norm_num) (by positivity)⟩
  have hc : (0 : ℝ) < c := lt_min (by norm_num) (by positivity)
  have hc' : (c : ℝ) < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hbound : (c : ℝ) * T ≤ ε := calc
    _ ≤ (c : ℝ) * (T + 1) := by gcongr; linarith
    _ ≤ ε := (le_div_iff₀ (by positivity : 0 < T + 1)).mp (min_le_right _ _)
  have hev : ∀ᶠ N in atTop, LipschitzOnWith c (g N) (D : Set ℝ) := by
    simp only [lipschitzOnWith_iff_dist_le_mul, Finset.mem_coe, D.eventually_all]
    intro x hx y hy
    by_cases hxy : x = y
    · subst y; simp
    have hlim := (hg x hx).dist (hg y hy)
    rw [dist_self] at hlim
    exact hlim.eventually (ge_mem_nhds (mul_pos hc (dist_pos.mpr hxy)))
  filter_upwards [hev] with N hN
  obtain ⟨u, hu, hgu⟩ := hN.extend_real
  have hu₀ : u 0 = 0 := (hgu h₀).symm.trans (g₀ N)
  have hu₁ : u T = 0 := (hgu h₁).symm.trans (g₁ N)
  let f (t : ℝ) := t + u t
  have hf₀ : f 0 = 0 := by simp [f, hu₀]
  have hf₁ : f T = T := by simp [f, hu₁]
  have hmono : StrictMono f := by
    intro x y hxy
    have h := hu.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hxy)] at h
    have h' := (abs_le.mp h).2
    dsimp [f]; nlinarith [mul_pos (sub_pos.mpr hc') (sub_pos.mpr hxy)]
  let F (t : Icc 0 T) : Icc 0 T := ⟨f t, hf₀.ge.trans (hmono.monotone t.2.1),
    (hmono.monotone t.2.2).trans hf₁.le⟩
  have hs : Function.Surjective F := by
    intro t
    have hsurj := (continuous_id.add hu.continuous).continuousOn.surjOn_Icc
      (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
    obtain ⟨y, hy, he⟩ := hsurj (show (t : ℝ) ∈ Icc (f 0) (f T) by
      simpa only [hf₀, hf₁] using t.property)
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hf : StrictMono F := fun _ _ h => hmono h
  refine ⟨hf.orderIsoOfSurjective F hs, fun t => ?_,
    fun t ht => congrArg ((t : ℝ) + ·) (hgu ht).symm⟩
  change dist ((t : ℝ) + u t) t.val ≤ ε
  have h := hu.dist_le_mul t 0
  rw [hu₀, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1] at h
  rw [Real.dist_eq, add_sub_cancel_left]
  exact h.trans ((mul_le_mul_of_nonneg_left t.2.2 hc.le).trans hbound)

private lemma j1_of_aligned_levels {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (D : Finset ℝ)
    (hD : ∀ s ∈ D, s ∈ Icc 0 T) (h₀ : 0 ∈ D) (h₁ : T ∈ D)
    (X : SkorokhodPartitionSpace n T) (Y : ℕ → SkorokhodPartitionSpace n T)
    (v : ℕ → ℝ → ℝ) (hv₀ : ∀ N, v N 0 = 0) (hv₁ : ∀ N, v N T = T)
    (hv : ∀ s ∈ D, Tendsto (v · s) atTop (𝓝 s))
    (hlaw : ∀ᶠ N in atTop, ∀ t u : Icc 0 T,
      (∀ s ∈ D, (s ≤ (t : ℝ) ↔ v N s ≤ (u : ℝ))) → X t = (Y N) u) :
    Tendsto Y atTop (𝓝 X) := by
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨d, hd, hdε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hh := small_time_change hT D (g := fun N s => v N s - s)
    (fun s hs => by simpa using (hv s hs).sub_const s) h₀ h₁
    (fun N => by simp [hv₀]) (fun N => by simp [hv₁]) hd'
  filter_upwards [hh, hlaw] with N hN hYN
  obtain ⟨φ, hdist, hp⟩ := hN
  rw [edist_comm]
  change skorokhodPartitionEDist X.val (Y N).val < ε
  refine lt_of_le_of_lt (iInf_le_of_le φ (max_le ?_ ?_)) hdε
  · exact iSup_le fun t => by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hdist t)
  · apply iSup_le
    intro t
    have he := hYN t (φ t) fun s hs => by
      let w : Icc (0 : ℝ) T := ⟨s, hD s hs⟩
      have hval : (φ w : ℝ) = v N s := by simpa [w] using hp w hs
      rw [← hval]
      exact (φ.le_iff_le (x := w) (y := t)).symm
    change edist (X t) (Y N (φ t)) ≤ _
    rw [he, edist_self]; exact zero_le

private lemma finite_levels_cadlag {S : Type*} [TopologicalSpace S] {T : ℝ}
    (X : Icc 0 T → S) (D : Finset ℝ)
    (hX : ∀ t u : Icc 0 T, (∀ d ∈ D, d ≤ (t : ℝ) ↔ d ≤ (u : ℝ)) → X t = X u) : IsCadlag X := by
  constructor
  · intro t
    apply tendsto_const_nhds.congr'
    have h : ∀ᶠ u : Icc 0 T in 𝓝[>] t, ∀ d ∈ D, d ≤ (t : ℝ) ↔ d ≤ (u : ℝ) := by
      apply D.eventually_all.mpr
      intro d _
      by_cases hd : d ≤ (t : ℝ)
      · filter_upwards [self_mem_nhdsWithin (a := t) (s := Ioi t)] with u hu
        exact iff_of_true hd (hd.trans (le_of_lt hu))
      · have hv := (continuous_subtype_val.continuousAt (x := t)).tendsto.eventually
          (gt_mem_nhds (lt_of_not_ge hd))
        filter_upwards [hv.filter_mono nhdsWithin_le_nhds] with u hu
        exact iff_of_false hd (not_le.mpr hu)
    exact h.mono fun u hu => hX t u hu
  · intro t
    let l := 𝓝[<] t
    by_cases hl : l.NeBot
    · have h : ∀ᶠ u : Icc 0 T in l, ∀ d ∈ D, d ≤ (u : ℝ) ↔ d < (t : ℝ) := by
        apply D.eventually_all.mpr
        intro d _
        by_cases hd : d < (t : ℝ)
        · have hv := (continuous_subtype_val.continuousAt (x := t)).tendsto.eventually
            (lt_mem_nhds hd)
          filter_upwards [hv.filter_mono nhdsWithin_le_nhds] with u hu
          exact iff_of_true (le_of_lt hu) hd
        · filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with u hu
          exact iff_of_false (not_le.mpr (lt_of_lt_of_le hu (le_of_not_gt hd))) hd
      obtain ⟨w, hw⟩ := h.exists
      exact ⟨X w, tendsto_const_nhds.congr' (h.mono fun u hu => hX w u fun d hd =>
        (hw d hd).trans (hu d hd).symm)⟩
    · refine ⟨X t, ?_⟩
      change Tendsto X l _
      rw [not_neBot.mp hl]
      exact tendsto_bot

private lemma ctmc_finite_levels {S : Type*} (Q : Matrix S S ℝ) (i : S)
    (ω : ℕ → (S → S) × ℝ) (U : ℝ≥0)
    (hω : Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)) :
    ∃ D : Finset ℝ, ∀ t u : ℝ≥0, t ≤ U → u ≤ U →
      (∀ d ∈ D, d ≤ (t : ℝ) ↔ d ≤ (u : ℝ)) → ctmcPath Q i ω t = ctmcPath Q i ω u := by
  classical
  obtain ⟨M, hM⟩ := (hω.eventually (lt_mem_nhds (ENNReal.coe_lt_top (r := U)))).exists
  let τ (k : ℕ) := ctmcJumpTime Q i ω (k + 1)
  have hM' : (U : ℝ≥0∞) < τ M := hM.trans_le (ctmcJumpTime_mono i ω (Nat.le_succ M))
  refine ⟨(Finset.range (M + 1)).image (fun k => (τ k).toReal), ?_⟩
  intro t u ht hu he
  have hx (s : ℝ≥0) (hs : s ≤ U) : ∃ k, (s : ℝ≥0∞) < τ k :=
    ⟨M, (ENNReal.coe_le_coe.mpr hs).trans_lt hM'⟩
  have he' (k : ℕ) (hk : k ≤ M) : (t : ℝ≥0∞) < τ k ↔ (u : ℝ≥0∞) < τ k := by
    by_cases htop : τ k = ∞
    · simp [htop]
    · have h := he _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : k < M + 1)))
      change ((τ k).toReal ≤ (t : ℝ) ↔ (τ k).toReal ≤ (u : ℝ)) at h
      rw [← ENNReal.toReal_lt_toReal ENNReal.coe_ne_top htop,
        ← ENNReal.toReal_lt_toReal ENNReal.coe_ne_top htop]
      simpa only [ENNReal.coe_toReal, not_le] using h.not
  have hle (s : ℝ≥0) (hs : s ≤ U) : Nat.find (hx s hs) ≤ M :=
    Nat.find_min' _ ((ENNReal.coe_le_coe.mpr hs).trans_lt hM')
  have hfind : Nat.find (hx t ht) = Nat.find (hx u hu) := le_antisymm
    (Nat.find_min' _ ((he' _ (hle u hu)).2 (Nat.find_spec (hx u hu))))
    (Nat.find_min' _ ((he' _ (hle t ht)).1 (Nat.find_spec (hx t ht))))
  unfold ctmcPath
  rw [dite_eq_left (hx t ht), dite_eq_left (hx u hu), hfind]

private lemma ae_kingman_cadlag (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂ctmcInputMeasure (isRateMatrix_partitionRate (n := n)),
      IsCadlag (kingmanPathFun n T ω) := by
  filter_upwards [isRateMatrix_partitionRate.ae_tendsto_ctmcJumpTime (⊥ : SamplePartition n)]
    with ω hω
  obtain ⟨D, hD⟩ := ctmc_finite_levels (partitionRate n) ⊥ ω ⟨T, hT⟩ hω
  exact finite_levels_cadlag _ D (fun t u he => hD ⟨t, t.2.1⟩ ⟨u, u.2.1⟩ t.2.2 u.2.2 he)

-- A prefix is specified by its transitions, which use independent input coordinates.
private def prefixMass {S : Type*} (P : S → S → ℝ) (s : S) {m : ℕ} (x : Fin m → S) : ℝ :=
  ∏ k, P ((Fin.cons s x : Fin (m + 1) → S) k.castSucc) (x k)

private lemma prefixMass_cons {S : Type*} (P : S → S → ℝ) (i j : S) {m : ℕ} (x : Fin m → S) :
    prefixMass P i (Fin.cons j x : Fin (m + 1) → S) = P i j * prefixMass P j x := by
  simp only [prefixMass, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    ← Fin.succ_castSucc]

private lemma ancestral_step_mass {N n : ℕ} (M : CanningsModel N) (i j : SamplePartition n) :
    M.law.toMeasure.real {f | ancestralStep i f = j} = ancestralMatrix M n i j := by
  classical
  by_cases h : i.parts.card ≤ N
  · rw [measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
    · simp only [ancestralMatrix, Matrix.of_apply, h, dite_true, CanningsModel.expect]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hij : step i h f = j <;> simp [Set.indicator, ancestralStep, h, hij]
    · intro f _
      simp only [Set.indicator]; split_ifs <;> simp [PMF.apply_ne_top]
  · simp only [ancestralStep, ancestralMatrix, Matrix.of_apply, h, dite_false]
    split_ifs with hij <;> simp [hij]

private lemma prefix_condition {N n m : ℕ} (ω : ℕ → Fin N → Fin N)
    (x : Fin m → SamplePartition n) :
    (∀ k : Fin m, ancestralChain ω (k.val + 1) = x k) ↔
    (∀ k : Fin m, ancestralStep ((Fin.cons ⊥ x : Fin (m + 1) → _) k.castSucc) (ω k) = x k) := by
  let y : Fin (m + 1) → SamplePartition n := Fin.cons ⊥ x
  have key (i : Fin (m + 1)) (h : ∀ k : Fin m, ancestralChain ω (k.val + 1) = x k) :
      ancestralChain ω i.val = y i := by
    refine Fin.cases rfl (fun j => ?_) i
    simpa [y] using h j
  constructor
  · intro h k
    change ancestralStep (y k.castSucc) (ω k) = x k
    rw [← key k.castSucc h]
    exact h k
  · intro h
    have hall (i : Fin (m + 1)) : ancestralChain ω i.val = y i := by
      induction i using Fin.induction with
      | zero => rfl
      | succ k hk =>
        change ancestralStep (ancestralChain ω k.val) (ω k) = x k
        exact (congrArg (ancestralStep · (ω k)) hk).trans (h k)
    exact fun k => (hall k.succ).trans (Fin.cons_succ _ _ _)

private lemma ancestral_prefix_mass {N n m : ℕ} (W : CanningsModel N)
    (x : Fin m → SamplePartition n) :
    (IteratedRandomMap.pathMeasure W.law.toMeasure).real
      {ω | ∀ k : Fin m, ancestralChain ω (k.val + 1) = x k} =
      prefixMass (ancestralMatrix W n) ⊥ x := by
  classical
  let E (k : Fin m) : Set (Fin N → Fin N) :=
    {f | ancestralStep ((Fin.cons ⊥ x : Fin (m + 1) → _) k.castSucc) f = x k}
  have he (k) : MeasurableSet (E k) := (E k).toFinite.measurableSet
  let μ := IteratedRandomMap.pathMeasure W.law.toMeasure
  let Y (k : Fin m) (ω : ℕ → Fin N → Fin N) := ω k
  have hind : iIndepFun Y μ := (iIndepFun_infinitePi (P := fun _ : ℕ => W.law.toMeasure)
      (X := fun _ z => z) (fun _ => measurable_id)).precomp (g := Fin.val) Fin.val_injective
  have hset : {ω | ∀ k : Fin m, ancestralChain ω (k.val + 1) = x k} =
      ⋂ k ∈ (Finset.univ : Finset (Fin m)), Y k ⁻¹' E k := by
    ext ω; simpa [Y, E] using prefix_condition ω x
  unfold prefixMass
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ (fun k _ => he k),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  change μ.real (Y k ⁻¹' E k) = _
  have hm : Measurable (Y k) := measurable_pi_apply (k : ℕ)
  rw [← map_measureReal_apply hm (he k)]
  exact (congrArg (fun ν : Measure (Fin N → Fin N) => ν.real (E k))
    (Measure.infinitePi_map_eval (fun _ : ℕ => W.law.toMeasure) (k : ℕ))).trans
      (ancestral_step_mass W _ _)

open MathlibExt.Probability.ConvexDistance (sum_fin_succ_pi)

private lemma prefix_normalized {S : Type*} [Fintype S] {P : S → S → ℝ}
    (hp : ∀ i, ∑ j, P i j = 1) (m : ℕ) (i : S) : ∑ x : Fin m → S, prefixMass P i x = 1 := by
  induction m generalizing i with
  | zero => simp [prefixMass]
  | succ m ih => simp only [sum_fin_succ_pi (N := m), prefixMass_cons, ← Finset.mul_sum, ih,
      mul_one, hp]

private lemma prefix_l1 {S : Type*} [Fintype S] {P Q : S → S → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (p : ∀ i, ∑ j, P i j = 1) (q : ∀ i, ∑ j, Q i j = 1)
    {d : ℝ} (hd : ∀ i, ∑ j, |P i j - Q i j| ≤ d) (m : ℕ) (i : S) :
    ∑ x : Fin m → S, |prefixMass P i x - prefixMass Q i x| ≤ m * d := by
  induction m generalizing i with
  | zero => simp [prefixMass]
  | succ m ih =>
    rw [sum_fin_succ_pi]
    simp only [prefixMass_cons]
    have hterm (a : S) (y : Fin m → S) :
        |P i a * prefixMass P a y - Q i a * prefixMass Q a y| ≤
        P i a * |prefixMass P a y - prefixMass Q a y| + |P i a - Q i a| * prefixMass Q a y := by
      rw [show P i a * prefixMass P a y - Q i a * prefixMass Q a y =
        P i a * (prefixMass P a y - prefixMass Q a y) + (P i a - Q i a) * prefixMass Q a y by ring]
      simpa only [abs_mul, abs_of_nonneg (hP i a), abs_of_nonneg (show 0 ≤ prefixMass Q a y from
        Finset.prod_nonneg fun _ _ => hQ _ _)] using abs_add_le
        (P i a * (prefixMass P a y - prefixMass Q a y)) ((P i a - Q i a) * prefixMass Q a y)
    refine (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun y _ => hterm a y))).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, prefix_normalized q, mul_one]
    calc _ ≤ (∑ a, P i a * ((m : ℝ) * d)) + d := add_le_add
            (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih a) (hP i a)) (hd i)
         _ = _ := by rw [← Finset.sum_mul, p]; push_cast; ring

open scoped Matrix.Norms.Operator in
private lemma scaled_row_error {W : (N : ℕ) → CanningsModel N} (hW : MohleSagitov W)
    {a : ℝ} (ha : 0 < a) (hc : Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop (𝓝 a))
    (n : ℕ) : Tendsto (fun N : ℕ => ∑ i, ∑ j, (N : ℝ) *
      |ancestralMatrix (W N) n i j - ctmcTransition (partitionRate n) (a / N) i j|)
      atTop (𝓝 0) := by
  have hδ : Tendsto (fun N : ℕ => a / (N : ℝ)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_const_div_atTop_nhds_zero_nat _, (eventually_gt_atTop 0).mono
      (fun _ h => div_pos ha (Nat.cast_pos.mpr h))⟩
  have hq :=
    ((hasDerivAt_ctmcTransition_backward (partitionRate n) 0).tendsto_slope_zero_right).comp hδ
  simp only [ctmcTransition_zero, mul_one, zero_add, Function.comp_def] at hq
  have ht (i j : SamplePartition n) : Tendsto (fun N : ℕ => (N : ℝ) *
      |ancestralMatrix (W N) n i j - ctmcTransition (partitionRate n) (a / N) i j|)
      atTop (𝓝 0) := by
    have hp := hc.smul (hW.tendsto_generator n)
    have hq' := hq.const_smul a
    have hz := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hp.sub hq') i) j
    simp only [sub_self, Matrix.zero_apply] at hz
    have h := hz.abs
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [hW.pairCoalescence_pos, eventually_gt_atTop 0] with N hcN hN
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have he (z : ℝ) : (N : ℝ) * |z| = |(N : ℝ) * z| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    rw [he]
    congr 1
    field_simp
    ring
  simpa using tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => ht i j))

private noncomputable def days (N : ℕ) (a t : ℝ) : ℕ := ⌊(N : ℝ) * t / a⌋₊

private lemma days_time_le (N : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (days N a t : ℝ) * (a / N) ≤ t := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using ht
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have h := Nat.floor_le (div_nonneg (mul_nonneg hn.le ht) ha.le)
  rw [le_div_iff₀ ha] at h
  rw [days, mul_div_assoc', div_le_iff₀ hn]
  linarith

private noncomputable def snap (N : ℕ) {a T : ℝ} (ha : 0 < a) (t : Set.Icc (0 : ℝ) T) :
    Set.Icc (0 : ℝ) T := if (t : ℝ) = T then t else
      ⟨(days N a t : ℝ) * (a / N), by positivity, (days_time_le N ha t.2.1).trans t.2.2⟩

-- Round interior jumps up to the grid, keeping both endpoints fixed.
private lemma snap_j1 {n : ℕ} {T a : ℝ} (ha : 0 < a) (hT : 0 < T)
    (X : SkorokhodPartitionSpace n T) (Y : ℕ → SkorokhodPartitionSpace n T)
    (D : Finset ℝ) (hX : ∀ t u : Set.Icc 0 T, (∀ s ∈ D, s ≤ (t : ℝ) ↔ s ≤ (u : ℝ)) → X t = X u)
    (hY : ∀ N t, Y N t = X (snap N ha t)) : Tendsto Y atTop (𝓝 X) := by
  classical
  let E := insert 0 (insert T (D.filter (· ∈ Set.Icc 0 T)))
  have hE : ∀ s ∈ E, s ∈ Set.Icc 0 T := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact left_mem_Icc.mpr hT.le
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact right_mem_Icc.mpr hT.le
    exact (Finset.mem_filter.mp hs).2
  let b (N : ℕ) (s : ℝ) : ℝ := (⌈(N : ℝ) * s / a⌉₊ : ℝ) * (a / N)
  let v (N : ℕ) (s : ℝ) := if s = T then T else b N s
  have hb (s : ℝ) (hs : 0 ≤ s) : Tendsto (b · s) atTop (𝓝 s) := by
    have hi := tendsto_const_div_atTop_nhds_zero_nat a
    have hh := hi.const_add s
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have h := Nat.le_ceil ((N : ℝ) * s / a)
      rw [div_le_iff₀ ha] at h
      change s ≤ _ * (a / N)
      rw [← mul_div_assoc, le_div_iff₀ hn]; linarith
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have h := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hn.le hs) ha.le)
      change (⌈(N : ℝ) * s / a⌉₊ : ℝ) * (a / N) ≤ s + a / N
      field_simp at h ⊢; linarith
  apply j1_of_aligned_levels hT.le E hE (by simp [E]) (by simp [E]) X Y v
    (fun N => by simp [v, b, hT.ne]) (fun N => by simp [v])
  · intro s hs; by_cases h : s = T <;> simp [v, h, hb s (hE s hs).1]
  have hroom : ∀ᶠ N in atTop, ∀ s ∈ E, s < T → b N s < T := by
    refine E.eventually_all.mpr fun s hs => ?_
    by_cases h : s < T
    · exact ((hb s (hE s hs).1).eventually_lt_const h).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hy => (h hy).elim
  filter_upwards [hroom, eventually_gt_atTop 0] with N hroom hN
  intro t u htu
  rw [hY]
  apply hX
  intro s hs
  by_cases hs0 : 0 ≤ s
  swap
  · exact iff_of_true ((le_of_not_ge hs0).trans t.2.1) ((le_of_not_ge hs0).trans (snap N ha u).2.1)
  by_cases hsT : s ≤ T
  swap
  · exact iff_of_false (fun h => hsT (h.trans t.2.2)) (fun h => hsT (h.trans (snap N ha u).2.2))
  have hmem : s ∈ E := by simp [E, hs, hs0, hsT]
  rw [htu s hmem]
  by_cases hu : (u : ℝ) = T
  · change v N s ≤ (u : ℝ) ↔ s ≤ ((snap N ha u : Set.Icc 0 T) : ℝ)
    simp only [snap, hu, ite_true, hsT, iff_true]
    by_cases heq : s = T
    · simp [v, heq]
    · simpa [v, heq] using (hroom s hmem (lt_of_le_of_ne hsT heq)).le
  · have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    by_cases heq : s = T
    · subst s
      have hlt := (days_time_le N ha u.2.1).trans_lt (lt_of_le_of_ne u.2.2 hu)
      simp [v, snap, hu, not_le.mpr (lt_of_le_of_ne u.2.2 hu), not_le.mpr hlt]
    · simp only [v, heq, ite_false, snap, hu, b, days]
      rw [← mul_div_assoc, div_le_iff₀ hn, ← mul_div_assoc, le_div_iff₀ hn]
      calc _ ↔ (⌈(N : ℝ) * s / a⌉₊ : ℝ) ≤ N * u / a := by rw [le_div_iff₀ ha]; ring_nf
           _ ↔ ⌈(N : ℝ) * s / a⌉₊ ≤ ⌊(N : ℝ) * u / a⌋₊ :=
             (Nat.le_floor_iff (div_nonneg (mul_nonneg hn.le u.2.1) ha.le)).symm
           _ ↔ _ := by rw [Nat.ceil_le, div_le_iff₀ ha]; ring_nf


private noncomputable def codedPath {n : ℕ} (N : ℕ) {a : ℝ} (ha : 0 < a) (T : ℝ)
    (x : Fin (days N a T) → SamplePartition n) (z : SamplePartition n) :
    SkorokhodPartitionSpace n T :=
  let p : Fin (days N a T + 1) → SamplePartition n := Fin.cons ⊥ x
  let readState (k : ℕ) := p ⟨min k (days N a T), by omega⟩
  ⟨_, cadlag_at_endpoint (grid_isCadlag (T := T) (N := N) readState ha) z⟩

private lemma days_le {N : ℕ} {a T : ℝ} (ha : 0 < a) (t : Set.Icc (0 : ℝ) T) :
    days N a t ≤ days N a T := Nat.floor_le_floor (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg N)) ha.le)

private lemma read_coded {n : ℕ} (N : ℕ) {a T : ℝ} (ha : 0 < a)
    (V : ℕ → SamplePartition n) (hV : V 0 = ⊥) (z : SamplePartition n) (t : Set.Icc (0 : ℝ) T) :
    codedPath N ha T (fun k => V (k.val + 1)) z t =
      if (t : ℝ) = T then z else V (days N a t) := by
  let p : Fin (days N a T + 1) → SamplePartition n := Fin.cons ⊥ (fun k => V (k.val + 1))
  change (if (t : ℝ) = T then z else p ⟨min (days N a t) (days N a T), _⟩) = _
  split_ifs with ht
  · rfl
  · have he (i : Fin (days N a T + 1)) : p i = V i.val := by
      refine Fin.cases hV.symm (fun _ => rfl) i
    rw [he]; simp [min_eq_left (days_le ha t)]

private lemma coded_ancestral {N n : ℕ} {a : ℝ} (ha : 0 < a) (T : ℝ) (ω : ℕ → Fin N → Fin N) :
    rescaledAncestralPath (n := n) a T ω = codedPath N ha T
      (fun k => ancestralChain ω (k.val + 1)) (ancestralChain ω (days N a T)) := by
  unfold rescaledAncestralPath
  erw [dite_eq_left (rescaled_isCadlag (n := n) ha T ω)]
  apply Subtype.ext; funext t
  change ancestralChain ω (days N a t) = codedPath N ha T _ _ t
  rw [read_coded N ha (ancestralChain ω) rfl]; split_ifs with ht
  · rw [ht]
  · rfl

private lemma measurable_rescaledPath {N n : ℕ} {a : ℝ} (ha : 0 < a) (T : ℝ) :
    Measurable (rescaledAncestralPath (N := N) (n := n) a T) := by
  let V (ω : ℕ → Fin N → Fin N) (k : Fin (days N a T)) := ancestralChain (n := n) ω (k.val + 1)
  have hm (k : ℕ) : Measurable (fun ω => ancestralChain (N := N) (n := n) ω k) :=
    IteratedRandomMap.measurable_run Measurable.of_discrete ⊥ k
  have hV : Measurable V := Measurable.of_eval fun k => hm (k.val + 1)
  let F (p : (Fin (days N a T) → SamplePartition n) × SamplePartition n) := codedPath N ha T p.1 p.2
  simp_rw [funext (coded_ancestral (N := N) (n := n) ha T)]
  exact (measurable_of_countable F).comp (hV.prodMk (hm (days N a T)))

private noncomputable def mesh (N : ℕ) {a : ℝ} (ha : 0 < a) : ℝ≥0 := ⟨a / N, by positivity⟩

private noncomputable def kingmanGrid (n N : ℕ) {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ) : SkorokhodPartitionSpace n T :=
  let X := ctmcPath (partitionRate n) ⊥ ω
  codedPath N ha T (fun k => X ((k.val + 1) * mesh N ha)) (X ⟨T, hT⟩)

private lemma measurable_kingmanGrid (n N : ℕ) {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    Measurable (kingmanGrid n N ha hT) := by
  let V (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ) (k : Fin (days N a T)) :=
    ctmcPath (partitionRate n) ⊥ ω ((k.val + 1) * mesh N ha)
  let F (p : (Fin (days N a T) → SamplePartition n) × SamplePartition n) := codedPath N ha T p.1 p.2
  exact (measurable_of_countable F).comp ((Measurable.of_eval fun k =>
    (measurable_ctmcPath (Q := partitionRate n) ⊥ ((k.val + 1) * mesh N ha) :
      Measurable (fun ω => V ω k))).prodMk (measurable_ctmcPath ⊥ ⟨T, hT⟩))

private lemma ae_kingman_zero (n : ℕ) :
    ∀ᵐ ω ∂ctmcInputMeasure (isRateMatrix_partitionRate (n := n)),
    ctmcPath (partitionRate n) ⊥ ω 0 = ⊥ := by
  have h := (isRateMatrix_partitionRate (n := n)).ctmcInputMeasure_real_ctmcPath_eq ⊥ ⊥ 0
  simp only [NNReal.coe_zero, ctmcTransition_zero, Matrix.one_apply_eq] at h
  apply (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
    (measurable_ctmcPath (Q := partitionRate n) ⊥ 0) (measurable_const (a := ⊥)))).2
  exact (ENNReal.toReal_eq_one_iff _).mp h

private lemma grid_ae_tendsto (n : ℕ) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ∀ᵐ ω ∂ctmcInputMeasure (isRateMatrix_partitionRate (n := n)),
      Tendsto (fun N => kingmanGrid n N ha hT.le ω) atTop (𝓝 (kingmanPath n T ω)) := by
  filter_upwards [ae_kingman_zero n, ae_kingman_cadlag n T hT.le,
    isRateMatrix_partitionRate.ae_tendsto_ctmcJumpTime (⊥ : SamplePartition n)] with ω h0 hcad hj
  obtain ⟨D, hD⟩ := ctmc_finite_levels (partitionRate n) ⊥ ω ⟨T, hT.le⟩ hj
  unfold kingmanPath; erw [dite_eq_left hcad]
  apply snap_j1 ha hT _ _ D
  · exact fun t u he => hD ⟨t, t.2.1⟩ ⟨u, u.2.1⟩ t.2.2 u.2.2 he
  · intro N t
    let V (k : ℕ) := ctmcPath (partitionRate n) ⊥ ω ((k : ℝ≥0) * mesh N ha)
    have hV : V 0 = ⊥ := by simpa [V] using h0
    change codedPath N ha T _ _ t = kingmanPathFun n T ω (snap N ha t)
    convert (read_coded N ha V hV (ctmcPath (partitionRate n) ⊥ ω ⟨T, hT.le⟩) t) using 1
    · simp [V]
    · split_ifs with ht
      · simp [snap, ht, kingmanPathFun]
      · simp [V, snap, ht, mesh, kingmanPathFun]
        congr 1


private def lastState {S : Type*} (s : S) {m : ℕ} (x : Fin m → S) : S :=
  (Fin.cons s x : Fin (m + 1) → S) (Fin.last m)

private lemma lastState_eval {S : Type*} (f : ℕ → S) (m : ℕ) :
    lastState (f 0) (fun k : Fin m => f (k.val + 1)) = f m := by
  have h (i : Fin (m + 1)) : (Fin.cons (f 0) (fun k : Fin m => f (k.val + 1)) :
      Fin (m + 1) → S) i = f i.val := Fin.cases rfl (fun _ => rfl) i
  exact h (Fin.last m)

private lemma ctmc_prefix_end_mass {n m : ℕ} (d u : ℝ≥0) (x : Fin m → SamplePartition n)
    (z : SamplePartition n) :
    (ctmcInputMeasure (isRateMatrix_partitionRate (n := n))).real {ω |
      (fun k : Fin m => ctmcPath (partitionRate n) ⊥ ω ((k.val + 1) * d)) = x ∧
      ctmcPath (partitionRate n) ⊥ ω (m * d + u) = z} =
      prefixMass (ctmcTransition (partitionRate n) d) ⊥ x *
        ctmcTransition (partitionRate n) u (lastState ⊥ x) z := by
  classical
  let s : Fin (m + 1) → ℝ≥0 := Fin.snoc (fun _ => d) u
  let y : Fin (m + 1) → SamplePartition n := Fin.snoc x z
  have hk (k : Fin m) : ∑ l ∈ Finset.Iic k.castSucc, s l = (k.val + 1) * d := by
    rw [show Finset.Iic k.castSucc = Finset.univ.filter (· ≤ k.castSucc) by ext; simp,
      Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [s, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_le_castSucc_iff,
      Fin.last_le_iff, Fin.castSucc_ne_last, ite_false, add_zero]
    rw [← Finset.sum_filter, show Finset.univ.filter (· ≤ k) = Finset.Iic k by ext; simp,
      Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hl : ∑ l ∈ Finset.Iic (Fin.last m), s l = m * d + u := by
    rw [show Finset.Iic (Fin.last m) = Finset.univ by ext; simp [Fin.le_last],
      Fin.sum_univ_castSucc]
    simp [s]
  have h := (isRateMatrix_partitionRate (n := n)).ctmcInputMeasure_real_ctmcPath_fdd ⊥ s y
  convert h using 2
  · ext ω
    change (_ ∧ _) ↔ ∀ k, _
    simp only [funext_iff]
    constructor
    · rintro ⟨he, hz⟩ k
      exact Fin.lastCases (by simpa [hl, y] using hz) (fun j => by simpa [hk, y] using he j) k
    · intro he
      exact ⟨fun j => by simpa [hk, y] using he j.castSucc, by simpa [hl, y] using he (Fin.last m)⟩
  · simp [s, y, Fin.prod_univ_castSucc, Fin.cons_snoc_eq_snoc_cons, prefixMass, lastState]

-- The endpoint has its own (possibly zero) final time increment.
private lemma endpoint_l1 {S : Type*} [Fintype S] [DecidableEq S] (m : ℕ) (s : S)
    {P Q R : S → S → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (q : ∀ i, ∑ j, Q i j = 1) :
    ∑ x : Fin m → S, ∑ z, |prefixMass P s x * (if lastState s x = z then 1 else 0) -
      prefixMass Q s x * R (lastState s x) z| ≤
      (∑ x : Fin m → S, |prefixMass P s x - prefixMass Q s x|) +
        ∑ i : S, ∑ j : S, |(if i = j then 1 else 0) - R i j| := by
  let e (i j : S) : ℝ := if i = j then 1 else 0
  let D := ∑ i, ∑ j, |e i j - R i j|
  have hr (i) : (∑ j, |e i j - R i j|) ≤ D :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (e k j - R k j))
      (Finset.mem_univ i)
  have hrow (x : Fin m → S) : (∑ z, |prefixMass P s x * e (lastState s x) z -
      prefixMass Q s x * R (lastState s x) z|) ≤
      |prefixMass P s x - prefixMass Q s x| + prefixMass Q s x * D := by
    set i := lastState s x
    set p := prefixMass P s x
    set q' := prefixMass Q s x
    have hn : 0 ≤ q' := Finset.prod_nonneg fun _ _ => hQ _ _
    have h (z) : |p * e i z - q' * R i z| ≤ |p - q'| * e i z + q' * |e i z - R i z| := by
      rw [show p * e i z - q' * R i z = (p - q') * e i z + q' * (e i z - R i z) by ring]
      simpa [abs_mul, abs_of_nonneg hn,
        abs_of_nonneg (show 0 ≤ e i z by dsimp [e]; split <;> norm_num)]
        using abs_add_le ((p - q') * e i z) (q' * (e i z - R i z))
    refine (Finset.sum_le_sum fun z _ => h z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ z, e i z = 1 by simp [e], mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hr i) hn)
  exact (Finset.sum_le_sum (fun x _ => hrow x)).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, prefix_normalized q, one_mul])


private noncomputable def remainderTime (N : ℕ) {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) : ℝ≥0 :=
  ⟨T - days N a T * (a / N), sub_nonneg.mpr (days_time_le N ha hT)⟩

private lemma last_time (N : ℕ) {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    days N a T * mesh N ha + remainderTime N ha hT = ⟨T, hT⟩ := by
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
  change (days N a T : ℝ) * (a / N) + (T - (days N a T : ℝ) * (a / N)) = T
  ring

private lemma remainderTime_tendsto {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ => (remainderTime N ha hT : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => NNReal.coe_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat a)
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have h := Nat.lt_floor_add_one ((N : ℝ) * T / a)
  change T - (⌊(N : ℝ) * T / a⌋₊ : ℝ) * (a / N) ≤ a / N
  field_simp at h ⊢; linarith

private lemma ancestral_integral {N n : ℕ} (W : CanningsModel N) {a : ℝ} (ha : 0 < a) (T : ℝ)
    (f : SkorokhodPartitionSpace n T → ℝ) :
    ∫ ω, f (rescaledAncestralPath (n := n) a T ω) ∂IteratedRandomMap.pathMeasure W.law.toMeasure =
      ∑ x : Fin (days N a T) → SamplePartition n, ∑ z, prefixMass (ancestralMatrix W n) ⊥ x *
        (if lastState ⊥ x = z then 1 else 0) * f (codedPath N ha T x z) := by
  classical
  let m := days N a T
  let V (ω : ℕ → Fin N → Fin N) (k : Fin m) := ancestralChain (n := n) ω (k.val + 1)
  have hV : Measurable V := Measurable.of_eval fun k =>
    IteratedRandomMap.measurable_run Measurable.of_discrete ⊥ (k.val + 1)
  have hlast (ω) : lastState ⊥ (V ω) = ancestralChain ω m := lastState_eval (ancestralChain ω) m
  let F (x : Fin m → SamplePartition n) := f (codedPath N ha T x (lastState ⊥ x))
  have he (ω) : f (rescaledAncestralPath a T ω) = F (V ω) := by
    rw [coded_ancestral ha]; simp [F, hlast, V, m]
  simp_rw [he]
  rw [integral_comp_eq_sum_of_measureReal_preimage hV.aemeasurable (fun _ => rfl) F]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : V ⁻¹' {x} = {ω | ∀ k : Fin m, ancestralChain ω (k.val + 1) = x k} := by
    ext; simp [V, funext_iff]
  rw [hx, ancestral_prefix_mass]
  simp [F, mul_ite, ite_mul]

private lemma grid_integral (n N : ℕ) {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (f : SkorokhodPartitionSpace n T → ℝ) :
    ∫ ω, f (kingmanGrid n N ha hT ω) ∂ctmcInputMeasure (isRateMatrix_partitionRate (n := n)) =
      ∑ x : Fin (days N a T) → SamplePartition n, ∑ z,
        prefixMass (ctmcTransition (partitionRate n) (a / N)) ⊥ x *
          ctmcTransition (partitionRate n) (remainderTime N ha hT) (lastState ⊥ x) z *
            f (codedPath N ha T x z) := by
  let m := days N a T
  let V (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ) :=
    ((fun k : Fin m => ctmcPath (partitionRate n) ⊥ ω ((k.val + 1) * mesh N ha)),
      ctmcPath (partitionRate n) ⊥ ω ⟨T, hT⟩)
  have hV : Measurable V := (Measurable.of_eval (fun k : Fin m => measurable_ctmcPath
    (Q := partitionRate n) ⊥ ((k.val + 1) * mesh N ha))).prodMk (measurable_ctmcPath ⊥ ⟨T, hT⟩)
  let F (p : (Fin m → SamplePartition n) × SamplePartition n) := f (codedPath N ha T p.1 p.2)
  change ∫ ω, F (V ω) ∂_ = _
  rw [integral_comp_eq_sum_of_measureReal_preimage hV.aemeasurable (fun _ => rfl) F,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  change _ * F (x, z) = _ * F (x, z)
  congr 1
  have h := ctmc_prefix_end_mass (mesh N ha) (remainderTime N ha hT) x z
  rw [last_time] at h
  change (ctmcInputMeasure _).real {ω | V ω = (x,z)} =
    prefixMass (ctmcTransition (partitionRate n) (mesh N ha)) ⊥ x * _
  simpa only [V, Prod.mk.injEq] using h


open scoped Matrix.Norms.Operator in
private lemma path_limit {W : (N : ℕ) → CanningsModel N} (hW : MohleSagitov W) {a T : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hc : Tendsto (fun N => (W N).pairCoalescence * (N : ℝ))
      atTop (𝓝 a)) (n : ℕ) : TendstoInDistribution
      (fun N => rescaledAncestralPath (N := N) (n := n) a T) atTop (kingmanPath n T)
      (fun N => IteratedRandomMap.pathMeasure (W N).law.toMeasure)
      (ctmcInputMeasure (isRateMatrix_partitionRate (n := n))) := by
  classical
  let G := partitionRate n
  let P (N : ℕ) := ancestralMatrix (W N) n
  let Q (N : ℕ) := ctmcTransition G (a / N)
  let R (N : ℕ) := ctmcTransition G (remainderTime N ha hT.le)
  let d (N : ℕ) := ∑ i, ∑ j, |P N i j - Q N i j|
  let r (N : ℕ) := ∑ i : SamplePartition n, ∑ j : SamplePartition n,
    |(if i = j then 1 else 0) - R N i j|
  let m (N : ℕ) := days N a T
  have hd0 (N) : 0 ≤ d N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd : Tendsto (fun N : ℕ => (N : ℝ) * d N) atTop (𝓝 0) := by
    simpa only [d, Finset.mul_sum] using scaled_row_error hW ha hc n
  have hm : Tendsto (fun N : ℕ => (m N : ℝ) * d N) atTop (𝓝 0) := by
    have hb := hd.const_mul (T / a)
    rw [mul_zero] at hb
    refine squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg _) (hd0 N)) (fun N => ?_) hb
    have h := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hT.le) ha.le)
    calc _ ≤ ((N : ℝ) * T / a) * d N := mul_le_mul_of_nonneg_right h (hd0 N)
         _ = _ := by ring
  have hr : Tendsto r atTop (𝓝 0) := by
    have hh := (hasDerivAt_ctmcTransition_backward G 0).continuousAt.tendsto.comp
      (remainderTime_tendsto ha hT.le)
    rw [ctmcTransition_zero] at hh
    have he (i j : SamplePartition n) : Tendsto (fun N => |(if i = j then 1 else 0) - R N i j|)
        atTop (𝓝 0) := by
      have h := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hh i) j).const_sub ((1 : Matrix _ _ ℝ) i j)
      simpa [Matrix.one_apply, R, Function.comp_def] using h.abs
    simpa only [r, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => he i j))
  have hq0 (N : ℕ) := (isRateMatrix_partitionRate (n := n)).ctmcTransition_nonneg
    (div_nonneg ha.le (Nat.cast_nonneg N) : 0 ≤ a / N)
  have hq1 (N : ℕ) := (isRateMatrix_partitionRate (n := n)).sum_ctmcTransition (mesh N ha)
  have hmass (N : ℕ) : (∑ x : Fin (m N) → SamplePartition n, ∑ z,
      |prefixMass (P N) ⊥ x * (if lastState ⊥ x = z then 1 else 0) -
        prefixMass (Q N) ⊥ x * R N (lastState ⊥ x) z|) ≤ m N * d N + r N := by
    refine (endpoint_l1 (R := R N) (m N) ⊥ (hQ := hq0 N) (q := hq1 N)).trans (add_le_add ?_ le_rfl)
    apply prefix_l1 (ancestralMatrix_nonneg (W N)) (hq0 N) (sum_ancestralMatrix (W N)) (hq1 N)
    intro i
    exact Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (P N k j - Q N k j))
      (Finset.mem_univ i)
  have hs := grid_ae_tendsto n ha hT
  have hmeas := aemeasurable_of_tendsto_metrizable_ae' (fun N =>
    (measurable_kingmanGrid n N ha hT.le).aemeasurable) hs
  have hy := tendstoInDistribution_of_ae_tendsto (fun N =>
    (measurable_kingmanGrid n N ha hT.le).aemeasurable) hmeas hs
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun N => (measurable_rescaledPath (N := N) ha T).aemeasurable) hmeas]
  intro f
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun N => (measurable_kingmanGrid n N ha hT.le).aemeasurable) hmeas).mp hy f
  apply hlim.congr_dist
  have he := (hm.add hr).mul_const ‖f‖
  rw [add_zero, zero_mul] at he
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) he
  rw [Real.dist_eq, grid_integral n N ha hT.le, ancestral_integral (W N) ha T]
  rw [abs_sub_comm, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  simp only [abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hmass N) (norm_nonneg f))
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

end

/-- **Serial-transfer ancestral partitions converge to Kingman's coalescent** (González Casanova,
Kurt, Wakolbinger and Yuan 2016, Theorem 2.5). Fix `r > 0` and `γ > 1`. Each day starts with `N`
founders whose Yule(`r`) families are stopped at the deterministic time `σ = log γ / r`, and the
next day's `N` founders are a uniform sample of the end-of-day population; the daily
offspring-count vectors are i.i.d. and exchangeable with sum `N`, so days form the Cannings
model `W N`. The mechanism hypothesis states its one-day law: family sizes are i.i.d. with the
Yule mass at `σ` (Lemma A.3; geometric with mean `γ`), and conditional on the sizes the
offspring counts are multivariate hypergeometric (uniform sampling). Then for every sample size
`n` and every `T > 0`, the rescaled ancestral partition process
`t ↦ B^{(N,n)}_{⌊N t / (2(1-1/γ))⌋}` on `[0, T]` converges weakly in the Skorokhod J1 topology
to Kingman's `n`-coalescent started from singletons: convergence in distribution of the
`SkorokhodPartitionSpace`-valued variables `rescaledAncestralPath` to `kingmanPath`, for the
i.i.d. parent-map laws and the CTMC input law. At times `0 ≤ t 0 ≤ … ≤ t k`, the
finite-dimensional distributions converge to `kingmanFDD` (stated as a consequence).
Moreover, the pair-coalescence probability per
day satisfies `N * c_{γ,N} → 2 * (1 - 1 / γ)`, and the coalescent effective size satisfies
`N_e * 2 * (1 - 1 / γ) / N → 1`, i.e. `N_e ~ N / (2 * (1 - 1 / γ))` days. The source samples
`n ≤ N` individuals; for fixed `n` this holds eventually, and the ancestral chain uses identity
steps where `n > N`.

Source: A. González Casanova, N. Kurt, A. Wakolbinger and L. Yuan, "An individual-based model
for the Lenski experiment, and the deceleration of the relative fitness", Stochastic Process.
Appl. 126 (2016), 2211–2252, https://doi.org/10.1016/j.spa.2016.01.009. Numbering of the
preprint arXiv:1505.01751: neutral model Definition 2.1, sampling rule Definition 2.3, ancestral
process Definition 2.4, Theorem 2.5, proof in Appendix A. -/
theorem tendsto_serialTransfer_kingman
    (r γ : ℝ) (hr : 0 < r) (hγ : 1 < γ)
    (W : (N : ℕ) → CanningsModel N)
    (hMech : ∀ (N : ℕ) (ν : Fin N → ℕ), offspringLawMass (W N) ν
      = ∑' K₀ : Fin N → ℕ, (∏ i, yuleFamilyMass r γ (K₀ i)) * sampleCountMass K₀ ν)
    (n : ℕ) (T : ℝ) (hT : 0 < T)
    {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → (Fin N → Fin N)) =>
        rescaledAncestralPath (N := N) (n := n) (serialTransferScale γ) T ω)
      atTop (kingmanPath n T)
      (fun N => ProbabilityTheory.IteratedRandomMap.pathMeasure (W N).law.toMeasure)
      (ctmcInputMeasure (Q := partitionRate n)
        (isRateMatrix_partitionRate (n := n)))
    ∧ Tendsto (fun N => chainFDD (ancestralMatrix (W N) n) ⊥
        (fun i => ⌊(N : ℝ) * t i / serialTransferScale γ⌋₊) x) atTop
      (𝓝 (kingmanFDD n t x))
    ∧ Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop
      (𝓝 (serialTransferScale γ))
    ∧ Tendsto (fun N => coalEffectiveSize (W N) * serialTransferScale γ / (N : ℝ)) atTop
      (𝓝 1) := by
  obtain ⟨hW, hc⟩ := mechanism_limits hr hγ W hMech
  have ha : 0 < serialTransferScale γ := by
    simpa [serialTransferScale, one_div] using (sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ))
  exact ⟨path_limit hW ha hT hc n, scaled_chainFDD hW ha hc n t ht0 ht x,
    hc, effectiveSize_of_pairLimit ha hc⟩

end WantedExt.Biology.SerialTransferKingmanWanted
