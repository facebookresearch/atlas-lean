/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.PoissonGamma
import MathlibExt.Probability.Process.PoissonProcess

/-!
# The cell tree of a birth–death tumour with Poisson mutations

A tumour starts at time `0` with `N₀` cells. Every cell lives an exponentially distributed time
with rate `b + d` and then divides with probability `b / (b + d)` or dies with probability
`d / (b + d)`, independently of everything else; so each cell divides at rate `b` and dies at
rate `d` (a linear birth–death process). At a division the cell is replaced by two daughter
cells, each of which receives an independent `Poisson(m)` number of new mutations, all distinct
from every other mutation (infinite sites). This file builds that process on one probability
space, as a deterministic function of independent noise attached to the vertices of an infinite
forest of potential cells, and defines the random quantities of Stein and Werner's site frequency
spectrum and mutational burden at a fixed time `t`.

## The construction

* A potential cell is a pair `(i, p) : Cell = ℕ × List Bool`: the founder `i` (born at time `0`
  when `i < N₀`) followed by the daughter choices `p` read from the most recent division
  backwards, so the daughters of `(i, p)` are `(i, false :: p)` and `(i, true :: p)`, and
  `(i, q)` descends from `(i, p)` exactly when `p` is a suffix of `q`.
* Each potential cell `c` carries noise `ω c = (U, V, K)` with `U, V` uniform on `[0, 1]` and
  `K ~ Poisson(m)`, independent over the coordinates and over all cells (`noiseLaw`). The cell
  lives `-ln U / (b + d)` (`lifetime`), divides at the end of its life when `V < b / (b + d)`
  (`Divides`) and otherwise dies, and `K` is the number of new mutations it received at its birth
  (`newMutations`; unused for founders).
* A cell is born when its mother is born and divides (`IsBorn`); it is born at the end of its
  mother's life (`birthTime`) and alive at time `t` when `birthTime ≤ t < birthTime + lifetime`
  (`IsAlive`).

## The random quantities at time `t`

* `popSize`: the number `Z(t)` of cells alive at time `t`; `Survives`: the event that some cell
  is alive at time `t`; `survivalLaw`: the noise law conditioned on that event.
* `familySize c`: the number of cells alive at time `t` that descend from `c` (`c` included), the
  number of cells carrying the mutations of `c`.
* `branchCount k` (`W_k`): the number of non-founder cells born by time `t` whose family at time
  `t` has exactly `k` cells; `sfsNewCount k` (`S_k^{(new)}`): the number of their new mutations.
* `nodeCount` (`R`): the number of non-founder cells born by time `t` with at least one living
  descendant at time `t`; `burdenNewCount` (`B^{(new)}`): the number of their new mutations.
* For a fixed configuration of mutations present at time `0`, mutation `j` carried by the
  founders `carriers j`, `cloneSize` is the number of cells alive at time `t` that carry it,
  `sfsPreCount k` (`S_k^{(pre)}`) and `burdenPreCount` (`B^{(pre)}`) count the mutations carried
  by exactly `k` and by at least one cell at time `t`, and `initialSFS k'` is the number carried
  by exactly `k'` founders.

## The mean population size

For `0 ≤ b`, `0 ≤ d`, `0 < b + d` and `0 ≤ t`, and every mean `m` of the mutation counts, the
population size `Z(t)` of a tumour with `N₀` founders is integrable with
`E[Z(t)] = N₀ e^{(b - d) t}` (`integral_popSize`). A potential cell `(i, p)` with `i < N₀` and
`p` of length `k` is alive at time `t` with probability `q^k e^{-λ t} (λ t)^k / k!`, where
`q = b / (b + d)` and `λ = b + d`: its `k` ancestors divide, and `k` independent exponential
lifetimes sum to at most `t` while `k + 1` of them sum to more than `t`
(`ProbabilityTheory.PoissonProcess.hasLaw_arrivalTime`,
`ProbabilityTheory.gammaMeasure_real_Ioi_poissonCDF`). Summing over the `2^k` potential cells of
each depth gives the mean.

## Conventions

The definitions are total. A uniform coordinate `U ∈ {0, 1}` gives lifetime `0` (with
`ln 0 = 0`), and the counts use `Set.ncard` and `finsum`, which are `0` on infinite sets; these
cases have probability `0` when `b + d > 0`. For `b + d = 0` the definitions do not describe a
birth–death process (the lifetime is `0 / 0 = 0`), and statements about the process assume
`0 < b + d`. A daughter born at time `s` is alive from time `s` on, so the population size is
right-continuous in time.

## References

* A. Stein and B. Werner, *On the patterns of genetic intra-tumor heterogeneity before and after
  treatment*, Genetics 230 (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>,
  PMCID PMC12341898: Theoretical framework, Eqs. (4) and (14), Materials and methods.
* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-- A potential cell `(i, p)`: the founder `i` followed by the daughter choices `p`, listed from
the most recent division backwards. The founder is `(i, [])` and the daughters of `(i, p)` are
`(i, false :: p)` and `(i, true :: p)`. -/
abbrev Cell := ℕ × List Bool

/-- The noise of one potential cell: a uniform clock coordinate `U`, a uniform coordinate `V`
choosing between division and death, and the number `K` of new mutations the cell receives at
its birth. -/
abbrev CellNoise := I × I × ℕ

/-- The noise of the whole forest of potential cells. -/
abbrev Noise := Cell → CellNoise

/-- The law of one cell's noise: `U` and `V` uniform on `[0, 1]` and `K ~ Poisson(m)`, all
independent. -/
noncomputable def cellLaw (m : ℝ≥0) : Measure CellNoise :=
  (volume : Measure I).prod ((volume : Measure I).prod (poissonMeasure m))

instance instIsProbabilityMeasureCellNoiseCellLaw (m : ℝ≥0) : IsProbabilityMeasure (cellLaw m) := by
  unfold cellLaw
  infer_instance

/-- The law of the noise: independent copies of `cellLaw m` at all potential cells. -/
noncomputable def noiseLaw (m : ℝ≥0) : Measure Noise :=
  Measure.infinitePi fun _ : Cell ↦ cellLaw m

instance instIsProbabilityMeasureNoiseNoiseLaw (m : ℝ≥0) : IsProbabilityMeasure (noiseLaw m) := by
  unfold noiseLaw
  infer_instance

/-- The lifetime `-ln U / (b + d)` of the potential cell `c`, exponentially distributed with rate
`b + d` when `b + d > 0`, as `U` is uniform on `[0, 1]`. -/
noncomputable def lifetime (b d : ℝ) (ω : Noise) (c : Cell) : ℝ :=
  -Real.log ((ω c).1 : ℝ) / (b + d)

/-- The potential cell `c` divides at the end of its life (rather than dying) when its coordinate
`V` is below `b / (b + d)`, an event of probability `b / (b + d)` for `0 ≤ b`, `0 ≤ d`,
`0 < b + d`. -/
def Divides (b d : ℝ) (ω : Noise) (c : Cell) : Prop :=
  ((ω c).2.1 : ℝ) < b / (b + d)

/-- The number `K` of new mutations that the potential cell `c` receives at its birth, a
`Poisson(m)` count under `noiseLaw m`. It is used for daughter cells only: the mutations that
founders carry at time `0` are described separately. -/
def newMutations (ω : Noise) (c : Cell) : ℕ :=
  (ω c).2.2

/-- The potential cell `(i, p)` is born: a founder `(i, [])` is born (at time `0`) when
`i < N₀`, and a daughter `(i, x :: p)` when its mother `(i, p)` is born and divides. -/
def IsBorn (N₀ : ℕ) (b d : ℝ) (ω : Noise) (i : ℕ) : List Bool → Prop
  | [] => i < N₀
  | _ :: p => IsBorn N₀ b d ω i p ∧ Divides b d ω (i, p)

/-- The birth time of the potential cell `(i, p)`: `0` for a founder, and for a daughter the end
`birthTime (i, p) + lifetime (i, p)` of its mother's life. -/
noncomputable def birthTime (b d : ℝ) (ω : Noise) (i : ℕ) : List Bool → ℝ
  | [] => 0
  | _ :: p => birthTime b d ω i p + lifetime b d ω (i, p)

/-- The potential cell `c` is born by time `t`. -/
def BornBy (N₀ : ℕ) (b d : ℝ) (ω : Noise) (t : ℝ) (c : Cell) : Prop :=
  IsBorn N₀ b d ω c.1 c.2 ∧ birthTime b d ω c.1 c.2 ≤ t

/-- The potential cell `c` is alive at time `t`: it is born, and
`birthTime c ≤ t < birthTime c + lifetime c`. -/
def IsAlive (N₀ : ℕ) (b d : ℝ) (ω : Noise) (t : ℝ) (c : Cell) : Prop :=
  BornBy N₀ b d ω t c ∧ t < birthTime b d ω c.1 c.2 + lifetime b d ω c

/-- The cell `c'` is `c` or one of its descendants. -/
def IsDescendant (c c' : Cell) : Prop :=
  c'.1 = c.1 ∧ c.2 <:+ c'.2

/-- The population size `Z(t)`: the number of cells alive at time `t` (`0` if infinitely many,
an event of probability `0`). -/
noncomputable def popSize (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : ℕ :=
  {c | IsAlive N₀ b d ω t c}.ncard

/-- The survival event: some cell is alive at time `t`. -/
def Survives (N₀ : ℕ) (b d : ℝ) (t : ℝ) : Set Noise :=
  {ω | ∃ c, IsAlive N₀ b d ω t c}

/-- The noise law conditioned on survival to time `t`. When survival has probability `0` this is
the zero measure, as for every conditioning on a null event. -/
noncomputable def survivalLaw (m : ℝ≥0) (N₀ : ℕ) (b d : ℝ) (t : ℝ) : Measure Noise :=
  (noiseLaw m)[|Survives N₀ b d t]

/-- The family size of `c` at time `t`: the number of cells alive at time `t` that are `c` or
descend from it, which is the number of cells carrying each new mutation of `c` (`0` if
infinitely many). -/
noncomputable def familySize (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) (c : Cell) : ℕ :=
  {c' | IsAlive N₀ b d ω t c' ∧ IsDescendant c c'}.ncard

/-- The non-founder cells born by time `t` whose new mutations are carried by exactly `k` cells
at time `t`: the branches of width `k` of the cell tree on `[0, t]`. -/
def branches (N₀ : ℕ) (b d : ℝ) (t : ℝ) (k : ℕ) (ω : Noise) : Set Cell :=
  {c | c.2 ≠ [] ∧ BornBy N₀ b d ω t c ∧ familySize N₀ b d t ω c = k}

/-- `W_k`: the number of branches of width `k`, that is, of non-founder cells born by time `t`
whose family at time `t` has exactly `k` cells (`0` if infinitely many). -/
noncomputable def branchCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (k : ℕ) (ω : Noise) : ℕ :=
  (branches N₀ b d t k ω).ncard

/-- `S_k^{(new)}`: the number of mutations that arose during `[0, t]` and are carried by exactly
`k` cells at time `t`, the total of the new mutations of the branches of width `k` (`0` if
infinitely many branches carry some). -/
noncomputable def sfsNewCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (k : ℕ) (ω : Noise) : ℕ :=
  ∑ᶠ c ∈ branches N₀ b d t k ω, newMutations ω c

/-- The non-founder cells born by time `t` with at least one living descendant (themselves
included) at time `t`: the nodes of the cell tree on `[0, t]` that carry new mutations still
present at time `t`. -/
def livingNodes (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : Set Cell :=
  {c | c.2 ≠ [] ∧ BornBy N₀ b d ω t c ∧ 1 ≤ familySize N₀ b d t ω c}

/-- `R`: the number of non-founder cells born by time `t` with at least one living descendant at
time `t` (`0` if infinitely many). -/
noncomputable def nodeCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : ℕ :=
  (livingNodes N₀ b d t ω).ncard

/-- `B^{(new)}`: the total mutational burden of mutations that arose during `[0, t]`, the number
of them carried by at least one cell at time `t` (`0` if infinitely many nodes carry some). -/
noncomputable def burdenNewCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : ℕ :=
  ∑ᶠ c ∈ livingNodes N₀ b d t ω, newMutations ω c

/-- The number of cells alive at time `t` that descend from one of the founders in `C`, the
number of cells carrying a mutation present at time `0` exactly in the founders `C` (`0` if
infinitely many). -/
noncomputable def cloneSize (N₀ : ℕ) (b d : ℝ) (t : ℝ) (C : Finset (Fin N₀)) (ω : Noise) : ℕ :=
  {c | IsAlive N₀ b d ω t c ∧ ∃ i ∈ C, (i : ℕ) = c.1}.ncard

/-- The initial site frequency spectrum `S_{k'}^{(init)}` of a configuration of mutations present
at time `0`, mutation `j` being carried exactly by the founders `carriers j`: the number of these
mutations carried by exactly `k'` founders. -/
def initialSFS {N₀ : ℕ} {ι : Type*} [Fintype ι] (carriers : ι → Finset (Fin N₀)) (k' : ℕ) : ℕ :=
  (Finset.univ.filter fun j ↦ (carriers j).card = k').card

/-- `S_k^{(pre)}`: the number of mutations of the initial configuration `carriers` that are
carried by exactly `k` cells at time `t`. -/
noncomputable def sfsPreCount {N₀ : ℕ} (b d : ℝ) (t : ℝ) {ι : Type*} [Fintype ι]
    (carriers : ι → Finset (Fin N₀)) (k : ℕ) (ω : Noise) : ℕ :=
  (Finset.univ.filter fun j ↦ cloneSize N₀ b d t (carriers j) ω = k).card

/-- `B^{(pre)}`: the number of mutations of the initial configuration `carriers` that are carried
by at least one cell at time `t`. -/
noncomputable def burdenPreCount {N₀ : ℕ} (b d : ℝ) (t : ℝ) {ι : Type*} [Fintype ι]
    (carriers : ι → Finset (Fin N₀)) (ω : Noise) : ℕ :=
  (Finset.univ.filter fun j ↦ 1 ≤ cloneSize N₀ b d t (carriers j) ω).card

/-- **Lifetimes are nonnegative.** For `b + d > 0`, every potential cell's lifetime
`-ln U / (b + d)` is nonnegative, as `ln U ≤ 0` for `U ∈ [0, 1]`. -/
theorem lifetime_nonneg {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) (c : Cell) :
    0 ≤ lifetime b d ω c :=
  div_nonneg (neg_nonneg.2 (Real.log_nonpos (ω c).1.2.1 (ω c).1.2.2)) hbd.le

/-- **Birth times are nonnegative.** For `b + d > 0`, every potential cell's birth time, the sum
of its ancestors' lifetimes, is nonnegative. -/
theorem birthTime_nonneg {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) (i : ℕ) (p : List Bool) :
    0 ≤ birthTime b d ω i p := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih => exact add_nonneg ih (lifetime_nonneg hbd ω (i, p))


/-! ### The mean population size -/

section PopulationMean

open Set
open scoped ENNReal

private theorem measurable_lifetime (b d : ℝ) (c : Cell) :
    Measurable fun ω : Noise ↦ lifetime b d ω c :=
  ((Real.measurable_log.comp (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_pi_apply c)))).neg).div_const _

private theorem measurable_birthTime (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, Measurable fun ω : Noise ↦ birthTime b d ω i p
  | [] => measurable_const
  | _ :: p => (measurable_birthTime b d i p).add (measurable_lifetime b d (i, p))

private theorem measurableSet_isBorn (N₀ : ℕ) (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, MeasurableSet {ω : Noise | IsBorn N₀ b d ω i p}
  | [] => MeasurableSet.const _
  | _ :: p => (measurableSet_isBorn N₀ b d i p).inter
      (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp
        (measurable_snd.comp (measurable_pi_apply (i, p))))) measurable_const)

private theorem measurableSet_isAlive (N₀ : ℕ) (b d t : ℝ) (c : Cell) :
    MeasurableSet {ω : Noise | IsAlive N₀ b d ω t c} :=
  ((measurableSet_isBorn N₀ b d c.1 c.2).inter
    (measurableSet_le (measurable_birthTime b d c.1 c.2) measurable_const)).inter
    (measurableSet_lt measurable_const
      ((measurable_birthTime b d c.1 c.2).add (measurable_lifetime b d c)))

/-- A cell that is born descends from one of the `N₀` founders. -/
theorem isBorn_lt {N₀ : ℕ} {b d : ℝ} {ω : Noise} {i : ℕ} :
    ∀ {p : List Bool}, IsBorn N₀ b d ω i p → i < N₀
  | [], h => h
  | _ :: _, h => isBorn_lt h.1

/-- The scaled negative logarithm of the unit-interval clock coordinate is measurable. -/
theorem measurable_negLog (r : ℝ) : Measurable fun x : I ↦ -Real.log (x : ℝ) / r :=
  ((Real.measurable_log.comp measurable_subtype_coe).neg).div_const _

/-- For `r > 0`, applying `u ↦ -log u / r` to a uniform clock gives an exponential lifetime
of rate `r`. -/
theorem hasLaw_negLog {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : I ↦ -Real.log (x : ℝ) / r) (expMeasure r) volume := by
  have := isProbabilityMeasure_expMeasure hr
  refine ⟨(measurable_negLog r).aemeasurable, Measure.ext_of_Iic _ _ fun y ↦ ?_⟩
  rw [Measure.map_apply (measurable_negLog r) measurableSet_Iic, ← ofReal_cdf,
    cdf_expMeasure_eq hr]
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte]
    have he0 : 0 < Real.exp (-(r * y)) := Real.exp_pos _
    have he1 : Real.exp (-(r * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    let e' : I := ⟨Real.exp (-(r * y)), he0.le, he1⟩
    have hsub1 : Ici e' ⊆ (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y := by
      intro x hx
      have hx' : Real.exp (-(r * y)) ≤ (x : ℝ) := hx
      have hlog := (Real.le_log_iff_exp_le (he0.trans_le hx')).2 hx'
      change -Real.log (x : ℝ) / r ≤ y
      rw [div_le_iff₀ hr]
      linarith
    have hsub2 : (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y ⊆ Ici e' ∪ {0} := by
      intro x hx
      change -Real.log (x : ℝ) / r ≤ y at hx
      rcases eq_or_lt_of_le x.2.1 with h0 | hpos
      · exact Or.inr (Subtype.ext h0.symm)
      · refine Or.inl ?_
        change Real.exp (-(r * y)) ≤ (x : ℝ)
        rw [div_le_iff₀ hr] at hx
        exact (Real.le_log_iff_exp_le hpos).1 (by linarith)
    have h0 : volume ({0} : Set I) = 0 := by
      rw [← Icc_self, unitInterval.volume_Icc _ _, sub_self, ENNReal.ofReal_zero]
    have hIci : volume (Ici e') = ENNReal.ofReal (1 - Real.exp (-(r * y))) :=
      unitInterval.volume_Ici _
    apply le_antisymm
    · calc volume ((fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y)
          ≤ volume (Ici e' ∪ {0}) := measure_mono hsub2
        _ ≤ volume (Ici e') + volume ({0} : Set I) := measure_union_le _ _
        _ = ENNReal.ofReal (1 - Real.exp (-(r * y))) := by rw [h0, add_zero, hIci]
    · rw [← hIci]
      exact measure_mono hsub1
  · simp only [hy, ↓reduceIte, ENNReal.ofReal_zero]
    have hempty : (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      change -Real.log (x : ℝ) / r ≤ y at hx
      have : 0 ≤ -Real.log (x : ℝ) / r :=
        div_nonneg (neg_nonneg.2 (Real.log_nonpos x.2.1 x.2.2)) hr.le
      linarith
    rw [hempty, measure_empty]

private theorem measure_arrival_window {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
        {x | PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / r) k x ≤ t ∧
          t < PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / r)
            (k + 1) x} =
      ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ k / k.factorial) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  set T : ℕ → (ℕ → I) → ℝ := fun n x ↦ -Real.log (x n : ℝ) / r with hTdef
  have hr' : (0 : ℝ≥0) < ⟨r, hr.le⟩ := hr
  have hT : ∀ n, HasLaw (T n) (expMeasure ((⟨r, hr.le⟩ : ℝ≥0) : ℝ)) P := fun n ↦
    (hasLaw_negLog hr).comp
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hind : iIndepFun T P :=
    iIndepFun_infinitePi (X := fun _ (x : I) ↦ -Real.log (x : ℝ) / r) fun _ ↦ measurable_negLog r
  have hS : ∀ n, HasLaw (PoissonProcess.arrivalTime T (n + 1)) (gammaMeasure (n + 1) r) P :=
    fun n ↦ PoissonProcess.hasLaw_arrivalTime hr' hT hind n
  have hTnn : ∀ n x, 0 ≤ T n x := fun n x ↦
    div_nonneg (neg_nonneg.2 (Real.log_nonpos (x n).2.1 (x n).2.2)) hr.le
  have hmeasS : ∀ n, Measurable (PoissonProcess.arrivalTime T n) := fun n ↦
    Finset.measurable_sum _ fun i _ ↦ (measurable_negLog r).comp (measurable_pi_apply i)
  have htail : ∀ n, P {x | t < PoissonProcess.arrivalTime T (n + 1) x} =
      ENNReal.ofReal (poissonCDF (r * t) n) := fun n ↦ by
    have := isProbabilityMeasure_gammaMeasure (show 0 < (n : ℝ) + 1 by positivity) hr
    calc P {x | t < PoissonProcess.arrivalTime T (n + 1) x}
        = gammaMeasure (n + 1) r (Ioi t) := by
          rw [← (hS n).map_eq, Measure.map_apply (hmeasS _) measurableSet_Ioi]
          rfl
      _ = ENNReal.ofReal ((gammaMeasure (n + 1) r).real (Ioi t)) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ = _ := by rw [gammaMeasure_real_Ioi_poissonCDF n hr ht]
  have hsub : ∀ x, PoissonProcess.arrivalTime T k x ≤ PoissonProcess.arrivalTime T (k + 1) x :=
    fun x ↦ by rw [PoissonProcess.arrivalTime_succ]; linarith [hTnn k x]
  have hset : {x | PoissonProcess.arrivalTime T k x ≤ t ∧
      t < PoissonProcess.arrivalTime T (k + 1) x} =
      {x | t < PoissonProcess.arrivalTime T (k + 1) x} \
        {x | t < PoissonProcess.arrivalTime T k x} := by
    ext x
    exact ⟨fun h ↦ ⟨h.2, not_lt.2 h.1⟩, fun h ↦ ⟨not_lt.1 h.2, h.1⟩⟩
  change P {x | PoissonProcess.arrivalTime T k x ≤ t ∧
      t < PoissonProcess.arrivalTime T (k + 1) x} = _
  rw [hset, measure_sdiff (fun x hx ↦ lt_of_lt_of_le hx (hsub x))
    (measurableSet_lt measurable_const (hmeasS k)).nullMeasurableSet (measure_ne_top _ _),
    htail k]
  cases k with
  | zero =>
    have hemp : {x | t < PoissonProcess.arrivalTime T 0 x} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      change t < PoissonProcess.arrivalTime T 0 x at hx
      rw [PoissonProcess.arrivalTime_zero] at hx
      linarith
    rw [hemp, measure_empty, tsub_zero, poissonCDF_zero_right]
    simp
  | succ n =>
    rw [htail n, ← ENNReal.ofReal_sub _ (poissonCDF_pos (by positivity) n).le]
    congr 1
    simp only [poissonCDF]
    rw [Finset.sum_range_succ _ (n + 1), add_sub_cancel_left]

/-- The ancestor of `p` at depth `j`: the last `j` daughter choices of `p`. -/
private def anc (p : List Bool) (j : ℕ) : List Bool := p.drop (p.length - j)

private theorem length_anc {p : List Bool} {j : ℕ} (hj : j ≤ p.length) :
    (anc p j).length = j := by
  simp only [anc, List.length_drop]
  omega

private theorem anc_cons {x : Bool} {p : List Bool} {j : ℕ} (hj : j ≤ p.length) :
    anc (x :: p) j = anc p j := by
  simp only [anc, List.length_cons]
  rw [show p.length + 1 - j = (p.length - j) + 1 by omega, List.drop_succ_cons]

private theorem anc_self (p : List Bool) : anc p p.length = p := by
  simp [anc]

private theorem birthTime_eq_sum (b d : ℝ) (ω : Noise) (i : ℕ) :
    ∀ p : List Bool,
      birthTime b d ω i p = ∑ j ∈ Finset.range p.length, lifetime b d ω (i, anc p j)
  | [] => by simp [birthTime]
  | x :: p => by
      rw [birthTime, birthTime_eq_sum b d ω i p, List.length_cons, Finset.sum_range_succ,
        anc_cons le_rfl, anc_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [anc_cons (Finset.mem_range.1 hj).le]

private theorem isBorn_iff (N₀ : ℕ) (b d : ℝ) (ω : Noise) (i : ℕ) :
    ∀ p : List Bool,
      IsBorn N₀ b d ω i p ↔ i < N₀ ∧ ∀ j < p.length, Divides b d ω (i, anc p j)
  | [] => by simp [IsBorn]
  | x :: p => by
      rw [IsBorn, isBorn_iff N₀ b d ω i p, List.length_cons]
      constructor
      · rintro ⟨⟨hi, h⟩, hd⟩
        refine ⟨hi, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [anc_cons hj.le]
          exact h j hj
        · rw [anc_cons le_rfl, anc_self]
          exact hd
      · rintro ⟨hi, h⟩
        refine ⟨⟨hi, fun j hj ↦ ?_⟩, ?_⟩
        · have := h j (by omega)
          rwa [anc_cons hj.le] at this
        · have := h p.length (by omega)
          rwa [anc_cons le_rfl, anc_self] at this

private theorem isAlive_iff (N₀ : ℕ) (b d t : ℝ) (ω : Noise) (i : ℕ) (p : List Bool) :
    IsAlive N₀ b d ω t (i, p) ↔
      i < N₀ ∧ (∀ j < p.length, Divides b d ω (i, anc p j)) ∧
        ∑ j ∈ Finset.range p.length, lifetime b d ω (i, anc p j) ≤ t ∧
        t < ∑ j ∈ Finset.range (p.length + 1), lifetime b d ω (i, anc p j) := by
  rw [Finset.sum_range_succ, anc_self]
  simp only [IsAlive, BornBy, isBorn_iff, birthTime_eq_sum]
  tauto

/-- The probability `q^k e^{-λt} (λt)^k / k!`, `q = b / (b + d)`, `λ = b + d`, that a potential
cell `(i, p)` with `i < N₀` and `p` of length `k` is alive at time `t`. -/
private noncomputable def pathProb (b d t : ℝ) (k : ℕ) : ℝ :=
  (b / (b + d)) ^ k * (Real.exp (-((b + d) * t)) * ((b + d) * t) ^ k / k.factorial)

private theorem pathProb_nonneg {b d t : ℝ} (hb : 0 ≤ b) (hbd : 0 < b + d) (ht : 0 ≤ t)
    (k : ℕ) : 0 ≤ pathProb b d t k := by
  have : 0 ≤ (b + d) * t := mul_nonneg hbd.le ht
  unfold pathProb
  positivity

private theorem noiseLaw_isAlive {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ≥0) {N₀ i : ℕ} (hi : i < N₀) (p : List Bool) :
    noiseLaw m {ω | IsAlive N₀ b d ω t (i, p)} = ENNReal.ofReal (pathProb b d t p.length) := by
  set k := p.length with hk
  have hq0 : 0 ≤ b / (b + d) := div_nonneg hb hbd.le
  have hq1 : b / (b + d) ≤ 1 := (div_le_one hbd).2 (by linarith)
  have hinj : Function.Injective fun j : Fin (k + 1) ↦ (i, anc p j) := by
    intro j j' h
    have h' := congrArg (fun c : Cell ↦ c.2.length) h
    simp only at h'
    rw [length_anc (by omega), length_anc (by omega)] at h'
    exact Fin.ext h'
  have hρmeas : Measurable fun (ω : Noise) (j : Fin (k + 1)) ↦ ω (i, anc p j) := by
    fun_prop
  have hmap : (noiseLaw m).map (fun (ω : Noise) (j : Fin (k + 1)) ↦ ω (i, anc p j)) =
      Measure.pi fun _ ↦ (volume : Measure I).prod ((volume : Measure I).prod
        (poissonMeasure m)) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell ↦ cellLaw m)
      (f := fun j : Fin (k + 1) ↦ (i, anc p j)) hinj
  have hρ : MeasurePreserving (fun (ω : Noise) (j : Fin (k + 1)) ↦ ω (i, anc p j))
      (noiseLaw m) _ := ⟨hρmeas, hmap⟩
  set ℓ : I → ℝ := fun x ↦ -Real.log (x : ℝ) / (b + d) with hℓdef
  set A : Set (Fin (k + 1) → I) :=
    {x | ∑ j : Fin k, ℓ (x j.castSucc) ≤ t ∧ t < ∑ j : Fin (k + 1), ℓ (x j)} with hA
  set D : Set (Fin (k + 1) → I × ℕ) :=
    Set.pi univ fun j ↦ if (j : ℕ) < k then {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} else univ
    with hD
  set e := MeasurableEquiv.arrowProdEquivProdArrow I (I × ℕ) (Fin (k + 1))
  have hℓm : Measurable ℓ := measurable_negLog (b + d)
  have hAmeas : MeasurableSet A := by
    have h1 : Measurable fun x : Fin (k + 1) → I ↦ ∑ j : Fin k, ℓ (x j.castSucc) :=
      Finset.measurable_sum _ fun j _ ↦ hℓm.comp (measurable_pi_apply j.castSucc)
    have h2 : Measurable fun x : Fin (k + 1) → I ↦ ∑ j : Fin (k + 1), ℓ (x j) :=
      Finset.measurable_sum _ fun j _ ↦ hℓm.comp (measurable_pi_apply j)
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const h2)
  have hDmeas : MeasurableSet D := MeasurableSet.univ_pi fun j ↦ by
    split_ifs
    · exact measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
    · exact MeasurableSet.univ
  have hevent : {ω | IsAlive N₀ b d ω t (i, p)} =
      (fun (ω : Noise) (j : Fin (k + 1)) ↦ ω (i, anc p j)) ⁻¹' (e ⁻¹' (A ×ˢ D)) := by
    ext ω
    change IsAlive N₀ b d ω t (i, p) ↔
      (∑ j : Fin k, ℓ ((ω (i, anc p (j.castSucc : Fin (k + 1)))).1) ≤ t ∧
        t < ∑ j : Fin (k + 1), ℓ ((ω (i, anc p j)).1)) ∧
      ∀ j ∈ (univ : Set (Fin (k + 1))), (ω (i, anc p j)).2 ∈
        (if (j : ℕ) < k then {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} else univ)
    rw [isAlive_iff, and_iff_right hi]
    have hs1 : ∑ j ∈ Finset.range k, lifetime b d ω (i, anc p j) =
        ∑ j : Fin k, ℓ ((ω (i, anc p (j.castSucc : Fin (k + 1)))).1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    have hs2 : ∑ j ∈ Finset.range (k + 1), lifetime b d ω (i, anc p j) =
        ∑ j : Fin (k + 1), ℓ ((ω (i, anc p j)).1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    rw [hs1, hs2]
    have hD' : (∀ j ∈ (univ : Set (Fin (k + 1))), (ω (i, anc p j)).2 ∈
        (if (j : ℕ) < k then {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} else univ)) ↔
        ∀ j < k, Divides b d ω (i, anc p j) := by
      constructor
      · intro h j hj
        have := h ⟨j, by omega⟩ (mem_univ _)
        simp only [hj, ↓reduceIte] at this
        exact this
      · intro h j _
        split_ifs with hj
        · exact h j hj
        · exact mem_univ _
    rw [hD']
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hpi := measurePreserving_arrowProdEquivProdArrow I (I × ℕ) (Fin (k + 1))
    (fun _ ↦ (volume : Measure I)) (fun _ ↦ (volume : Measure I).prod (poissonMeasure m))
  have hArr : (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure I)) A =
      ENNReal.ofReal (Real.exp (-((b + d) * t)) * ((b + d) * t) ^ k / k.factorial) := by
    have hres : (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).map
        (fun (x : ℕ → I) (j : Fin (k + 1)) ↦ x j) =
        Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure I) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ (volume : Measure I))
        (f := fun j : Fin (k + 1) ↦ (j : ℕ)) Fin.val_injective
    rw [← hres, Measure.map_apply (by fun_prop) hAmeas]
    have hpre : (fun (x : ℕ → I) (j : Fin (k + 1)) ↦ x j) ⁻¹' A =
        {x | PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / (b + d))
            k x ≤ t ∧
          t < PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / (b + d))
            (k + 1) x} := by
      ext x
      change (∑ j : Fin k, ℓ (x ((j.castSucc : Fin (k + 1)) : ℕ)) ≤ t ∧
          t < ∑ j : Fin (k + 1), ℓ (x j)) ↔
        (∑ i ∈ Finset.range k, ℓ (x i) ≤ t ∧ t < ∑ i ∈ Finset.range (k + 1), ℓ (x i))
      simp only [Fin.val_castSucc]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ℓ (x i)) k,
        Fin.sum_univ_eq_sum_range (fun i ↦ ℓ (x i)) (k + 1)]
    rw [hpre]
    exact measure_arrival_window hbd ht k
  have hw : ((volume : Measure I).prod (poissonMeasure m))
      {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} = ENNReal.ofReal (b / (b + d)) := by
    rw [show {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} =
        Iio (⟨b / (b + d), hq0, hq1⟩ : I) ×ˢ univ by
        ext w; simp only [mem_prod, mem_Iio, mem_univ, and_true]; exact Iff.rfl
      , Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Iio _]
  have hDval : (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure I).prod (poissonMeasure m)) D
      = ENNReal.ofReal (b / (b + d)) ^ k := by
    rw [Measure.pi_pi, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
      measure_univ, mul_one, hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hevent, hρ.measure_preimage (e.measurable (hAmeas.prod hDmeas)).nullMeasurableSet,
    hpi.measure_preimage_equiv, Measure.prod_prod, hArr, hDval, ← ENNReal.ofReal_pow hq0,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rfl

private theorem noiseLaw_isAlive_of_not_lt (m : ℝ≥0) {N₀ i : ℕ} {b d t : ℝ} (p : List Bool)
    (hi : ¬ i < N₀) : noiseLaw m {ω | IsAlive N₀ b d ω t (i, p)} = 0 := by
  have : {ω | IsAlive N₀ b d ω t (i, p)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ hi (isBorn_lt hω.1.1)
  rw [this, measure_empty]

/-- The daughter-choice lists of length `k`. -/
private def lists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (lists k).image (List.cons false) ∪ (lists k).image (List.cons true)

private theorem mem_lists : ∀ {k : ℕ} {p : List Bool}, p ∈ lists k ↔ p.length = k
  | 0, p => by cases p <;> simp [lists]
  | k + 1, [] => by simp [lists]
  | k + 1, x :: p => by cases x <;> simp [lists, mem_lists]

private theorem disjoint_lists (k : ℕ) :
    Disjoint ((lists k).image (List.cons false)) ((lists k).image (List.cons true)) := by
  rw [Finset.disjoint_left]
  intro a h1 h2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨a', _, h⟩ := Finset.mem_image.1 h2
  simp at h

private theorem sum_lists_one : ∀ k : ℕ, ∑ _p ∈ lists k, (1 : ℝ≥0∞) = ENNReal.ofReal 2 ^ k
  | 0 => by simp [lists]
  | k + 1 => by
      rw [lists, Finset.sum_union (disjoint_lists k),
        Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h),
        Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h), sum_lists_one k, pow_succ,
        ENNReal.ofReal_ofNat]
      ring

private theorem tsum_noiseLaw_isAlive_mul_weight {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbd : 0 < b + d) {t : ℝ} (ht : 0 ≤ t) (m : ℝ≥0) {N₀ i : ℕ} (hi : i < N₀)
    (g : List Bool → ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ k, ∑ p ∈ lists k, g p = ENNReal.ofReal c ^ k) :
    ∑' p : List Bool, noiseLaw m {ω | IsAlive N₀ b d ω t (i, p)} * g p =
      ENNReal.ofReal (Real.exp ((b * c - (b + d)) * t)) := by
  have hfiber : ∀ k, ∑' p : (List.length : List Bool → ℕ) ⁻¹' {k},
        noiseLaw m {ω | IsAlive N₀ b d ω t (i, (p : List Bool))} * g p =
      ENNReal.ofReal (pathProb b d t k * c ^ k) := by
    intro k
    have hs : (List.length ⁻¹' {k} : Set (List Bool)) = ↑(lists k) := by
      ext p
      simp [mem_lists]
    have hterm : ∀ p ∈ lists k, noiseLaw m {ω | IsAlive N₀ b d ω t (i, p)} * g p =
        ENNReal.ofReal (pathProb b d t k) * g p :=
      fun p hp ↦ by rw [noiseLaw_isAlive hb hd hbd ht m hi p, mem_lists.1 hp]
    rw [hs, Finset.tsum_subtype' (lists k) (fun p ↦ noiseLaw m {ω | IsAlive N₀ b d ω t (i, p)} *
        g p), Finset.sum_congr rfl hterm, ← Finset.mul_sum, hg, ← ENNReal.ofReal_pow hc,
      ← ENNReal.ofReal_mul (pathProb_nonneg hb hbd ht k)]
  have hsum : HasSum (fun k ↦ pathProb b d t k * c ^ k)
      (Real.exp ((b * c - (b + d)) * t)) := by
    have hy : 0 ≤ b * t * c := mul_nonneg (mul_nonneg hb ht) hc
    have h := (hasSum_one_poissonMeasure ⟨b * t * c, hy⟩).mul_left
      (Real.exp ((b * c - (b + d)) * t))
    rw [mul_one] at h
    convert h using 2 with k
    change (b / (b + d)) ^ k * (Real.exp (-((b + d) * t)) * ((b + d) * t) ^ k / k.factorial) *
        c ^ k = Real.exp ((b * c - (b + d)) * t) *
          (Real.exp (-(b * t * c)) * (b * t * c) ^ k / k.factorial)
    have hbd' : b + d ≠ 0 := hbd.ne'
    have hyq : b * t * c = b / (b + d) * ((b + d) * t) * c := by
      field_simp
    have hexp : Real.exp ((b * c - (b + d)) * t) * Real.exp (-(b * t * c)) =
        Real.exp (-((b + d) * t)) := by
      rw [← Real.exp_add]
      ring_nf
    have hpow : (b / (b + d)) ^ k * ((b + d) * t) ^ k * c ^ k = (b * t * c) ^ k := by
      rw [← mul_pow, ← mul_pow, ← hyq]
    rw [← hexp, ← hpow]
    ring
  rw [← tsum_fiberwise _ List.length]
  refine (tsum_congr hfiber).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (pathProb_nonneg hb hbd ht k)
    (pow_nonneg hc k)) hsum.summable, hsum.tsum_eq]

private theorem integral_ncard_eq {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {μ : Measure Ω} {s : Ω → Set α} (hs : ∀ a, MeasurableSet {ω | a ∈ s ω}) {v : ℝ}
    (hv : 0 ≤ v) (hsum : ∑' a, μ {ω | a ∈ s ω} = ENNReal.ofReal v) :
    Integrable (fun ω ↦ ((s ω).ncard : ℝ)) μ ∧ ∫ ω, ((s ω).ncard : ℝ) ∂μ = v := by
  have hsm : Measurable s := measurable_set_iff.2 fun a ↦ measurableSet_setOfPred.1 (hs a)
  have henc : ∀ ω, ((s ω).encard : ℝ≥0∞) = ∑' a, {ω | a ∈ s ω}.indicator 1 ω := fun ω ↦ by
    rw [← ENNReal.tsum_set_one]
    exact tsum_subtype (s ω) fun _ ↦ (1 : ℝ≥0∞)
  have hlin : ∫⁻ ω, ((s ω).encard : ℝ≥0∞) ∂μ = ENNReal.ofReal v := by
    simp_rw [henc]
    rw [lintegral_tsum fun a ↦ (measurable_one.indicator (hs a)).aemeasurable]
    simp_rw [lintegral_indicator_one (hs _)]
    exact hsum
  have hmeas : Measurable fun ω ↦ ((s ω).encard : ℝ≥0∞) :=
    Measurable.of_discrete.comp (measurable_encard.comp hsm)
  have hfin : ∀ᵐ ω ∂μ, (s ω).Finite := by
    filter_upwards [ae_lt_top hmeas (by rw [hlin]; exact ENNReal.ofReal_ne_top)] with ω hω
    rw [← ENat.toENNReal_top, ENat.toENNReal_lt] at hω
    exact Set.encard_lt_top_iff.1 hω
  have hcongr : (fun ω ↦ ENNReal.ofReal ((s ω).ncard : ℝ)) =ᵐ[μ]
      fun ω ↦ ((s ω).encard : ℝ≥0∞) := by
    filter_upwards [hfin] with ω hω
    rw [ENNReal.ofReal_natCast, ← hω.cast_ncard_eq, ENat.toENNReal_coe]
  have hm : Measurable fun ω ↦ ((s ω).ncard : ℝ) :=
    measurable_from_nat.comp (measurable_ncard.comp hsm)
  have hint : Integrable (fun ω ↦ ((s ω).ncard : ℝ)) μ := by
    refine (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable
      (by rw [hlin]; exact ENNReal.ofReal_ne_top)).congr ?_
    filter_upwards [hfin] with ω hω
    rw [← hω.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
    hm.aestronglyMeasurable, lintegral_congr_ae hcongr, hlin, ENNReal.toReal_ofReal hv]

/-- **Mean population size of the birth–death tumour.** Let `0 ≤ b`, `0 ≤ d`, `0 < b + d` and
`0 ≤ t`, let `N₀` be the number of founders, and let `m` be any mean of the numbers of new
mutations. Then the population size `Z(t)` is integrable under `noiseLaw m` and its mean is
`E[Z(t)] = N₀ e^{(b - d) t}`.

Source: A. Stein and B. Werner, *On the patterns of genetic intra-tumor heterogeneity before and
after treatment*, Genetics 230 (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>,
PMCID PMC12341898, Theoretical framework, after Eq. (2) (`N(t) = a e^{(b-d)t}`); D. G. Kendall,
*On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948), 1–15. -/
theorem integral_popSize (m : ℝ≥0) {b d t : ℝ} (N₀ : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbd : 0 < b + d) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (popSize N₀ b d t ω : ℝ)) (noiseLaw m) ∧
      ∫ ω, (popSize N₀ b d t ω : ℝ) ∂(noiseLaw m) = N₀ * Real.exp ((b - d) * t) := by
  have hrow : ∀ i, ∑' p : List Bool, noiseLaw m {ω | IsAlive N₀ b d ω t (i, p)} =
      if i < N₀ then ENNReal.ofReal (Real.exp ((b - d) * t)) else 0 := by
    intro i
    split_ifs with hi
    · have h := tsum_noiseLaw_isAlive_mul_weight hb hd hbd ht m hi (fun _ ↦ 1) zero_le_two
        sum_lists_one
      simp only [mul_one] at h
      rw [h]
      congr 2
      ring
    · exact (tsum_congr fun p ↦ noiseLaw_isAlive_of_not_lt m p hi).trans tsum_zero
  have hsum : ∑' c : Cell, noiseLaw m {ω | c ∈ {c | IsAlive N₀ b d ω t c}} =
      ENNReal.ofReal (N₀ * Real.exp ((b - d) * t)) := by
    change ∑' c : Cell, noiseLaw m {ω | IsAlive N₀ b d ω t c} = _
    rw [tsum_prod']
    refine (tsum_congr hrow).trans ?_
    rw [tsum_eq_sum (s := Finset.range N₀) fun i hi ↦ by
        rw [Finset.mem_range] at hi
        simp [hi],
      Finset.sum_ite_of_true fun i hi ↦ Finset.mem_range.1 hi, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  exact integral_ncard_eq (s := fun ω ↦ {c | IsAlive N₀ b d ω t c})
    (fun c ↦ measurableSet_isAlive N₀ b d t c) (by positivity) hsum

end PopulationMean

end Domains.Biology.CancerGenomics.BirthDeathTumourTree
