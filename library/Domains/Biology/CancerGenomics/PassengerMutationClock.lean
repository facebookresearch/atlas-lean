/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcessInterarrival
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Gamma waiting time for passenger mutations along a cell lineage

Follow one cell lineage forward from tumour initiation and measure time in cell divisions along
it. Neutral (passenger) mutations in a sequenced target of `L` base pairs, at a point-mutation
rate `u` per base pair per division, arise along the lineage as a homogeneous Poisson process of
rate `r = u L` per division; mutations present before initiation are neglected. Yachida et al.
(2010, Methods, "Modeling Tumor Evolution") deduce that the number `S_N` of divisions until the
lineage carries `N` passengers is the sum of `N` independent exponential waiting times of mean
`1 / r`, so that it has the Gamma law with shape `N` and scale `1 / r`, mean `N / r` and standard
deviation `√N / r`, and they estimate the elapsed time by `T = (T_gen / r)(N ± √N)`, the mean
plus or minus one standard deviation, for a mean time `T_gen` between divisions. The `N₁`
passengers present in every sample of a patient were acquired on the lineage of a single cell,
the founder of the parental clone, which dates its birth, and the `N₂` passengers of an index
metastasis that the parental clone lacks date the founder of the metastasis.

**The model.** The passenger count along the lineage is a Poisson process `K` of rate `r` in the
sense of `IsPoissonProcess`. Its waiting times, the gaps `PoissonProcess.interarrival K k` between
the times `PoissonProcess.hittingTime K k` at which the lineage first carries `k` passengers, are
i.i.d. exponential of rate `r` (`IsPoissonProcess.iIndepFun_interarrival`,
`IsPoissonProcess.hasLaw_interarrival`), and the moments of the resulting Gamma laws are
`integral_id_gammaMeasure` and `variance_id_gammaMeasure`.

**Clonal founding.** Cells are ordered by ancestry, `a ≤ c` when `a` is `c` or an ancestor of
`c`; the ancestors of each cell form a finite chain, its lineage, and finitely many passengers
arise in each cell. Each passenger `m` arises once, in the cell `origin m`, and is carried by the
descendants of that cell (the infinite-sites assumption); a sample is represented by the cell that
founded it. The founder of the passengers carried by every sample (`sharedPassengers`) is the last
cell, on the lineage of any sample, in which one of them arose (`exists_founder`). On the lineage
of a sampled cell, the founder of the clone of a cell `a` is born when the lineage first carries
the passengers of `a` (`foundingTime`).

## Main definitions

* `passengerRate u L`: the rate `r = u L`.
* `potentialDoublingTime lam Ts LI`: the potential doubling time `T_pot = λ T_s / LI`.
* `sharedPassengers origin samples`: the passengers carried by every sample.
* `foundingTime K origin a`: the time at which the lineage first carries the passengers of `a`.

## Main results

* `gamma_waiting_time`: the exponential waiting times, `S_N` as their sum, its Gamma law, mean and
  standard deviation, the elapsed-time estimate, the founder of the parental clone, the Gamma laws
  of `T₁` and `T₂` with their estimates, and the rate for the source's values.

## References

* S. Yachida, S. Jones, I. Bozic, T. Antal, R. Leary, B. Fu, M. Kamiyama, R. H. Hruban,
  J. R. Eshleman, M. A. Nowak, V. E. Velculescu, K. W. Kinzler, B. Vogelstein,
  C. A. Iacobuzio-Donahue, *Distant metastasis occurs late during the genetic evolution of
  pancreatic cancer*, Nature 467 (2010), 1114–1117, Methods, "Modeling Tumor Evolution".
* J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Biology.CancerGenomics.PassengerMutationClock

open ProbabilityTheory.PoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The passenger clock along a lineage -/

/-- **Passenger mutation rate along a cell lineage.** If $u$ is the point-mutation rate per base
pair per division and $L$ is the number of sequenced base pairs, passenger mutations in the
sequenced target arise along a cell lineage at the rate $r = u \cdot L$ per division.

Source: as defined on the repository page
`gamma-waiting-time-for-passenger-mutations-along-a-cell-lineage.md` in the folder
`passenger-mutation-clocks-for-tumour-evolution/` of `graph/roadmap/Biology/cancer-genomics/`
`cancer-cell-fraction-estimation/tumour-evolution-and-clonal-dynamics/`, which credits [S. Yachida,
S. Jones, I. Bozic, T. Antal, R. Leary, B. Fu, M. Kamiyama, R. H. Hruban, J. R. Eshleman,
M. A. Nowak, V. E. Velculescu, K. W. Kinzler, B. Vogelstein, C. A. Iacobuzio-Donahue, *Distant
metastasis occurs late during the genetic evolution of pancreatic cancer*][yachida2010distant]
(Methods, "Modeling Tumor Evolution" (Gamma law, $r = 31.7\cdot10^6\cdot5\cdot10^{-10}$,
$T_{\mathrm{pot}}=\lambda T_s/\mathrm{LI}$ and $T_1 = (T_{\mathrm{gen}}/r)(N_1 \pm \sqrt{N_1})$))
(not read; unverified). -/
def passengerRate (u : ℝ≥0) (L : ℕ) : ℝ≥0 :=
  u * L

/-- **Potential doubling time.** The potential doubling time of a population with S-phase duration
$T_s$ and S-phase labelling index $\mathrm{LI}$ is $T_{\mathrm{pot}} = \lambda T_s / \mathrm{LI}$,
where $\lambda$ corrects for the non-uniform age distribution of cells through the cycle.

Allowing $\mathrm{LI} = 0$, with value $0$, is introduced here; positive labelling indices are the
intended ones.

Source: as defined on the repository page
`gamma-waiting-time-for-passenger-mutations-along-a-cell-lineage.md` in the folder
`passenger-mutation-clocks-for-tumour-evolution/` of `graph/roadmap/Biology/cancer-genomics/`
`cancer-cell-fraction-estimation/tumour-evolution-and-clonal-dynamics/`, which credits [S. Yachida,
S. Jones, I. Bozic, T. Antal, R. Leary, B. Fu, M. Kamiyama, R. H. Hruban, J. R. Eshleman,
M. A. Nowak, V. E. Velculescu, K. W. Kinzler, B. Vogelstein, C. A. Iacobuzio-Donahue, *Distant
metastasis occurs late during the genetic evolution of pancreatic cancer*][yachida2010distant]
(Methods, "Modeling Tumor Evolution" (Gamma law, $r = 31.7\cdot10^6\cdot5\cdot10^{-10}$,
$T_{\mathrm{pot}}=\lambda T_s/\mathrm{LI}$ and $T_1 = (T_{\mathrm{gen}}/r)(N_1 \pm \sqrt{N_1})$))
(not read; unverified). -/
noncomputable def potentialDoublingTime (lam Ts LI : ℝ) : ℝ :=
  lam * Ts / LI

-- A random number of divisions with the Gamma law of shape `n ≥ 1` and rate `r > 0`, converted
-- into time at `T_gen > 0` per division, has mean `(T_gen / r) n` and standard deviation
-- `(T_gen / r) √n`.
lemma elapsed_mean_sub_add_sd {X : Ω → ℝ} {n : ℕ} {r : ℝ} (hX : HasLaw X (gammaMeasure n r) P)
    (hn : 1 ≤ n) (hr : 0 < r) {Tgen : ℝ} (hT : 0 < Tgen) :
    (∫ ω, Tgen * X ω ∂P) - √(variance (fun ω ↦ Tgen * X ω) P) = Tgen / r * (n - √n) ∧
      (∫ ω, Tgen * X ω ∂P) + √(variance (fun ω ↦ Tgen * X ω) P) = Tgen / r * (n + √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean : ∫ ω, Tgen * X ω ∂P = Tgen / r * n := by
    rw [integral_const_mul, hX.integral_eq, integral_id_gammaMeasure hn' hr]
    ring
  have hsd : √(variance (fun ω ↦ Tgen * X ω) P) = Tgen / r * √n := by
    rw [variance_const_mul, hX.variance_eq, variance_id_gammaMeasure hn' hr,
      show Tgen ^ 2 * (n / r ^ 2) = (Tgen / r) ^ 2 * n by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hT hr).le]
  rw [hmean, hsd]
  constructor <;> ring

-- The sum of `n ≥ 1` consecutive waiting times of a Poisson process of rate `r > 0`, from the
-- `k`-th on, has the Gamma law of shape `n` and rate `r`.
lemma hasLaw_hittingTime_sub {K : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hK : IsPoissonProcess K r P)
    (hr : 0 < r) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ (hittingTime K (k + n) ω : ℝ) - hittingTime K k ω) (gammaMeasure n r) P := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h := hasLaw_arrivalTime hr (fun i ↦ hK.hasLaw_interarrival hr (k + i))
    ((hK.iIndepFun_interarrival hr).precomp (add_right_injective k)) n
  have e : arrivalTime (fun i ↦ interarrival K (k + i)) (n + 1) =
      fun ω ↦ (hittingTime K (k + (n + 1)) ω : ℝ) - hittingTime K k ω := by
    funext ω
    rw [← arrivalTime_interarrival K (k + (n + 1)) ω, ← arrivalTime_interarrival K k ω]
    simp only [arrivalTime]
    rw [Finset.sum_range_add (fun i ↦ interarrival K i ω) k (n + 1)]
    ring
  rw [e] at h
  rwa [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]

/-! ### Clonal founding -/

/-- **Passengers present in every sample.** The passenger mutations shared by a set of samples of
one patient are those present in every sample.

Here cells are ordered by ancestry, with $a \le c$ when $a$ is $c$ or an ancestor of $c$; each
passenger $m$ arises once, in the cell $\mathrm{origin}(m)$, and is carried by the cells $c$ with
$\mathrm{origin}(m) \le c$; and a sample is represented by the cell that founded it. For an empty
set of samples every passenger counts. This Lean form is introduced here.

Source: as defined on the repository page
`gamma-waiting-time-for-passenger-mutations-along-a-cell-lineage.md` in the folder
`passenger-mutation-clocks-for-tumour-evolution/` of `graph/roadmap/Biology/cancer-genomics/`
`cancer-cell-fraction-estimation/tumour-evolution-and-clonal-dynamics/`, which credits [S. Yachida,
S. Jones, I. Bozic, T. Antal, R. Leary, B. Fu, M. Kamiyama, R. H. Hruban, J. R. Eshleman,
M. A. Nowak, V. E. Velculescu, K. W. Kinzler, B. Vogelstein, C. A. Iacobuzio-Donahue, *Distant
metastasis occurs late during the genetic evolution of pancreatic cancer*][yachida2010distant]
(Methods, "Modeling Tumor Evolution" (Gamma law, $r = 31.7\cdot10^6\cdot5\cdot10^{-10}$,
$T_{\mathrm{pot}}=\lambda T_s/\mathrm{LI}$ and $T_1 = (T_{\mathrm{gen}}/r)(N_1 \pm \sqrt{N_1})$))
(not read; unverified). -/
def sharedPassengers {C M : Type*} [LE C] (origin : M → C) (samples : Set C) : Set M :=
  {m | ∀ c ∈ samples, origin m ≤ c}

/-- **Birth time of the founder of a clone.** Measure time in divisions along a cell lineage
followed from tumour initiation. The founder of the clone of a cell $a$ on the lineage is born at
the first time at which the lineage carries all the passengers of $a$; for the founder of the
parental clone, this is the interval $T_1$ from initiation to the birth of that founder.

Here $K$ is the passenger clock of a lineage through $a$, counting the passengers that the lineage
has acquired after initiation, and the birth time is the infimum of the times $s$ with
$K(s) \ge N$, where $N$ is the number of passengers carried by $a$; it is $0$ if $K$ never reaches
$N$. This Lean form is introduced here.

Source: as defined on the repository page
`gamma-waiting-time-for-passenger-mutations-along-a-cell-lineage.md` in the folder
`passenger-mutation-clocks-for-tumour-evolution/` of `graph/roadmap/Biology/cancer-genomics/`
`cancer-cell-fraction-estimation/tumour-evolution-and-clonal-dynamics/`, which credits [S. Yachida,
S. Jones, I. Bozic, T. Antal, R. Leary, B. Fu, M. Kamiyama, R. H. Hruban, J. R. Eshleman,
M. A. Nowak, V. E. Velculescu, K. W. Kinzler, B. Vogelstein, C. A. Iacobuzio-Donahue, *Distant
metastasis occurs late during the genetic evolution of pancreatic cancer*][yachida2010distant]
(Methods, "Modeling Tumor Evolution" (Gamma law, $r = 31.7\cdot10^6\cdot5\cdot10^{-10}$,
$T_{\mathrm{pot}}=\lambda T_s/\mathrm{LI}$ and $T_1 = (T_{\mathrm{gen}}/r)(N_1 \pm \sqrt{N_1})$))
(not read; unverified). -/
noncomputable def foundingTime {C M : Type*} [LE C] (K : ℝ≥0 → Ω → ℕ) (origin : M → C) (a : C)
    (ω : Ω) : ℝ≥0 :=
  hittingTime K {m | origin m ≤ a}.ncard ω

-- The founder of the passengers shared by a nonempty set of samples, in a genealogy whose cells
-- have finite chains of ancestors.
lemma exists_founder {C M : Type*} [PartialOrder C] (hchain : ∀ c : C, IsChain (· ≤ ·) (Iic c))
    (hfin : ∀ c : C, (Iic c).Finite) {origin : M → C} {samples : Set C} (hs : samples.Nonempty)
    (hS : (sharedPassengers origin samples).Nonempty) :
    ∃ f : C, (∀ c ∈ samples, f ≤ c) ∧
      (∀ m, origin m ≤ f ↔ m ∈ sharedPassengers origin samples) ∧
      (∀ c, (∀ m ∈ sharedPassengers origin samples, origin m ≤ c) ↔ f ≤ c) ∧
      (∃ m ∈ sharedPassengers origin samples, origin m = f) ∧
      ∀ c ∈ samples, ∀ m, (origin m ≤ c ∧ ¬origin m ≤ f) ↔ (f < origin m ∧ origin m ≤ c) := by
  obtain ⟨c₀, hc₀⟩ := hs
  set S := sharedPassengers origin samples with hS_def
  have hsub : origin '' S ⊆ Iic c₀ := by
    rintro _ ⟨m, hm, rfl⟩
    exact hm c₀ hc₀
  obtain ⟨_, ⟨m₀, hm₀, rfl⟩, hmax⟩ := ((hfin c₀).subset hsub).exists_maximal (hS.image origin)
  have hgreatest : ∀ m ∈ S, origin m ≤ origin m₀ := fun m hm ↦
    ((hchain c₀).total (hsub ⟨m, hm, rfl⟩) (hsub ⟨m₀, hm₀, rfl⟩)).elim id
      fun hle ↦ hmax ⟨m, hm, rfl⟩ hle
  have hbelow : ∀ c ∈ samples, origin m₀ ≤ c := fun c hc ↦ hm₀ c hc
  refine ⟨origin m₀, hbelow, fun m ↦ ⟨fun hm c hc ↦ hm.trans (hbelow c hc), hgreatest m⟩,
    fun c ↦ ⟨fun hc ↦ hc m₀ hm₀, fun hc m hm ↦ (hgreatest m hm).trans hc⟩, ⟨m₀, hm₀, rfl⟩,
    fun c hc m ↦ ⟨fun ⟨hmc, hmf⟩ ↦ ⟨?_, hmc⟩, fun ⟨hfm, hmc⟩ ↦ ⟨hmc, not_le_of_gt hfm⟩⟩⟩
  rcases (hchain c).total (show origin m₀ ∈ Iic c from hbelow c hc)
    (show origin m ∈ Iic c from hmc) with hle | hle
  · exact lt_of_le_of_ne hle fun heq ↦ hmf heq.ge
  · exact absurd hle hmf

-- In a genealogy with finite lineages and finitely many passengers per cell, each cell carries
-- finitely many passengers.
lemma finite_carried {C M : Type*} [PartialOrder C] (hfin : ∀ c : C, (Iic c).Finite)
    {origin : M → C} (hpass : ∀ c : C, {m | origin m = c}.Finite) (a : C) :
    {m | origin m ≤ a}.Finite :=
  ((hfin a).biUnion fun b _ ↦ hpass b).subset fun m hm ↦ mem_biUnion (x := origin m) hm rfl

/-! ### The source's rate -/

-- `u = 5 × 10⁻¹⁰` and `L = 31.7 × 10⁶` give `r = 0.01585`, which is `0.016` to three decimals.
private lemma passengerRate_source :
    (passengerRate 5e-10 31700000 : ℝ) = 0.01585 ∧
      |(passengerRate 5e-10 31700000 : ℝ) - 0.016| < 0.0005 := by
  have h : (passengerRate 5e-10 31700000 : ℝ) = 0.01585 := by
    simp only [passengerRate, NNReal.coe_mul, NNReal.coe_natCast]
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

/-! ### The main theorem -/

/-- **Gamma waiting time for passenger mutations along a cell lineage.**

Measure time in divisions along a cell lineage followed from tumour initiation. Passengers in a
sequenced target of `L ≥ 1` base pairs arise at a point-mutation rate `u > 0` per base pair per
division, so that the number `K s` of passengers that the lineage acquires in its first `s`
divisions after initiation is a homogeneous Poisson process of rate `r = u L`
(`IsPoissonProcess`). Write `S_N` for the time at which the lineage first carries `N` passengers
(`PoissonProcess.hittingTime K N`, the infimum of the times `s` with `K s ≥ N`), and
`τ k = S_{k+1} - S_k` (`PoissonProcess.interarrival K k`) for the waiting times. Then:

* the waiting times `τ 0, τ 1, …` are independent and exponential with rate `r`, each of mean
  `1 / r`;
* for every `N ≥ 1`, `S_N = τ 0 + ⋯ + τ (N - 1)` is the sum of `N` of them; `S_N` has the Gamma
  law with shape `N` and scale `1 / r` (`gammaMeasure N r`, of rate `r`); `E[S_N] = N / r` and
  `sd(S_N) = √Var(S_N) = √N / r`;
* for every mean time `T_gen > 0` between successive divisions, the elapsed time `T_gen S_N` has
  mean minus one standard deviation `(T_gen / r)(N - √N)` and mean plus one standard deviation
  `(T_gen / r)(N + √N)`: this is the estimate `T = (T_gen / r)(N ± √N)`. It holds in particular
  for `T_gen = T_pot = λ T_s / LI` (`potentialDoublingTime`), the potential doubling time of a
  population with S-phase duration `T_s > 0` and S-phase labelling index `LI > 0`, where the
  factor `λ > 0` corrects for the non-uniform age distribution of cells through the cycle.

For clonal founding, let the cells form a genealogy: a partial order `≤`, where `a ≤ b` when `a`
is `b` or an ancestor of `b`, in which the ancestors of each cell form a finite chain. Finitely
many passengers arise in each cell; each passenger `m` arose in the cell `origin m` and is carried
by the cells `b` with `origin m ≤ b`. Let `samples` be a set of cells, each the founder of a
sampled clone, let `c` be one of them, the founder of the index metastasis, and let `K` be the
passenger count along the lineage of `c`. Suppose some passenger is carried by every sampled cell,
and let `N₁` be the number of these shared passengers (`sharedPassengers origin samples`). Then
there is a cell `f`, the founder of the parental clone, such that:

* `f` is `a` or an ancestor of `a` for every sampled cell `a`;
* the passengers carried by `f` are exactly the shared ones;
* the cells carrying every shared passenger are `f` and its descendants;
* one of the shared passengers arose in `f`;
* for every sampled cell `a`, the passengers carried by `a` but not by `f` are those that arose in
  a cell `b` with `f < b ≤ a`, on the lineage of `a` after `f`;
* `N₁ ≥ 1`, and the time at which the lineage of `c` first carries the passengers of `f`
  (`foundingTime K origin f`, the birth of `f`) is `S_{N₁}`; it has the Gamma law with shape `N₁`
  and rate `r`, and for every `T_gen > 0` the interval `T₁ = T_gen S_{N₁}` from initiation to the
  birth of `f` has mean minus and plus one standard deviation `(T_gen / r)(N₁ ∓ √N₁)`;
* if `c` carries `N₂ ≥ 1` passengers that `f` does not carry (`origin m ≤ c` but not
  `origin m ≤ f`), the interval from the birth of `f` to the time at which the lineage of `c` first
  carries the passengers of `c` (the birth of the founder of the clone of `c`) is
  `S_{N₁ + N₂} - S_{N₁}`; it has the Gamma law with shape `N₂` and rate `r`, and for every
  `T_gen > 0` the interval `T₂ = T_gen (S_{N₁ + N₂} - S_{N₁})` has mean minus and plus one
  standard deviation `(T_gen / r)(N₂ ∓ √N₂)`.

Finally, `u = 5 × 10⁻¹⁰` and `L = 31.7 × 10⁶` give `r = 0.01585`, and `|r - 0.016| < 0.0005`,
so `r ≈ 0.016` to three decimal places.

Source: S. Yachida et al., *Distant metastasis occurs late during the genetic evolution of
pancreatic cancer*, Nature 467 (2010), 1114–1117, Methods, "Modeling Tumor Evolution". -/
theorem gamma_waiting_time {u : ℝ≥0} {L : ℕ} {K : ℝ≥0 → Ω → ℕ} (hu : 0 < u) (hL : 0 < L)
    (hK : IsPoissonProcess K (passengerRate u L) P) {C M : Type*} [PartialOrder C]
    {origin : M → C} {samples : Set C} {c : C} (hchain : ∀ a : C, IsChain (· ≤ ·) (Iic a))
    (hfin : ∀ a : C, (Iic a).Finite) (hpass : ∀ a : C, {m | origin m = a}.Finite)
    (hc : c ∈ samples) (hS : (sharedPassengers origin samples).Nonempty) :
    (iIndepFun (interarrival K) P ∧
      ∀ k, HasLaw (interarrival K k) (expMeasure (passengerRate u L)) P ∧
        ∫ ω, interarrival K k ω ∂P = 1 / passengerRate u L) ∧
    (∀ N : ℕ, 1 ≤ N →
      (∀ ω, (hittingTime K N ω : ℝ) = ∑ k ∈ Finset.range N, interarrival K k ω) ∧
      HasLaw (fun ω ↦ (hittingTime K N ω : ℝ)) (gammaMeasure N (passengerRate u L)) P ∧
      ∫ ω, (hittingTime K N ω : ℝ) ∂P = N / passengerRate u L ∧
      √(variance (fun ω ↦ (hittingTime K N ω : ℝ)) P) = √N / passengerRate u L ∧
      (∀ Tgen : ℝ, 0 < Tgen →
        (∫ ω, Tgen * hittingTime K N ω ∂P) -
            √(variance (fun ω ↦ Tgen * hittingTime K N ω) P) =
          Tgen / passengerRate u L * (N - √N) ∧
        (∫ ω, Tgen * hittingTime K N ω ∂P) +
            √(variance (fun ω ↦ Tgen * hittingTime K N ω) P) =
          Tgen / passengerRate u L * (N + √N)) ∧
      ∀ lam Ts LI : ℝ, 0 < lam → 0 < Ts → 0 < LI →
        (∫ ω, potentialDoublingTime lam Ts LI * hittingTime K N ω ∂P) -
            √(variance (fun ω ↦ potentialDoublingTime lam Ts LI * hittingTime K N ω) P) =
          potentialDoublingTime lam Ts LI / passengerRate u L * (N - √N) ∧
        (∫ ω, potentialDoublingTime lam Ts LI * hittingTime K N ω ∂P) +
            √(variance (fun ω ↦ potentialDoublingTime lam Ts LI * hittingTime K N ω) P) =
          potentialDoublingTime lam Ts LI / passengerRate u L * (N + √N)) ∧
    (∃ f : C, (∀ a ∈ samples, f ≤ a) ∧
      (∀ m, origin m ≤ f ↔ m ∈ sharedPassengers origin samples) ∧
      (∀ a, (∀ m ∈ sharedPassengers origin samples, origin m ≤ a) ↔ f ≤ a) ∧
      (∃ m ∈ sharedPassengers origin samples, origin m = f) ∧
      (∀ a ∈ samples, ∀ m, (origin m ≤ a ∧ ¬origin m ≤ f) ↔ (f < origin m ∧ origin m ≤ a)) ∧
      1 ≤ (sharedPassengers origin samples).ncard ∧
      foundingTime K origin f = hittingTime K (sharedPassengers origin samples).ncard ∧
      HasLaw (fun ω ↦ (foundingTime K origin f ω : ℝ))
        (gammaMeasure (sharedPassengers origin samples).ncard (passengerRate u L)) P ∧
      (∀ Tgen : ℝ, 0 < Tgen →
        (∫ ω, Tgen * foundingTime K origin f ω ∂P) -
            √(variance (fun ω ↦ Tgen * foundingTime K origin f ω) P) =
          Tgen / passengerRate u L * ((sharedPassengers origin samples).ncard -
            √(sharedPassengers origin samples).ncard) ∧
        (∫ ω, Tgen * foundingTime K origin f ω ∂P) +
            √(variance (fun ω ↦ Tgen * foundingTime K origin f ω) P) =
          Tgen / passengerRate u L * ((sharedPassengers origin samples).ncard +
            √(sharedPassengers origin samples).ncard)) ∧
      (1 ≤ {m | origin m ≤ c ∧ ¬origin m ≤ f}.ncard →
        (fun ω ↦ (foundingTime K origin c ω : ℝ) - foundingTime K origin f ω) =
          (fun ω ↦ (hittingTime K ((sharedPassengers origin samples).ncard +
            {m | origin m ≤ c ∧ ¬origin m ≤ f}.ncard) ω : ℝ) -
            hittingTime K (sharedPassengers origin samples).ncard ω) ∧
        HasLaw (fun ω ↦ (foundingTime K origin c ω : ℝ) - foundingTime K origin f ω)
          (gammaMeasure {m | origin m ≤ c ∧ ¬origin m ≤ f}.ncard (passengerRate u L)) P ∧
        ∀ Tgen : ℝ, 0 < Tgen →
          (∫ ω, Tgen * ((foundingTime K origin c ω : ℝ) - foundingTime K origin f ω) ∂P) -
              √(variance (fun ω ↦ Tgen * ((foundingTime K origin c ω : ℝ) -
                foundingTime K origin f ω)) P) =
            Tgen / passengerRate u L * ({m | origin m ≤ c ∧ ¬origin m ≤ f}.ncard -
              √{m | origin m ≤ c ∧ ¬origin m ≤ f}.ncard) ∧
          (∫ ω, Tgen * ((foundingTime K origin c ω : ℝ) - foundingTime K origin f ω) ∂P) +
              √(variance (fun ω ↦ Tgen * ((foundingTime K origin c ω : ℝ) -
                foundingTime K origin f ω)) P) =
            Tgen / passengerRate u L * ({m | origin m ≤ c ∧ ¬origin m ≤ f}.ncard +
              √{m | origin m ≤ c ∧ ¬origin m ≤ f}.ncard))) ∧
    (passengerRate 5e-10 31700000 : ℝ) = 0.01585 ∧
      |(passengerRate 5e-10 31700000 : ℝ) - 0.016| < 0.0005 := by
  have hr : 0 < passengerRate u L := mul_pos hu (Nat.cast_pos.2 hL)
  have hr' : (0 : ℝ) < passengerRate u L := NNReal.coe_pos.mpr hr
  -- The Gamma law of `S_N`.
  have hlaw : ∀ N : ℕ, 1 ≤ N →
      HasLaw (fun ω ↦ (hittingTime K N ω : ℝ)) (gammaMeasure N (passengerRate u L)) P := by
    intro N hN
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    exact hK.hasLaw_hittingTime hr n
  refine ⟨⟨hK.iIndepFun_interarrival hr, fun k ↦ ⟨hK.hasLaw_interarrival hr k, ?_⟩⟩,
    fun N hN ↦ ⟨fun ω ↦ (arrivalTime_interarrival K N ω).symm, hlaw N hN, ?_, ?_,
      fun Tgen hT ↦ elapsed_mean_sub_add_sd (hlaw N hN) hN hr' hT,
      fun lam Ts LI hlam hTs hLI ↦ elapsed_mean_sub_add_sd (hlaw N hN) hN hr'
        (div_pos (mul_pos hlam hTs) hLI)⟩, ?_, passengerRate_source⟩
  · rw [(hK.hasLaw_interarrival hr k).integral_eq, integral_id_expMeasure hr', one_div]
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [(hlaw N hN).integral_eq, integral_id_gammaMeasure hN' hr']
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [(hlaw N hN).variance_eq, variance_id_gammaMeasure hN' hr', Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq hr'.le]
  -- Clonal founding.
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := exists_founder hchain hfin ⟨c, hc⟩ hS
  set S := sharedPassengers origin samples with hS_def
  have hcarried_f : {m | origin m ≤ f} = S := Set.ext hf2
  have hSfin : S.Finite := (finite_carried hfin hpass c).subset fun m hm ↦ hm c hc
  have hN₁ : 1 ≤ S.ncard := Nat.one_le_iff_ne_zero.2 (Set.ncard_pos hSfin |>.2 hS).ne'
  have hfound_f : foundingTime K origin f = hittingTime K S.ncard := by
    funext ω
    simp only [foundingTime, hcarried_f]
  refine ⟨f, hf1, hf2, hf3, hf4, hf5, hN₁, hfound_f, by rw [hfound_f]; exact hlaw _ hN₁,
    fun Tgen hT ↦ by rw [hfound_f]; exact elapsed_mean_sub_add_sd (hlaw _ hN₁) hN₁ hr' hT,
    fun hN₂ ↦ ?_⟩
  set D := {m | origin m ≤ c ∧ ¬origin m ≤ f} with hD
  have hcarried_c : {m | origin m ≤ c} = S ∪ D := by
    ext m
    simp only [mem_ofPred_eq, mem_union, hD, ← hf2]
    constructor
    · intro h
      by_cases hmf : origin m ≤ f
      · exact Or.inl hmf
      · exact Or.inr ⟨h, hmf⟩
    · rintro (h | h)
      · exact h.trans (hf1 c hc)
      · exact h.1
  have hdisj : Disjoint S D := by
    rw [Set.disjoint_left]
    intro m hmS hmD
    exact hmD.2 ((hf2 m).2 hmS)
  have hDfin : D.Finite := (finite_carried hfin hpass c).subset fun m hm ↦ hm.1
  have hfound_c : foundingTime K origin c = hittingTime K (S.ncard + D.ncard) := by
    funext ω
    simp only [foundingTime, hcarried_c, Set.ncard_union_eq hdisj hSfin hDfin]
  have hX : (fun ω ↦ (foundingTime K origin c ω : ℝ) - foundingTime K origin f ω) =
      fun ω ↦ (hittingTime K (S.ncard + D.ncard) ω : ℝ) - hittingTime K S.ncard ω := by
    rw [hfound_c, hfound_f]
  have hlawX := hasLaw_hittingTime_sub hK hr S.ncard hN₂
  rw [← hX] at hlawX
  exact ⟨hX, hlawX, fun Tgen hT ↦ elapsed_mean_sub_add_sd hlawX hN₂ hr' hT⟩

end Domains.Biology.CancerGenomics.PassengerMutationClock
