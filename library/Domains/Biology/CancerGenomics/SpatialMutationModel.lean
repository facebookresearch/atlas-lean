/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Analysis.InnerProductSpace.DirichletSpectrum
public import MathlibExt.Probability.Process.PoissonPointProcess

/-!
# A spatial mutation model with increasing mutation rates

Chao and Schweinsberg study the following continuum model of a tissue that acquires mutations.
Cells are the points of the torus `𝒯 = (ℝ mod L)ᵈ` of volume `N = Lᵈ`, all of type `0` at time
`0`. For each `k ≥ 1`, potential type-`k` mutations are the points of a Poisson point process
`Π_k` on `𝒯 × [0, ∞)` with intensity `μ_k` per unit volume and time, the processes
`Π_1, Π_2, …` being independent. A point `(y, s) ∈ Π_k` at a site `y` of type `k - 1` is a
type-`k` mutation, which spreads as a ball growing at speed `α`. Here the set `ψ_k(t)` of sites
of type at least `k` at time `t` is defined recursively by

  `ψ_0(t) = 𝒯`, `ψ_k(t) = {x | ∃ (y, s) ∈ Π_k, s ≤ t, y ∈ ψ_{k-1}(s), |x - y| ≤ α (t - s)}`,

and `σ_k = inf {t > 0 | |ψ_k(t)| > 0}`. All parameters depend on `N`, and the limits are taken
as `N → ∞`.

This file sets up the model and proves its deterministic part: the geometry of the torus, the
growth of the mutant regions, the algebra of the time scales `β_k` and `κ_j`, and the integrals
behind the limit laws. The slow-mutation limit is proved in
`Domains.Biology.CancerGenomics.SpatialMutationSlow`. The other five limit theorems are stated in
`WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted`.

## Main definitions

* `cube d L`, `torusDist L x y`: the cube `[0, L)ᵈ` representing `𝒯` and the torus distance
  `√(∑ᵢ d_L(xᵢ, yᵢ)²)`.
* `typeAtLeast L α pts k t`: the region `ψ_k(t)` built from mutation events `pts`;
  `firstTime L α pts k`: the time `σ_k`; `firstSite`, `mutationDistance`: the site of the first
  type-`k` mutation and the distance `D_{i,j}` between first mutations.
* `IsMutationProcess`, `IsSpatialMutationModel`: independent Poisson mutation processes;
  `waitingTime`, `firstMutationDistance`: `σ_k` and `D_{i,j}` of a sample.
* `MuchLess`, `MuchGreater`, `AsympLE`, `AsympIncreasing`: the asymptotic relations `≪`, `≫`,
  `≲` and the standing assumption `μ_1 ≲ μ_2 ≲ ⋯`.
* `beta`, `kappa`: the time scales `β_k`, `κ_j`; `fillingThreshold`, `sweepThreshold`,
  `nucleationThreshold`, `nucleationSet`: the thresholds that separate the regimes.
* `volumeApprox`: the deterministic volumes `v_j(t)`; `nucleationLimit`, `radiusCDF`: the limit
  laws of the waiting time and of the distance between mutations. All three use the volume `γ_d`
  of the open unit ball of `ℝᵈ`, which is `EuclideanLaplacian.unitBallVolume d`.

## Main results

* `torusDist_eq`, `isGreatest_torusDist`, `torusDist_zero_half`: the distance formula and the
  maximal distance `√d L / 2`, attained by the sites `0` and `(L/2, …, L/2)`;
  `typeAtLeast_eq_cube`: a type-`k` mutation fills the torus within time `√d L / (2 α)`;
  `typeAtLeast_succ_subset`, `typeAtLeast_mono`, `firstTime_le_firstTime_succ`.
* `muchLess_nucleationThreshold_iff` (Lemma 2 of the source) and `mem_nucleationSet_of_le`
  (equation (8)).
* `volumeApprox_eq`: the closed form of `v_j`; `exp_neg_integral_beta`: the nucleation exponent
  on the time scale `β_k`; `integral_ballRate_kappa`: the single-ball exponent on the time scale
  `κ_j`.
* `integral_radiusDensity`, `tendsto_radiusCDF_atTop`: the distance law has total mass `1`.

## References

* B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
  J. Appl. Probab. 60(4) (2023) 1157–1180, <https://doi.org/10.1017/jpr.2022.120>; numbering as
  in arXiv:2108.09590v1.
* J. Foo, K. Leder and J. Schweinsberg, "Mutation timing in a spatial model of evolution",
  Stochastic Process. Appl. 130 (2020) 6388–6413.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Nat
open EuclideanLaplacian (unitBallVolume)

namespace Domains.Biology.CancerGenomics.SpatialMutationModel

variable {d : ℕ}

/-! ### The torus -/

/-- **Space-time points.** A point `(x, t)` pairs a site `x ∈ ℝᵈ` with a time `t ∈ ℝ`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
abbrev SpaceTime (d : ℕ) : Type := (Fin d → ℝ) × ℝ

/-- **Fundamental cube of the torus.** The sites of the torus `(ℝ mod L)ᵈ` are represented by
the cube `[0, L)ᵈ`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
def cube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Ico 0 L

/-- **Torus distance.** For sites `x, y ∈ ℝᵈ`, the `ℓ²` distance between the classes
`(xᵢ mod L)ᵢ` and `(yᵢ mod L)ᵢ` in the product `PiLp 2` of `d` copies of `AddCircle L`, that is
`√(∑ᵢ d_L(xᵢ, yᵢ)²)` with `d_L(a, b)` the norm of the class of `a - b` in `AddCircle L`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
noncomputable def torusDist (L : ℝ) (x y : Fin d → ℝ) : ℝ :=
  dist (WithLp.toLp 2 fun i => (x i : AddCircle L) : PiLp 2 fun _ : Fin d => AddCircle L)
    (WithLp.toLp 2 fun i => (y i : AddCircle L))

/-- **Torus distance formula.** `torusDist L x y = √(∑ᵢ ‖xᵢ - yᵢ‖²)`, the norms taken in
`AddCircle L`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
theorem torusDist_eq (L : ℝ) (x y : Fin d → ℝ) :
    torusDist L x y = √(∑ i, ‖((x i - y i : ℝ) : AddCircle L)‖ ^ 2) := by
  rw [torusDist, PiLp.dist_eq_of_L2]
  simp [dist_eq_norm]

/-- **The torus distance satisfies the triangle inequality.** For all sites `x, y, z`,
`torusDist L x z ≤ torusDist L x y + torusDist L y z`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
theorem torusDist_triangle (L : ℝ) (x y z : Fin d → ℝ) :
    torusDist L x z ≤ torusDist L x y + torusDist L y z :=
  dist_triangle _ _ _

/- `√(∑ᵢ (L/2)²) = √d L / 2`, the sum over `d` coordinates. -/
private theorem sqrt_sum_half_sq {L : ℝ} (hL : 0 < L) :
    √(∑ _i : Fin d, (L / 2) ^ 2) = √d * L / 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- **Torus distance from `0` to `(L/2, …, L/2)`.** For `L > 0`, the sites `0` and
`(L/2, …, L/2)` are at torus distance `√d L / 2`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3, equation (12). -/
theorem torusDist_zero_half {L : ℝ} (hL : 0 < L) :
    torusDist L 0 (fun _ : Fin d => L / 2) = √d * L / 2 := by
  rw [torusDist_eq, ← sqrt_sum_half_sq hL]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, zero_sub, AddCircle.coe_neg, norm_neg, AddCircle.norm_half_period_eq,
    abs_of_pos hL]

/-- **Maximal distance on the torus** (equation (12) of the source). For `L > 0`, every two sites
of the cube `[0, L)ᵈ` are at torus distance at most `√d L / 2`, and two sites of the cube are at
exactly this distance.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3, equation (12). -/
theorem isGreatest_torusDist {L : ℝ} (hL : 0 < L) :
    IsGreatest {r | ∃ x ∈ cube d L, ∃ y ∈ cube d L, torusDist L x y = r} (√d * L / 2) := by
  constructor
  · refine ⟨0, fun i _ => ⟨le_rfl, hL⟩, fun _ => L / 2,
      fun i _ => ⟨by positivity, by linarith⟩, ?_⟩
    exact torusDist_zero_half hL
  · rintro r ⟨x, -, y, -, rfl⟩
    rw [torusDist_eq, ← sqrt_sum_half_sq hL]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have h := AddCircle.norm_le_half_period L (x := ((x i - y i : ℝ) : AddCircle L)) hL.ne'
    rw [abs_of_pos hL] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **Torus distances are at most `√d L / 2`.** For `L > 0` and sites `x, y` of `[0, L)ᵈ`,
`torusDist L x y ≤ √d L / 2`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3, equation (12). -/
theorem torusDist_le {L : ℝ} (hL : 0 < L) {x y : Fin d → ℝ} (hx : x ∈ cube d L)
    (hy : y ∈ cube d L) : torusDist L x y ≤ √d * L / 2 :=
  (isGreatest_torusDist hL).2 ⟨x, hx, y, hy, rfl⟩

/-! ### Growth of the mutant regions -/

/-- **Sites of type at least `k`.** For mutation events `pts i ⊆ ℝᵈ × ℝ` of each type `i`, a
spread speed `α` and a time `t`, the region `ψ_k(t)`: `ψ_0(t)` is the cube `[0, L)ᵈ`, and
`ψ_{k+1}(t)` is the set of sites `x` of the cube with an event `(y, s) ∈ pts (k + 1)` such that
`s ≤ t`, `y ∈ ψ_k(s)` and `torusDist L x y ≤ α (t - s)`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Sections 1 and 3. -/
def typeAtLeast (L α : ℝ) (pts : ℕ → Set (SpaceTime d)) : ℕ → ℝ → Set (Fin d → ℝ)
  | 0, _ => cube d L
  | k + 1, t => {x | x ∈ cube d L ∧ ∃ p ∈ pts (k + 1), p.2 ≤ t ∧
      p.1 ∈ typeAtLeast L α pts k p.2 ∧ torusDist L x p.1 ≤ α * (t - p.2)}

/-- **First time of type `k`.** `σ_k = sInf {t | t > 0 ∧ |ψ_k(t)| > 0}`, where `|·|` is Lebesgue
measure on `ℝᵈ` and `ψ_k = typeAtLeast L α pts k`; Lean's `sInf ∅ = 0` gives `0` when no
such `t` exists.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
noncomputable def firstTime (L α : ℝ) (pts : ℕ → Set (SpaceTime d)) (k : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L α pts k t)}

/-- **Site of the first type-`k` mutation.** A site `y` with `(y, σ_k) ∈ pts k` and
`y ∈ ψ_{k-1}(σ_k)`, chosen by Hilbert's `ε` operator (`Classical.epsilon`, an arbitrary site
when there is none).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.5. -/
noncomputable def firstSite (L α : ℝ) (pts : ℕ → Set (SpaceTime d)) (k : ℕ) : Fin d → ℝ :=
  Classical.epsilon fun y => (y, firstTime L α pts k) ∈ pts k ∧
    y ∈ typeAtLeast L α pts (k - 1) (firstTime L α pts k)

/-- **Distance between first mutations.** `D_{i,j}` is the torus distance between the sites
`firstSite L α pts i` and `firstSite L α pts j` of the first type-`i` and type-`j` mutations.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.5. -/
noncomputable def mutationDistance (L α : ℝ) (pts : ℕ → Set (SpaceTime d)) (i j : ℕ) : ℝ :=
  torusDist L (firstSite L α pts i) (firstSite L α pts j)

variable {L α : ℝ} {pts : ℕ → Set (SpaceTime d)}

/-- **Mutant regions lie in the torus.** `ψ_k(t)` is contained in the cube `[0, L)ᵈ`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
theorem typeAtLeast_subset_cube (k : ℕ) (t : ℝ) : typeAtLeast L α pts k t ⊆ cube d L := by
  cases k with
  | zero => exact subset_rfl
  | succ k => exact fun x hx => hx.1

/-- **Mutant regions grow at speed `α`.** If `y ∈ ψ_k(s)`, `s ≤ t`, `x` lies in the cube
`[0, L)ᵈ` and `torusDist L x y ≤ α (t - s)`, then `x ∈ ψ_k(t)`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Sections 1 and 3. -/
theorem mem_typeAtLeast_of_torusDist_le {k : ℕ} {s t : ℝ} {x y : Fin d → ℝ}
    (hy : y ∈ typeAtLeast L α pts k s) (hst : s ≤ t) (hx : x ∈ cube d L)
    (hxy : torusDist L x y ≤ α * (t - s)) : x ∈ typeAtLeast L α pts k t := by
  cases k with
  | zero => exact hx
  | succ k =>
    obtain ⟨-, p, hp, hps, hpk, hyp⟩ := hy
    refine ⟨hx, p, hp, hps.trans hst, hpk, ?_⟩
    calc torusDist L x p.1 ≤ torusDist L x y + torusDist L y p.1 := torusDist_triangle L _ _ _
      _ ≤ α * (t - s) + α * (s - p.2) := add_le_add hxy hyp
      _ = α * (t - p.2) := by ring

/-- **Mutant regions increase in time.** For `α ≥ 0` and `s ≤ t`, `ψ_k(s) ⊆ ψ_k(t)`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Sections 1 and 3. -/
theorem typeAtLeast_mono (hα : 0 ≤ α) (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    typeAtLeast L α pts k s ⊆ typeAtLeast L α pts k t := fun x hx =>
  mem_typeAtLeast_of_torusDist_le hx hst (typeAtLeast_subset_cube k s hx)
    (by rw [torusDist, dist_self]; exact mul_nonneg hα (sub_nonneg.2 hst))

/-- **Higher types occupy smaller regions.** `ψ_{k+1}(t) ⊆ ψ_k(t)`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
theorem typeAtLeast_succ_subset (k : ℕ) (t : ℝ) :
    typeAtLeast L α pts (k + 1) t ⊆ typeAtLeast L α pts k t := by
  rintro x ⟨hx, p, -, hpt, hpk, hxp⟩
  exact mem_typeAtLeast_of_torusDist_le hpk hpt hx hxp

/-- **A mutation fills the torus within time `√d L / (2 α)`** (equation (13) of the source). For
`L > 0` and `α > 0`, if `p ∈ pts (k + 1)` and `p.1 ∈ ψ_k(p.2)`, then `ψ_{k+1}(t)` is the whole
cube `[0, L)ᵈ` for every `t ≥ p.2 + √d L / (2 α)`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3, equation (13). -/
theorem typeAtLeast_eq_cube (hL : 0 < L) (hα : 0 < α) {k : ℕ} {p : SpaceTime d}
    (hp : p ∈ pts (k + 1)) (hpk : p.1 ∈ typeAtLeast L α pts k p.2) {t : ℝ}
    (ht : p.2 + √d * L / (2 * α) ≤ t) : typeAtLeast L α pts (k + 1) t = cube d L := by
  have h0 : 0 ≤ √d * L / (2 * α) := by positivity
  refine subset_antisymm (typeAtLeast_subset_cube _ _) fun x hx => ⟨hx, p, hp, by linarith, hpk,
    (torusDist_le hL hx (typeAtLeast_subset_cube k _ hpk)).trans ?_⟩
  have h1 : √d * L / 2 = α * (√d * L / (2 * α)) := by field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left (by linarith) hα.le

/-- **The first times increase with the type.** If some `t > 0` has `|ψ_{k+1}(t)| > 0`, then
`σ_k ≤ σ_{k+1}`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
theorem firstTime_le_firstTime_succ (k : ℕ)
    (h : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L α pts (k + 1) t)}.Nonempty) :
    firstTime L α pts k ≤ firstTime L α pts (k + 1) :=
  csInf_le_csInf ⟨0, fun _ ht => ht.1.le⟩ h fun _ ht =>
    ⟨ht.1, ht.2.trans_le (measure_mono (typeAtLeast_succ_subset k _))⟩

/-! ### Poisson mutation processes -/

/-- **Atoms of a measure.** The points `p` with `m {p} ≠ 0`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
def atoms (m : Measure (SpaceTime d)) : Set (SpaceTime d) :=
  {p | m {p} ≠ 0}

/-- **Mutation intensity up to a time horizon.** `c` times Lebesgue measure on
`[0, L)ᵈ × [0, H]`, with `c` read as `Real.toNNReal c`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
noncomputable def horizonIntensity (d : ℕ) (L c H : ℝ) : Measure (SpaceTime d) :=
  c.toNNReal • ((Measure.pi fun _ : Fin d => volume.restrict (Set.Ico 0 L)).prod
    (volume.restrict (Set.Icc 0 H)))

instance (d : ℕ) (L c H : ℝ) : IsFiniteMeasure (horizonIntensity d L c H) := by
  unfold horizonIntensity
  infer_instance

/-- **Poisson mutation process.** For every horizon `H`, the restriction of the random measure
`η` to the times `≤ H` has the law `poissonPointProcess (horizonIntensity d L c H)`, the Poisson
point process with intensity `c` per unit volume and time on `[0, L)ᵈ × [0, H]`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
def IsMutationProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L c : ℝ)
    (η : Ω → Measure (SpaceTime d)) : Prop :=
  ∀ H : ℝ, P.map (fun ω => (η ω).restrict {p | p.2 ≤ H}) =
    MathlibExt.Probability.PoissonPointProcess.poissonPointProcess (horizonIntensity d L c H)

/-- **Side length of the torus.** `L = N^{1/d}`, the real power `(N : ℝ) ^ (d : ℝ)⁻¹`; for
`d = 0` the exponent is `0`, so `torusSide 0 N = 1`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 1. -/
noncomputable def torusSide (d N : ℕ) : ℝ :=
  (N : ℝ) ^ ((d : ℝ)⁻¹)

/-- **The spatial mutation model.** For every `N`, the mutation processes `η N i` of the types
`i ≥ 1` are Poisson mutation processes on the torus of side `torusSide d N` with intensities
`μ N i` (`IsMutationProcess`), and `η N 1, η N 2, …` are independent.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 3. -/
structure IsSpatialMutationModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ)
    (μ : ℕ → ℕ → ℝ) (η : ℕ → ℕ → Ω → Measure (SpaceTime d)) : Prop where
  poisson : ∀ N i, 1 ≤ i → IsMutationProcess P (torusSide d N) (μ N i) (η N i)
  indep : ∀ N, iIndepFun (fun i => η N (i + 1)) P

/-- **Waiting time of a sample.** `σ_k` at index `N` for the sample `ω`: `firstTime` with
`L = torusSide d N`, speed `α N` and the atoms of `η N i ω` as type-`i` events.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Sections 2 and 3. -/
noncomputable def waitingTime {Ω : Type*} (α : ℕ → ℝ) (η : ℕ → ℕ → Ω → Measure (SpaceTime d))
    (N k : ℕ) (ω : Ω) : ℝ :=
  firstTime (torusSide d N) (α N) (fun i => atoms (η N i ω)) k

/-- **Distance between first mutations of a sample.** `D_{i,j}` at index `N` for the sample
`ω`: `mutationDistance` with `L = torusSide d N`, speed `α N` and the atoms of `η N i ω` as
type-`i` events.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.5. -/
noncomputable def firstMutationDistance {Ω : Type*} (α : ℕ → ℝ)
    (η : ℕ → ℕ → Ω → Measure (SpaceTime d)) (N i j : ℕ) (ω : Ω) : ℝ :=
  mutationDistance (torusSide d N) (α N) (fun i => atoms (η N i ω)) i j

/-! ### Asymptotic relations and time scales -/

/-- **Much smaller sequences.** `a_N ≪ b_N`: `a_N / b_N → 0` as `N → ∞`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2. -/
def MuchLess (a b : ℕ → ℝ) : Prop :=
  Tendsto (fun N => a N / b N) atTop (𝓝 0)

/-- **Much larger sequences.** `a_N ≫ b_N`: `a_N / b_N → ∞` as `N → ∞`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2. -/
def MuchGreater (a b : ℕ → ℝ) : Prop :=
  Tendsto (fun N => a N / b N) atTop atTop

/-- **Asymptotically bounded ratio.** `a_N ≲ b_N`: some constant `C` has `a_N / b_N ≤ C` for all
large `N` (`Filter.IsBoundedUnder`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2. -/
def AsympLE (a b : ℕ → ℝ) : Prop :=
  IsBoundedUnder (· ≤ ·) atTop fun N => a N / b N

/-- **Asymptotically increasing mutation rates** (equation (2) of the source).
`μ_1 ≲ μ_2 ≲ μ_3 ≲ ⋯`: `μ_i ≲ μ_{i+1}` (`AsympLE`) for every `i ≥ 1`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2, equation (2). -/
def AsympIncreasing (μ : ℕ → ℕ → ℝ) : Prop :=
  ∀ i, 1 ≤ i → AsympLE (fun N => μ N i) (fun N => μ N (i + 1))

/-- **Time scale `β_k`** (equation (1) of the source).
`β_k = (N α^{(k-1)d} ∏_{i=1}^k μ_i)^{-1/((k-1)d+k)}` with real powers (`Real.rpow`); for `k = 0`
the exponent is `0` and the value is `1`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2, equation (1). -/
noncomputable def beta (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) (k N : ℕ) : ℝ :=
  ((N : ℝ) * α N ^ ((k - 1) * d) * ∏ i ∈ Finset.Icc 1 k, μ N i) ^
    (-1 / (((k - 1) * d + k : ℕ) : ℝ))

/-- **Time scale `κ_j`** (equation (1) of the source). `κ_j = (μ_j α^d)^{-1/(d+1)}` (real
power).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2, equation (1). -/
noncomputable def kappa (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) (j N : ℕ) : ℝ :=
  (μ N j * α N ^ d) ^ (-1 / ((d : ℝ) + 1))

/-- **Torus-filling threshold** `α / N^{(d+1)/d}` (real power).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.1. -/
noncomputable def fillingThreshold (d : ℕ) (α : ℕ → ℝ) (N : ℕ) : ℝ :=
  α N / (N : ℝ) ^ (((d : ℝ) + 1) / d)

/-- **Sweep threshold** `(N μ_1)^{d+1} / α^d`, the second bound of equation (3) of the source.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.2, equation (3). -/
noncomputable def sweepThreshold (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) * μ N 1) ^ (d + 1) / α N ^ d

/-- **Nucleation threshold** `1 / (α^d β_j^{d+1})`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.3, equation (5). -/
noncomputable def nucleationThreshold (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) (j N : ℕ) : ℝ :=
  1 / (α N ^ d * beta d α μ j N ^ (d + 1))

/-- **Nucleation indices** (the set of equation (7) of the source). The indices `j ≥ 2` with
`μ_j ≪ 1 / (α^d β_{j-1}^{d+1})` (`MuchLess`, `nucleationThreshold`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.4, equation (7). -/
def nucleationSet (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) : Set ℕ :=
  {j | 2 ≤ j ∧ MuchLess (fun N => μ N j) (nucleationThreshold d α μ (j - 1))}

/-- **Nucleation tail function.** `exp(-γ_d^{k-1} (d!)^{k-1} t^{(k-1)d+k} / ((k-1)d+k)!)`, the
right-hand side of Theorems 3 and 4 of the source, where `γ_d` is the volume
`EuclideanLaplacian.unitBallVolume d` of the open unit ball of `ℝᵈ`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 3. -/
noncomputable def nucleationLimit (d k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(unitBallVolume d ^ (k - 1) * (d ! : ℝ) ^ (k - 1) / (((k - 1) * d + k)! : ℝ) *
    t ^ ((k - 1) * d + k)))

/-- **Radius distribution function.**
`F_d(s) = ∫_0^∞ γ_d min(t, s)^d exp(-γ_d t^{d+1} / (d+1)) dt` (Bochner integral over `t > 0`),
the right-hand side of Theorems 5 and 6 of the source, where `γ_d` is the volume
`EuclideanLaplacian.unitBallVolume d` of the open unit ball of `ℝᵈ`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 5. -/
noncomputable def radiusCDF (d : ℕ) (s : ℝ) : ℝ :=
  ∫ t in Ioi 0,
    unitBallVolume d * min t s ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))

/-- **Deterministic volume approximations** `v_j(t)` (equation (6) of the source). `v_0(t) = N`
and `v_{j+1}(t) = ∫_0^t μ_{j+1} v_j(r) γ_d (α (t - r))^d dr` (interval integral), where `γ_d`
is the volume `EuclideanLaplacian.unitBallVolume d` of the open unit ball of `ℝᵈ`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.3, equation (6). -/
noncomputable def volumeApprox (d : ℕ) (N α : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => N
  | j + 1, t => ∫ r in (0 : ℝ)..t,
      μ (j + 1) * volumeApprox d N α μ j r * unitBallVolume d * (α * (t - r)) ^ d

/-! ### Algebra of the time scales -/

/-- **The unit ball has positive volume.** `0 < γ_d`, where `γ_d` is the volume
`EuclideanLaplacian.unitBallVolume d` of the open unit ball of `ℝᵈ`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume, measureReal_def]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

private theorem log_beta {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} {k N : ℕ}
    (hX : 0 < (N : ℝ) * α N ^ ((k - 1) * d) * ∏ i ∈ Finset.Icc 1 k, μ N i) :
    Real.log (beta d α μ k N) = -1 / (((k - 1) * d + k : ℕ) : ℝ) *
      Real.log ((N : ℝ) * α N ^ ((k - 1) * d) * ∏ i ∈ Finset.Icc 1 k, μ N i) := by
  rw [beta, Real.log_rpow hX]

private theorem prod_pos_of_rate {μ : ℕ → ℕ → ℝ} {N : ℕ} (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (k : ℕ) :
    0 < ∏ i ∈ Finset.Icc 1 k, μ N i :=
  Finset.prod_pos fun i hi => hμ i (Finset.mem_Icc.1 hi).1

/- The ratio `μ_k / (1/(α^d β_j^{d+1}))` as `μ_k α^d β_j^{d+1}`. -/
private theorem div_nucleationThreshold {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} (k j N : ℕ) :
    μ N k / nucleationThreshold d α μ j N = μ N k * (α N ^ d * beta d α μ j N ^ (d + 1)) := by
  rw [nucleationThreshold, div_div_eq_mul_div, div_one]

/- The key identity behind Lemma 2: with `x = μ_k α^d β_{k-1}^{d+1}` and
`y = μ_k α^d β_k^{d+1}`, `log x = (e / a) log y` for `e = (k-1)d+k`, `a = (k-2)d+k-1`. -/
private theorem log_ratio_eq {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    Real.log (μ N (m + 2) * (α N ^ d * beta d α μ (m + 1) N ^ (d + 1))) =
      (((m + 1) * d + (m + 2) : ℕ) : ℝ) / ((m * d + (m + 1) : ℕ) : ℝ) *
        Real.log (μ N (m + 2) * (α N ^ d * beta d α μ (m + 2) N ^ (d + 1))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hαN := hα N
  set X := (N : ℝ) * α N ^ (m * d) * ∏ i ∈ Finset.Icc 1 (m + 1), μ N i with hXdef
  have hX : 0 < X := by
    have := prod_pos_of_rate (hμ N) (m + 1); positivity
  have hc : 0 < α N ^ d * μ N (m + 2) := by have := hμ N (m + 2) (by omega); positivity
  have hX2 : (N : ℝ) * α N ^ ((m + 2 - 1) * d) * ∏ i ∈ Finset.Icc 1 (m + 2), μ N i =
      X * (α N ^ d * μ N (m + 2)) := by
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 2), hXdef,
      show (m + 2 - 1) * d = m * d + d by
        rw [show m + 2 - 1 = m + 1 by omega]; ring, pow_add]
    ring
  have hX1 : (N : ℝ) * α N ^ ((m + 1 - 1) * d) * ∏ i ∈ Finset.Icc 1 (m + 1), μ N i = X := by
    rw [hXdef, show m + 1 - 1 = m by omega]
  have hb1 : 0 < beta d α μ (m + 1) N := by
    rw [beta, hX1]; exact Real.rpow_pos_of_pos hX _
  have hb2 : 0 < beta d α μ (m + 2) N := by
    rw [beta, hX2]; exact Real.rpow_pos_of_pos (mul_pos hX hc) _
  have hl1 := log_beta (d := d) (α := α) (μ := μ) (k := m + 1) (N := N) (by rw [hX1]; exact hX)
  have hl2 := log_beta (d := d) (α := α) (μ := μ) (k := m + 2) (N := N)
    (by rw [hX2]; exact mul_pos hX hc)
  rw [hX1] at hl1
  rw [hX2] at hl2
  have hμm := hμ N (m + 2) (by omega)
  rw [Real.log_mul hμm.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hμm.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, hl1, hl2,
    Real.log_mul hX.ne' hc.ne', Real.log_mul (by positivity) hμm.ne', Real.log_pow]
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
  push_cast
  have hm : (0 : ℝ) < (m : ℝ) * d + (m + 1) := by positivity
  have he : (0 : ℝ) < ((m : ℝ) + 1) * d + (m + 2) := by positivity
  field_simp
  ring

/-- **Lemma 2 of the source.** Let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, and
let `k ≥ 2`. Then `μ_k ≪ 1 / (α^d β_k^{d+1})` if and only if `μ_k ≪ 1 / (α^d β_{k-1}^{d+1})`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Lemma 2. -/
theorem muchLess_nucleationThreshold_iff {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) {k : ℕ} (hk : 2 ≤ k) :
    MuchLess (fun N => μ N k) (nucleationThreshold d α μ k) ↔
      MuchLess (fun N => μ N k) (nucleationThreshold d α μ (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [MuchLess, div_nucleationThreshold, show m + 2 - 1 = m + 1 by omega]
  have he : (0 : ℝ) < (((m + 1) * d + (m + 2) : ℕ) : ℝ) := by positivity
  have ha : (0 : ℝ) < ((m * d + (m + 1) : ℕ) : ℝ) := by positivity
  have hbpos : ∀ j N, 1 ≤ N → 0 < beta d α μ j N := fun j N hN => by
    rw [beta]
    refine Real.rpow_pos_of_pos ?_ _
    have : (0 : ℝ) < N := by exact_mod_cast hN
    have := prod_pos_of_rate (hμ N) j
    have := hα N
    positivity
  have hpos : ∀ j N, 0 ≤ μ N (m + 2) * (α N ^ d * beta d α μ j N ^ (d + 1)) := by
    intro j N
    have : 0 ≤ beta d α μ j N := Real.rpow_nonneg (by
      have := prod_pos_of_rate (hμ N) j; have := hα N; positivity) _
    have := hμ N (m + 2) (by omega); have := hα N; positivity
  have hxy : ∀ᶠ N in atTop, μ N (m + 2) * (α N ^ d * beta d α μ (m + 1) N ^ (d + 1)) =
      (μ N (m + 2) * (α N ^ d * beta d α μ (m + 2) N ^ (d + 1))) ^
        ((((m + 1) * d + (m + 2) : ℕ) : ℝ) / ((m * d + (m + 1) : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hμm := hμ N (m + 2) (by omega)
    have hαN := hα N
    have hb1 := hbpos (m + 1) N hN
    have hb2 := hbpos (m + 2) N hN
    have hyN : 0 < μ N (m + 2) * (α N ^ d * beta d α μ (m + 2) N ^ (d + 1)) := by positivity
    have hxN : 0 < μ N (m + 2) * (α N ^ d * beta d α μ (m + 1) N ^ (d + 1)) := by positivity
    rw [Real.rpow_def_of_pos hyN, ← Real.exp_log hxN, log_ratio_eq (d := d) hα hμ m hN]
    ring_nf
  constructor
  · intro hy
    refine Tendsto.congr' (EventuallyEq.symm hxy) ?_
    have := hy.rpow_const (p := (((m + 1) * d + (m + 2) : ℕ) : ℝ) / ((m * d + (m + 1) : ℕ) : ℝ))
      (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at this
  · intro hx
    have hyx : ∀ᶠ N in atTop, μ N (m + 2) * (α N ^ d * beta d α μ (m + 2) N ^ (d + 1)) =
        (μ N (m + 2) * (α N ^ d * beta d α μ (m + 1) N ^ (d + 1))) ^
          (((m * d + (m + 1) : ℕ) : ℝ) / (((m + 1) * d + (m + 2) : ℕ) : ℝ)) := by
      filter_upwards [hxy] with N hN
      rw [hN, ← Real.rpow_mul (hpos _ N), div_mul_div_cancel₀ ha.ne', div_self he.ne',
        Real.rpow_one]
    refine Tendsto.congr' (EventuallyEq.symm hyx) ?_
    have := hx.rpow_const (p := ((m * d + (m + 1) : ℕ) : ℝ) / (((m + 1) * d + (m + 2) : ℕ) : ℝ))
      (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at this

/-- **Nucleation is inherited by the previous index.** Let `α N > 0` and `μ N i > 0` for all `N`
and all `i ≥ 1`, let the rates increase asymptotically (`AsympIncreasing`, equation (2) of the
source) and let `j ≥ 3`. If `j` is a nucleation index (`nucleationSet`), so is `j - 1`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.4, before equation (8). -/
theorem sub_one_mem_nucleationSet {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ) {j : ℕ} (hj3 : 3 ≤ j)
    (hj : j ∈ nucleationSet d α μ) : j - 1 ∈ nucleationSet d α μ := by
  refine ⟨by omega, ?_⟩
  have hk : 2 ≤ j - 1 := by omega
  rw [← muchLess_nucleationThreshold_iff hα hμ hk]
  obtain ⟨C, hC⟩ := hinc (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hC
  have hthr : ∀ N, 0 ≤ nucleationThreshold d α μ (j - 1) N := by
    intro N
    have : 0 ≤ beta d α μ (j - 1) N := Real.rpow_nonneg (by
      have := prod_pos_of_rate (hμ N) (j - 1); have := hα N; positivity) _
    have := hα N
    rw [nucleationThreshold]; positivity
  have hlim : Tendsto (fun N => C * (μ N j / nucleationThreshold d α μ (j - 1) N)) atTop
      (𝓝 0) := by
    simpa using hj.2.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (hμ N _ (by omega)).le
    (hthr N)) ?_ hlim
  filter_upwards [hC] with N hN
  have hμj := hμ N j (by omega)
  calc μ N (j - 1) / nucleationThreshold d α μ (j - 1) N
      = μ N (j - 1) / μ N j * (μ N j / nucleationThreshold d α μ (j - 1) N) := by
        rw [div_mul_div_cancel₀ hμj.ne']
    _ ≤ C * (μ N j / nucleationThreshold d α μ (j - 1) N) :=
        mul_le_mul_of_nonneg_right hN (div_nonneg hμj.le (hthr N))

/-- **The nucleation indices form an initial segment** (equation (8) of the source). Let
`α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, and let the rates increase asymptotically
(`AsympIncreasing`). If `j` is a nucleation index, so is every `i` with `2 ≤ i ≤ j`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.4, equation (8). -/
theorem mem_nucleationSet_of_le {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ) {j : ℕ}
    (hj : j ∈ nucleationSet d α μ) {i : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    i ∈ nucleationSet d α μ := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases hij.lt_or_eq with h | h
    · have h3 : 3 ≤ j + 1 := by omega
      have := sub_one_mem_nucleationSet hα hμ hinc h3 hj
      exact ih this (by omega)
    · exact h ▸ hj

/-! ### The volume integrals -/

private theorem integral_pow_mul_sub_pow (a n : ℕ) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, r ^ a * (t - r) ^ n =
      ((a ! * n ! : ℕ) : ℝ) / ((a + n + 1)! : ℝ) * t ^ (a + n + 1) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) ^ (a + 1) = 0 := zero_pow (by omega)
    rw [this, sub_zero]
    field_simp
  | succ n ih =>
    have hu : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r => (t - r) ^ (n + 1))
        (-(((n + 1 : ℕ) : ℝ) * (t - r) ^ n)) r := by
      intro r _
      have := (hasDerivAt_pow (n + 1) (t - r)).comp r ((hasDerivAt_id r).const_sub t)
      refine this.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      ring
    have hv : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r : ℝ => r ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
        (r ^ a) r := by
      intro r _
      have := (hasDerivAt_pow (a + 1) r).div_const ((a + 1 : ℕ) : ℝ)
      convert this using 1
      push_cast
      field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have h1 : (fun r : ℝ => r ^ a * (t - r) ^ (n + 1)) =
        fun r => (t - r) ^ (n + 1) * r ^ a := by
      funext r; ring
    have h2 : (fun r : ℝ => -(((n + 1 : ℕ) : ℝ) * (t - r) ^ n) * (r ^ (a + 1) /
        ((a + 1 : ℕ) : ℝ))) = fun r => (-(((n + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) *
          (r ^ (a + 1) * (t - r) ^ n) := by
      funext r; field_simp
    rw [h1, h, h2, intervalIntegral.integral_const_mul, ih (a + 1)]
    have h3 : a + 1 + n + 1 = a + (n + 1) + 1 := by ring
    rw [h3]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul, zero_pow (Nat.succ_ne_zero a),
      zero_div, mul_zero, sub_zero]
    rw [Nat.factorial_succ a, Nat.factorial_succ n]
    push_cast
    field_simp
    ring

/-- **Closed form of the volume approximations** (Foo–Leder–Schweinsberg, recalled in Section
2.3 of the source). For all `j` and `t`,
`v_j(t) = γ_d^j (d!)^j / (j (d+1))! · (∏_{i=1}^j μ_i) N α^{jd} t^{j(d+1)}`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.3. -/
theorem volumeApprox_eq (d : ℕ) (N α : ℝ) (μ : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    volumeApprox d N α μ j t = unitBallVolume d ^ j * (d ! : ℝ) ^ j / ((j * (d + 1))! : ℝ) *
      (∏ i ∈ Finset.Icc 1 j, μ i) * N * α ^ (j * d) * t ^ (j * (d + 1)) := by
  induction j generalizing t with
  | zero => simp [volumeApprox]
  | succ j ih =>
    rw [volumeApprox]
    simp_rw [ih]
    have h : (fun r : ℝ => μ (j + 1) * (unitBallVolume d ^ j * (d ! : ℝ) ^ j /
        ((j * (d + 1))! : ℝ) * (∏ i ∈ Finset.Icc 1 j, μ i) * N * α ^ (j * d) *
        r ^ (j * (d + 1))) * unitBallVolume d * (α * (t - r)) ^ d) =
        fun r => (μ (j + 1) * (unitBallVolume d ^ j * (d ! : ℝ) ^ j / ((j * (d + 1))! : ℝ) *
          (∏ i ∈ Finset.Icc 1 j, μ i) * N * α ^ (j * d)) * unitBallVolume d * α ^ d) *
          (r ^ (j * (d + 1)) * (t - r) ^ d) := by
      funext r; rw [mul_pow]; ring
    rw [h, intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1)]
    have h1 : j * (d + 1) + d + 1 = (j + 1) * (d + 1) := by ring
    rw [h1, show (j + 1) * d = j * d + d by ring, pow_add α]
    push_cast
    have : ((j * (d + 1))! : ℝ) ≠ 0 := by positivity
    have : (((j + 1) * (d + 1))! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **The nucleation exponent.** For `k ≥ 1` and all `t`,
`∫_0^t μ_k v_{k-1}(r) dr = C_k (∏_{i=1}^k μ_i) N α^{(k-1)d} t^{(k-1)d+k}` with
`C_k = γ_d^{k-1} (d!)^{k-1} / ((k-1)d+k)!`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.3. -/
theorem integral_rate_mul_volumeApprox (d : ℕ) (N α : ℝ) (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) :
    ∫ r in (0 : ℝ)..t, μ k * volumeApprox d N α μ (k - 1) r =
      unitBallVolume d ^ (k - 1) * (d ! : ℝ) ^ (k - 1) / (((k - 1) * d + k)! : ℝ) *
        (∏ i ∈ Finset.Icc 1 k, μ i) * N * α ^ ((k - 1) * d) * t ^ ((k - 1) * d + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [show m + 1 - 1 = m by omega]
  simp_rw [volumeApprox_eq]
  have h : (fun r : ℝ => μ (m + 1) * (unitBallVolume d ^ m * (d ! : ℝ) ^ m / ((m * (d + 1))! : ℝ) *
      (∏ i ∈ Finset.Icc 1 m, μ i) * N * α ^ (m * d) * r ^ (m * (d + 1)))) =
      fun r => (μ (m + 1) * (unitBallVolume d ^ m * (d ! : ℝ) ^ m / ((m * (d + 1))! : ℝ) *
        (∏ i ∈ Finset.Icc 1 m, μ i) * N * α ^ (m * d))) * r ^ (m * (d + 1)) := by
    funext r; ring
  rw [h, intervalIntegral.integral_const_mul, integral_pow,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have h1 : m * d + (m + 1) = m * (d + 1) + 1 := by ring
  rw [h1, Nat.factorial_succ]
  have : (0 : ℝ) ^ (m * (d + 1) + 1) = 0 := zero_pow (by omega)
  rw [this]
  push_cast
  have : ((m * (d + 1))! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The nucleation exponent on the time scale `β_k`.** Let `N ≥ 1`, `α N > 0`, `μ N i > 0` for
all `i ≥ 1`, and `k ≥ 1`. Then for every `t`,
`exp(-∫_0^{β_k t} μ_k v_{k-1}(r) dr) = exp(-γ_d^{k-1} (d!)^{k-1} t^{(k-1)d+k} / ((k-1)d+k)!)`,
the limit law of Theorem 3 of the source (`nucleationLimit`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.3 and Theorem 3. -/
theorem exp_neg_integral_beta {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    Real.exp (-∫ r in (0 : ℝ)..(beta d α μ k N * t),
      μ N k * volumeApprox d N (α N) (μ N) (k - 1) r) = nucleationLimit d k t := by
  rw [integral_rate_mul_volumeApprox d N (α N) (μ N) hk, nucleationLimit, mul_pow]
  congr 2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set X := (N : ℝ) * α N ^ ((k - 1) * d) * ∏ i ∈ Finset.Icc 1 k, μ N i with hXdef
  have hX : 0 < X := by have := prod_pos_of_rate hμ k; positivity
  have he : (((k - 1) * d + k : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ (k - 1) * d + k := by omega
    exact_mod_cast (by omega : (k - 1) * d + k ≠ 0)
  have hb : beta d α μ k N ^ ((k - 1) * d + k) = X⁻¹ := by
    rw [beta, ← hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      div_mul_cancel₀ _ he, Real.rpow_neg_one]
  rw [hb]
  field_simp
  rw [hXdef]
  ring

/-- **Single-ball exponent** (equation (4) of the source). For all `μ`, `α` and `t`,
`∫_0^t μ γ_d (α r)^d dr = γ_d μ α^d t^{d+1} / (d+1)`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.2, equation (4). -/
theorem integral_ballRate (d : ℕ) (μ α t : ℝ) :
    ∫ r in (0 : ℝ)..t, μ * unitBallVolume d * (α * r) ^ d =
      unitBallVolume d / (d + 1) * μ * α ^ d * t ^ (d + 1) := by
  have h : (fun r : ℝ => μ * unitBallVolume d * (α * r) ^ d) =
      fun r => (μ * unitBallVolume d * α ^ d) * r ^ d := by
    funext r; rw [mul_pow]; ring
  rw [h, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero d),
    sub_zero]
  ring

/-- **Single-ball exponent on the time scale `κ_j`.** If `μ N j > 0` and `α N > 0`, then for
every `s`, `∫_0^{κ_j s} μ_j γ_d (α r)^d dr = γ_d s^{d+1} / (d+1)`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.5. -/
theorem integral_ballRate_kappa {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} {j N : ℕ} (hμ : 0 < μ N j)
    (hα : 0 < α N) (s : ℝ) :
    ∫ r in (0 : ℝ)..(kappa d α μ j N * s), μ N j * unitBallVolume d * (α N * r) ^ d =
      unitBallVolume d / (d + 1) * s ^ (d + 1) := by
  rw [integral_ballRate, mul_pow]
  have hc : 0 < μ N j * α N ^ d := by positivity
  have hk : kappa d α μ j N ^ (d + 1) = (μ N j * α N ^ d)⁻¹ := by
    rw [kappa, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity), Real.rpow_neg_one]
  rw [hk]
  field_simp

/-! ### The limit law of the distance between mutations -/

private theorem hasDerivAt_radius (d : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))))
      (unitBallVolume d * t ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))) t := by
  have hg : HasDerivAt (fun t : ℝ => -(unitBallVolume d * t ^ (d + 1) / (d + 1)))
      (-(unitBallVolume d * t ^ d)) t := by
    have := (((hasDerivAt_pow (d + 1) t).const_mul (unitBallVolume d)).div_const
      ((d : ℝ) + 1)).neg
    refine this.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have := ((Real.hasDerivAt_exp _).comp t hg).neg
  refine this.congr_deriv ?_
  ring

private theorem tendsto_radius (d : ℕ) :
    Tendsto (fun t : ℝ => -Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => unitBallVolume d * t ^ (d + 1) / (d + 1)) atTop atTop := by
    have := (tendsto_pow_atTop (Nat.succ_ne_zero d)).const_mul_atTop (unitBallVolume_pos d)
    exact this.atTop_div_const (by positivity)
  have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg
  simpa using this

private theorem radiusDensity_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ unitBallVolume d * t ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) := by
  have := unitBallVolume_pos d
  positivity

private theorem integrableOn_radiusDensity (d : ℕ) :
    IntegrableOn (fun t : ℝ => unitBallVolume d * t ^ d *
      Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun t _ => hasDerivAt_radius d t)
    (fun t ht => radiusDensity_nonneg d (le_of_lt ht)) (tendsto_radius d)

/-- **The radius density has total mass `1`.**
`∫_0^∞ γ_d t^d exp(-γ_d t^{d+1} / (d+1)) dt = 1`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.5. -/
theorem integral_radiusDensity (d : ℕ) :
    ∫ t in Ioi 0, unitBallVolume d * t ^ d *
      Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) (fun t _ => hasDerivAt_radius d t)
    (integrableOn_radiusDensity d) (tendsto_radius d)]
  simp [zero_pow (Nat.succ_ne_zero d)]

/-- **The distance law tends to `1`.** `F_d(s) → 1` as `s → ∞` (`radiusCDF`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 5. -/
theorem tendsto_radiusCDF_atTop (d : ℕ) : Tendsto (radiusCDF d) atTop (𝓝 1) := by
  rw [← integral_radiusDensity d]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrableOn_radiusDensity d) ?_
  · exact Eventually.of_forall fun s => by
      apply Continuous.aestronglyMeasurable; fun_prop
  · filter_upwards [eventually_ge_atTop 0] with s hs
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : 0 ≤ t := le_of_lt ht
    have hmin : 0 ≤ min t s := le_min ht' hs
    have := unitBallVolume_pos d
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact min_le_left _ _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    rw [min_eq_left hs]

end Domains.Biology.CancerGenomics.SpatialMutationModel
