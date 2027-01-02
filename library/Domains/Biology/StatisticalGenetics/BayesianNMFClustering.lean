/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.MutationalSignatures.ARDNMF
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-! # Bayesian NMF soft clustering of pleiotropic variants

## Implementation notes

The specification of `bayesianNMFClustering` does not determine its output. The one defined here
fits every restart by the same global minimizer of the objective, so it depends on the starting
values only through their number; it does not follow the iterations of a fitting procedure. -/

@[expose] public section

namespace WantedExt.Biology.BayesianNMFClusteringWanted

open Cslib.Bioinformatics.MutationalSignatures.ARDNMF

/-- A trait and its direction: `true` is positive and `false` is negative. -/
abbrev SignedTrait (T : ℕ) := Fin T × Bool

/-- The association of variant `m` with trait `t`: the z-score `β / se` divided by `√n`,
where `β` is aligned to the disease-risk allele, `se` is the variant-specific standard error
and `n` is the study's mean sample size for the trait. The domain is `se > 0` and `n > 0`;
where `se = 0` or `n ≤ 0` a denominator is `0` and the value is `0`. Udler et al. (2018),
Materials and methods: the alignment to the risk allele is from "Variant and trait selection",
and the scaling by the square root of the study size from "bNMF clustering". -/
noncomputable def associations {M T : ℕ} (beta se : Fin M → Fin T → ℝ)
    (n : Fin T → ℝ) (m : Fin M) (t : Fin T) : ℝ :=
  (beta m t / se m t) / Real.sqrt (n t)

/-- The sign split of the associations `Z`: for each trait `t`, the positive column
`max(Z_t, 0)` and the negative column `max(−Z_t, 0)`, that is, the negative z-scores multiplied
by `−1` and zero otherwise. Udler et al. (2018), Materials and methods, "bNMF clustering". -/
noncomputable def signSplit {M T : ℕ} (Z : Fin M → Fin T → ℝ)
    (m : Fin M) (d : SignedTrait T) : ℝ :=
  if d.2 then max (Z m d.1) 0 else max (-Z m d.1) 0

/-- Variant weights, signed-trait weights, and shared component variances, with an initial
capacity of `K` components before pruning. -/
abbrev Factors (M T K : ℕ) :=
  (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ) × (Fin K → ℝ)

/-- Nonnegative factors and positive shared variances. -/
def Admissible {M T K : ℕ} (p : Factors M T K) : Prop :=
  (∀ m k, 0 ≤ p.1 m k) ∧ (∀ k d, 0 ≤ p.2.1 k d) ∧ ∀ k, 0 < p.2.2 k

/-- The squared Frobenius reconstruction error, using the NMF reconstruction. -/
noncomputable def squaredError {M T K : ℕ} (X : Fin M → SignedTrait T → ℝ)
    (p : Factors M T K) : ℝ :=
  ∑ m, ∑ d, (X m d - recon p.1 p.2.1 m d) ^ 2

/-- The sum of the squared weights of column `k` of `W` and row `k` of `H`, the quantity
the half-normal priors penalize. -/
noncomputable def componentEnergy {M T K : ℕ} (p : Factors M T K) (k : Fin K) : ℝ :=
  (∑ m, p.1 m k ^ 2) + ∑ d, p.2.1 k d ^ 2

/-- Twice the log-variance coefficient for `M` variants and `T` traits (`2T` signed-trait
columns), half-normal factors and an inverse-gamma hyperprior of shape `a`:
`M + 2T + 2a + 2`. -/
def relevanceDenominator (M T : ℕ) (a : ℝ) : ℝ :=
  (M : ℝ) + 2 * (T : ℝ) + 2 * a + 2

/-- The updated variance `(‖W_k‖² + ‖H_k‖² + 2b) / (M + 2T + 2a + 2)` for inverse-gamma
shape `a` and scale `b`, where `W_k` is column `k` of `W` and `H_k` is row `k` of `H`:
Tan–Févotte's relevance update with the half-normal regulariser `‖x‖²/2`. -/
noncomputable def varianceUpdate {M T K : ℕ} (a b : ℝ) (p : Factors M T K)
    (k : Fin K) : ℝ :=
  relevance (fun m k => p.1 m k ^ 2) (fun k d => p.2.1 k d ^ 2)
    (2 * b) (relevanceDenominator M T a) k

/-- The floor `2b / (M + 2T + 2a + 2)`, Tan–Févotte's `b / c` with `c = (M + 2T)/2 + a + 1`. -/
noncomputable def varianceFloor (M T : ℕ) (a b : ℝ) : ℝ :=
  2 * b / relevanceDenominator M T a

/-- Negative log posterior up to an additive constant, for Gaussian noise of variance `phi`,
half-normal factors of shared variance `lambda`, and inverse-gamma shape `a`, scale `b`. -/
noncomputable def objective {M T K : ℕ} (X : Fin M → SignedTrait T → ℝ)
    (phi a b : ℝ) (p : Factors M T K) : ℝ :=
  squaredError X p / (2 * phi) + ∑ k,
    ((componentEnergy p k + 2 * b) / (2 * p.2.2 k) +
      (relevanceDenominator M T a / 2) * Real.log (p.2.2 k))

/-- Conditional half-normal density `lambda^(-1/2) exp(-x² / (2 lambda))`, with `lambda` the
variance of the underlying normal and only the constant `sqrt(2 / pi)` omitted. Its domain is
`x ≥ 0`, `lambda > 0`. -/
noncomputable def halfNormalKernel (lambda x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * lambda) - Real.log lambda / 2)

/-- Inverse-gamma density with only its constant `b ^ a / Gamma(a)` omitted.
Its domain is `lambda > 0`, for shape `a > 0` and scale `b > 0`. -/
noncomputable def inverseGammaKernel (a b lambda : ℝ) : ℝ :=
  Real.exp (-(a + 1) * Real.log lambda - b / lambda)

/-- Gaussian likelihood with noise variance `phi`, times conditionally independent
half-normal factor priors with shared variances `lambda_k` and independent inverse-gamma
hyperpriors of shape `a` and scale `b`. Constants independent of the factors are omitted;
the factors range over `Admissible`. -/
noncomputable def posteriorKernel {M T K : ℕ} (X : Fin M → SignedTrait T → ℝ)
    (phi a b : ℝ) (p : Factors M T K) : ℝ :=
  Real.exp (-squaredError X p / (2 * phi)) * ∏ k,
    ((∏ m, halfNormalKernel (p.2.2 k) (p.1 m k)) *
      (∏ d, halfNormalKernel (p.2.2 k) (p.2.1 k d))) *
        inverseGammaKernel a b (p.2.2 k)

/-- Components strictly above the variance floor survive pruning. -/
noncomputable def activeComponents {M T K : ℕ} (a b : ℝ)
    (p : Factors M T K) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun k => varianceFloor M T a b < p.2.2 k

/-- The number of restart fits, in a finite family, whose surviving cluster count is
`count`. -/
noncomputable def countFrequency {M T K R : ℕ} (a b : ℝ)
    (runs : Fin R → Factors M T K) (count : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun r => (activeComponents a b (runs r)).card = count).card

/-- Highest-weight indices: fewer than `q` indices have strictly greater weight.
All ties at the cutoff are retained. -/
noncomputable def topWeights {ι : Type*} [Fintype ι] (q : ℕ) (weight : ι → ℝ) :
    Finset ι := by
  classical
  exact Finset.univ.filter fun i => (Finset.univ.filter fun j => weight i < weight j).card < q

/-- Restart fits, the retained restart, and each component's variant and signed-trait
interpretations. In an output meeting the specification of `bayesianNMFClustering`, pruned
components have empty interpretations. -/
abbrev ClusteringOutput (M T K R : ℕ) :=
  (Fin R → Factors M T K) × Fin R ×
    (Fin K → Finset (Fin M)) × (Fin K → Finset (SignedTrait T))

section Construction

variable {M T K : ℕ} {a b : ℝ}

private theorem relevanceDenominator_pos (ha : 0 < a) : 0 < relevanceDenominator M T a := by
  unfold relevanceDenominator
  positivity

private theorem componentEnergy_nonneg (p : Factors M T K) (k : Fin K) :
    0 ≤ componentEnergy p k :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem varianceUpdate_eq (p : Factors M T K) (k : Fin K) :
    varianceUpdate a b p k = (componentEnergy p k + 2 * b) / relevanceDenominator M T a := rfl

private theorem varianceUpdate_pos (ha : 0 < a) (hb : 0 < b) (p : Factors M T K) (k : Fin K) :
    0 < varianceUpdate a b p k := by
  rw [varianceUpdate_eq]
  exact div_pos (by linarith [componentEnergy_nonneg p k]) (relevanceDenominator_pos ha)

/-- The factors `W` and `H` with every variance at its relevance update. -/
private noncomputable def withUpdate (a b : ℝ)
    (w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ)) : Factors M T K :=
  (w.1, w.2, varianceUpdate a b (w.1, w.2, 0))

private theorem withUpdate_variance (w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ))
    (k : Fin K) : (withUpdate a b w).2.2 k = varianceUpdate a b (withUpdate a b w) k := rfl

/-- For fixed `W` and `H`, the relevance update minimizes the objective in the variances. -/
private theorem objective_withUpdate_le (ha : 0 < a) (hb : 0 < b) (X : Fin M → SignedTrait T → ℝ)
    (phi : ℝ) (p : Factors M T K) (hp : ∀ k, 0 < p.2.2 k) :
    objective X phi a b (withUpdate a b (p.1, p.2.1)) ≤ objective X phi a b p := by
  have hD := relevanceDenominator_pos (M := M) (T := T) ha
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hE := componentEnergy_nonneg p k
  have h := relevance_isMinOn (A := (componentEnergy p k + 2 * b) / 2)
    (c := relevanceDenominator M T a / 2) (by linarith) (by linarith) (Set.mem_Ioi.2 (hp k))
  have hu : (componentEnergy p k + 2 * b) / 2 / (relevanceDenominator M T a / 2) =
      (withUpdate a b (p.1, p.2.1)).2.2 k := by
    rw [withUpdate_variance, varianceUpdate_eq, div_div_div_cancel_right₀ two_ne_zero]
    rfl
  rw [hu] at h
  change (componentEnergy p k + 2 * b) / 2 / _ + _ ≤ (componentEnergy p k + 2 * b) / 2 / _ + _ at h
  rw [div_div, div_div] at h
  exact h

/-- The part of the objective belonging to component `k`, with the variance at its update. -/
private theorem component_term (ha : 0 < a) (hb : 0 < b)
    (w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ)) (k : Fin K) :
    (componentEnergy (withUpdate a b w) k + 2 * b) / (2 * (withUpdate a b w).2.2 k) =
      relevanceDenominator M T a / 2 := by
  have hD := relevanceDenominator_pos (M := M) (T := T) ha
  have hE := componentEnergy_nonneg (withUpdate a b w) k
  rw [withUpdate_variance, varianceUpdate_eq]
  field_simp

/-- A bound on the objective at updated variances bounds the factors. -/
private theorem norm_le_of_objective_le (ha : 0 < a) (hb : 0 < b) {phi : ℝ} (hphi : 0 < phi)
    (X : Fin M → SignedTrait T → ℝ) (C : ℝ) :
    ∃ R : ℝ, ∀ w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ),
      objective X phi a b (withUpdate a b w) ≤ C → ‖w‖ ≤ R := by
  set c := relevanceDenominator M T a / 2 with hc
  have hc0 : 0 < c := half_pos (relevanceDenominator_pos ha)
  set m := c + c * Real.log (varianceFloor M T a b) with hm
  refine ⟨1 + relevanceDenominator M T a * Real.exp ((C + K * |m|) / c), fun w hw => ?_⟩
  set p := withUpdate a b w with hp
  have hlam (k) : varianceFloor M T a b ≤ p.2.2 k := by
    rw [hp, withUpdate_variance, varianceUpdate_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (componentEnergy_nonneg _ k))
      (relevanceDenominator_pos ha).le
  have hfl : 0 < varianceFloor M T a b := div_pos (by linarith) (relevanceDenominator_pos ha)
  have hterm (k) : m ≤ c + c * Real.log (p.2.2 k) := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_log hfl (hlam k)) hc0.le
    linarith
  have hobj : ∑ k, (c + c * Real.log (p.2.2 k)) ≤ C := by
    refine le_trans ?_ hw
    have hsum : ∑ k, (c + c * Real.log (p.2.2 k)) = ∑ k,
        ((componentEnergy p k + 2 * b) / (2 * p.2.2 k) + c * Real.log (p.2.2 k)) :=
      Finset.sum_congr rfl fun k _ => by rw [hp, component_term ha hb w k]
    unfold objective
    rw [hsum]
    have : 0 ≤ squaredError X p / (2 * phi) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by linarith)
    linarith
  have henergy (k) : componentEnergy p k ≤
      relevanceDenominator M T a * Real.exp ((C + K * |m|) / c) := by
    have hrest : -(K * |m|) ≤ ∑ j ∈ Finset.univ.erase k, (c + c * Real.log (p.2.2 j)) := by
      have h1 : ∑ _j ∈ Finset.univ.erase k, -|m| ≤
          ∑ j ∈ Finset.univ.erase k, (c + c * Real.log (p.2.2 j)) :=
        Finset.sum_le_sum fun j _ => (neg_abs_le m).trans (hterm j)
      have h2 : ((Finset.univ.erase k).card : ℝ) ≤ K := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      nlinarith [abs_nonneg m]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hobj
    have hlog : Real.log (p.2.2 k) ≤ (C + K * |m|) / c := by
      rw [le_div_iff₀ hc0]
      linarith
    have hle := (Real.log_le_iff_le_exp (hfl.trans_le (hlam k))).1 hlog
    have hv : p.2.2 k * relevanceDenominator M T a = componentEnergy p k + 2 * b := by
      rw [hp, withUpdate_variance, varianceUpdate_eq,
        div_mul_cancel₀ _ (relevanceDenominator_pos ha).ne']
    nlinarith [relevanceDenominator_pos (M := M) (T := T) ha]
  have hentry {x : ℝ} {k : Fin K} (hx : x ^ 2 ≤ componentEnergy p k) :
      ‖x‖ ≤ 1 + relevanceDenominator M T a * Real.exp ((C + K * |m|) / c) := by
    have := hx.trans (henergy k)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hR : 0 ≤ 1 + relevanceDenominator M T a * Real.exp ((C + K * |m|) / c) :=
    add_nonneg zero_le_one (mul_nonneg (relevanceDenominator_pos ha).le (Real.exp_pos _).le)
  refine max_le ((pi_norm_le_iff_of_nonneg hR).2 fun i => (pi_norm_le_iff_of_nonneg hR).2
    fun k => hentry (k := k) ?_) ((pi_norm_le_iff_of_nonneg hR).2 fun k =>
      (pi_norm_le_iff_of_nonneg hR).2 fun d => hentry (k := k) ?_)
  · have := Finset.single_le_sum (f := fun i => w.1 i k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    exact this.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have := Finset.single_le_sum (f := fun d => w.2 k d ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ d)
    exact this.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem continuous_objective_withUpdate (ha : 0 < a) (hb : 0 < b) (phi : ℝ)
    (X : Fin M → SignedTrait T → ℝ) :
    Continuous fun w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ) =>
      objective X phi a b (withUpdate a b w) := by
  have hv (k) : Continuous fun w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ) =>
      (withUpdate a b w).2.2 k := by
    simp only [withUpdate, varianceUpdate, relevance]
    fun_prop
  have hpos (w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ)) (k) :
      (withUpdate a b w).2.2 k ≠ 0 := (varianceUpdate_pos ha hb _ k).ne'
  have hS : Continuous fun w : (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ) =>
      squaredError X (withUpdate a b w) := by
    simp only [squaredError, withUpdate, recon]
    fun_prop
  unfold objective
  simp only [component_term ha hb]
  exact (hS.div_const _).add (continuous_finsetSum _ fun k _ =>
    continuous_const.add (continuous_const.mul ((hv k).log fun w => hpos w k)))

/-- The objective has a global minimum over the admissible factors, and the variances of a
minimizer can be taken at their relevance update. -/
private theorem exists_minimizer (ha : 0 < a) (hb : 0 < b) {phi : ℝ} (hphi : 0 < phi)
    (X : Fin M → SignedTrait T → ℝ) :
    ∃ p : Factors M T K, Admissible p ∧ (∀ k, p.2.2 k = varianceUpdate a b p k) ∧
      ∀ q : Factors M T K, Admissible q → objective X phi a b p ≤ objective X phi a b q := by
  let s : Set ((Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ)) := Set.Ici 0
  obtain ⟨R, hR⟩ := norm_le_of_objective_le (K := K) ha hb hphi X
    (objective X phi a b (withUpdate a b 0))
  obtain ⟨w, hw, hmin⟩ := (continuous_objective_withUpdate ha hb phi X).continuousOn.exists_isMinOn'
    (s := s) isClosed_Ici (Set.mem_Ici.2 le_rfl) (Filter.eventually_inf_principal.2 (by
      filter_upwards [(isCompact_closedBall (0 : (Fin M → Fin K → ℝ) ×
        (Fin K → SignedTrait T → ℝ)) R).compl_mem_cocompact] with v hv _
      by_contra h
      exact hv (mem_closedBall_zero_iff.2 (hR v (not_le.1 h).le))))
  refine ⟨withUpdate a b w, ⟨fun m k => hw.1 m k, fun k d => hw.2 k d,
    fun k => varianceUpdate_pos ha hb _ k⟩, fun k => withUpdate_variance w k, fun q hq => ?_⟩
  exact (hmin (a := (q.1, q.2.1)) ⟨fun m k => hq.1 m k, fun k d => hq.2.1 k d⟩).trans
    (objective_withUpdate_le ha hb X phi q hq.2.2)

/-- The posterior kernel is the exponential of minus the objective. -/
private theorem posteriorKernel_eq (X : Fin M → SignedTrait T → ℝ) (phi a b : ℝ)
    (p : Factors M T K) : posteriorKernel X phi a b p = Real.exp (-objective X phi a b p) := by
  unfold posteriorKernel halfNormalKernel inverseGammaKernel
  simp only [← Real.exp_sum, ← Real.exp_add]
  congr 1
  unfold objective
  rw [neg_add (squaredError X p / (2 * phi)), neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  unfold componentEnergy relevanceDenominator
  rw [show b / p.2.2 k = 2 * b / (2 * p.2.2 k) from (mul_div_mul_left _ _ two_ne_zero).symm]
  push_cast
  ring

end Construction

set_option linter.unusedVariables false in
/-- Bayesian NMF soft clustering of disease-associated variants from pleiotropic GWAS
associations. The effects `beta` are aligned to the disease-risk allele; positive standard
errors and positive trait-wise mean study sizes give `Z = (beta / se) / sqrt(n)`. Splitting
each trait into positive and negative directions gives nonnegative `X` and recovers `Z`
exactly by subtraction.

Each realized random initialization in the finite, nonempty family `starts`, with
nonnegative factors and positive variances, yields an admissible local MAP fit of `X ≈ W H`
with objective no greater than its starting value.
Here MAP fits are local optima of the nonconvex posterior, as in the random-restart fitting
procedure. Gaussian noise has variance `phi > 0`; independent half-normal factor entries
share variance `lambda_k`, with independent inverse-gamma hyperpriors of shape `a > 0`
and scale `b > 0`. Up to constants independent of the factors, the posterior is
`posteriorKernel = exp(-objective)`, where the objective has the loss term `SE / (2 phi)`,
with `SE` the squared Frobenius reconstruction error, and
`(energy_k + 2b) / (2 lambda_k) + ((M + 2T) / 2 + a + 1) log(lambda_k)` per component.

Each component variance is a fixed point of the relevance update
`(energy_k + 2b) / (M + 2T + 2a + 2)`. Variances reach their floor
`2b / (M + 2T + 2a + 2)` precisely for zero components, which are discarded without
changing the reconstruction. The retained run has a most frequently selected surviving
cluster count and the greatest posterior among runs with that count. Modal counts and
best fits may tie; any tied choice is allowed. Each retained cluster is interpreted by
its `qVariants` highest-weight variants and `qTraits` highest-weight signed trait
directions, retaining ties. Dimensions, restart count, and interpretation cutoffs are
positive; starts are realized draws, with no specified distribution or convergence claim.

Sources: M. S. Udler et al., "Type 2 diabetes genetic loci informed by multi-trait
associations point to disease mechanisms and subtypes: a soft clustering analysis",
PLoS Medicine (2018), e1002654, Materials and methods, "Variant and trait selection"
and "bNMF clustering", https://doi.org/10.1371/journal.pmed.1002654;
V. Y. F. Tan and C. Févotte, "Automatic relevance determination in nonnegative matrix
factorization with the beta-divergence", IEEE TPAMI 35 (2013), 1592–1605,
https://doi.org/10.1109/TPAMI.2012.240. -/
@[no_expose, nolint unusedArguments]
noncomputable def bayesianNMFClustering (M T K R qVariants qTraits : ℕ)
    (hM : 0 < M) (hT : 0 < T) (hK : 0 < K) (hR : 0 < R)
    (hqVariants : 0 < qVariants) (hqTraits : 0 < qTraits)
    (beta se : Fin M → Fin T → ℝ) (n : Fin T → ℝ)
    (hse : ∀ m t, 0 < se m t) (hn : ∀ t, 0 < n t)
    (phi a b : ℝ) (hphi : 0 < phi) (ha : 0 < a) (hb : 0 < b)
    (starts : Fin R → Factors M T K) (hstarts : ∀ r, Admissible (starts r)) :
    {out : ClusteringOutput M T K R //
      let Z := associations beta se n
      let X := signSplit Z
      let runs := out.1
      let selected := out.2.1
      let fit := runs selected
      let active := activeComponents a b fit
      (∀ m d, 0 ≤ X m d) ∧
      (∀ m t, Z m t = X m (t, true) - X m (t, false)) ∧
      (∀ p : Factors M T K,
        posteriorKernel X phi a b p = Real.exp (-objective X phi a b p)) ∧
      (∀ r, Admissible (runs r) ∧
        IsLocalMinOn (objective X phi a b) {p | Admissible p} (runs r) ∧
        objective X phi a b (runs r) ≤ objective X phi a b (starts r) ∧
        ∀ k, (runs r).2.2 k = varianceUpdate a b (runs r) k ∧
          varianceFloor M T a b ≤ (runs r).2.2 k ∧
          ((runs r).2.2 k = varianceFloor M T a b ↔
            (∀ m, (runs r).1 m k = 0) ∧ ∀ d, (runs r).2.1 k d = 0)) ∧
      (∀ m d, (∑ k ∈ active, fit.1 m k * fit.2.1 k d) = recon fit.1 fit.2.1 m d) ∧
      (∀ count : ℕ, countFrequency a b runs count ≤ countFrequency a b runs active.card) ∧
      (∀ r, (activeComponents a b (runs r)).card = active.card →
        objective X phi a b fit ≤ objective X phi a b (runs r)) ∧
      (∀ k, out.2.2.1 k =
        if k ∈ active then topWeights qVariants (fun m => fit.1 m k) else ∅) ∧
      (∀ k, out.2.2.2 k =
        if k ∈ active then topWeights qTraits (fit.2.1 k) else ∅)} :=
  let p := (exists_minimizer (K := K) ha hb hphi (signSplit (associations beta se n))).choose
  have hp := (exists_minimizer (K := K) ha hb hphi (signSplit (associations beta se n))).choose_spec
  let active := activeComponents a b p
  ⟨(fun _ => p, ⟨0, hR⟩,
      fun k => if k ∈ active then topWeights qVariants (fun m => p.1 m k) else ∅,
      fun k => if k ∈ active then topWeights qTraits (p.2.1 k) else ∅), by
    have hfix := hp.2.1
    have hfloor (k) : varianceFloor M T a b ≤ p.2.2 k := by
      rw [hfix k, varianceUpdate_eq]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (componentEnergy_nonneg p k))
        (relevanceDenominator_pos ha).le
    have hzero (k) : p.2.2 k = varianceFloor M T a b ↔
        (∀ m, p.1 m k = 0) ∧ ∀ d, p.2.1 k d = 0 := by
      rw [hfix k]
      refine (relevance_eq_floor_iff (relevanceDenominator_pos ha) (fun _ _ => sq_nonneg _)
        (fun _ _ => sq_nonneg _) k).trans ?_
      simp only [sq_eq_zero_iff]
      rfl
    refine ⟨fun m d => ?_, fun m t => ?_, posteriorKernel_eq _ _ _ _, fun _ => ⟨hp.1, ?_,
      hp.2.2 _ (hstarts _), fun k => ⟨hfix k, hfloor k, hzero k⟩⟩, fun m d => ?_, fun count => ?_,
      fun _ _ => le_rfl, fun _ => rfl, fun _ => rfl⟩
    · unfold signSplit
      split_ifs <;> exact le_max_right _ _
    · simp only [signSplit, ite_true, Bool.false_eq_true, ite_false]
      rw [max_zero_sub_eq_self]
    · exact IsMinOn.isLocalMinOn fun q hq => hp.2.2 q hq
    · refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hk' : ¬ varianceFloor M T a b < p.2.2 k := fun h =>
        hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
      rw [((hzero k).1 (le_antisymm (not_lt.1 hk') (hfloor k))).1 m, zero_mul]
    · refine Finset.card_le_card fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ r, rfl⟩⟩

end WantedExt.Biology.BayesianNMFClusteringWanted
