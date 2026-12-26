/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
public import MathlibExt.Probability.Distributions.BetaMoments
public import MathlibExt.Probability.Distributions.Dirichlet

/-!
# Three-class binomial mixture for tumor genotype counts

In SNVMix1 the observation at a site is a reference count at a fixed depth. The three
indices of `Fin 3`, in order, stand for `aa`, `ab`, `bb`. The component probabilities
are fitted, not fixed at one, one half and zero. No depth cutoff is part of the likelihood.
No universal concentration or termination claim follows. The two assignment-based
formulas in §2.3 are distinguished from soft MAP-EM with conventional Dirichlet and Beta
concentrations. Equation (3) is a posterior mean in that convention; the indicator in the
published equation (4) is an exponent, not a multiplier. `printedMuTerms_eq` quantifies the
difference.

Source: R. Goya et al., *SNVMix: predicting single nucleotide variants from next-generation
sequencing of tumors*, Bioinformatics 26 (2010), 730–736, §§2.1–2.3, Table 1 and equations
(1)–(4), https://doi.org/10.1093/bioinformatics/btq040.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.SNVMix

open Finset Convexity ProbabilityTheory MathlibExt.Probability.Statistics.Bayesian
open scoped unitInterval

/-- A reference count at known depth; the count cannot exceed the depth. -/
structure Site where
  depth : ℕ
  refCount : Fin (depth + 1)

/-- Class probabilities and the three conditional reference probabilities. -/
structure Parameters where
  mix : StdSimplex ℝ (Fin 3)
  mu : Fin 3 → I

/-- Equation (1): probability of this count under the class-conditional binomial law. -/
def component (θ : Parameters) (x : Site) (k : Fin 3) : ℝ :=
  (binomial x.depth (θ.mu k)).real {(x.refCount : ℕ)}

theorem component_eq (θ : Parameters) (x : Site) (k : Fin 3) :
    component θ x k = x.depth.choose x.refCount * (θ.mu k : ℝ) ^ (x.refCount : ℕ) *
      (1 - (θ.mu k : ℝ)) ^ (x.depth - x.refCount) :=
  binomial_real_singleton ..

/-- Marginalizing over the three latent classes gives the single-site likelihood. -/
def evidence (θ : Parameters) (x : Site) : ℝ :=
  finiteEvidence θ.mix.weights (component θ x)

/-- Equation (2): posterior class probabilities, defined only for possible observations. -/
def posterior (θ : Parameters) (x : Site) (h : 0 < evidence θ x) : StdSimplex ℝ (Fin 3) :=
  .ofWeights (finitePosterior θ.mix.weights (component θ x))
    (finitePosterior_nonneg θ.mix.nonneg fun _ => MeasureTheory.measureReal_nonneg)
    (sum_finitePosterior h.ne')

@[simp] theorem posterior_weights (θ : Parameters) (x : Site) (h : 0 < evidence θ x) (k : Fin 3) :
    (posterior θ x h).weights k = θ.mix.weights k * component θ x k / evidence θ x := by
  simp [posterior, finitePosterior, evidence]

/-- Posterior probability of a non-reference genotype. A calling threshold is a separate choice. -/
def variantProbability (θ : Parameters) (x : Site) (h : 0 < evidence θ x) : ℝ :=
  (posterior θ x h).weights 1 + (posterior θ x h).weights 2

/-- Observed likelihood, conditional on all depths, for independent sites. -/
def likelihood {T : ℕ} (θ : Parameters) (x : Fin T → Site) : ℝ := ∏ i, evidence θ (x i)

/-- Joint likelihood of the counts and a specified vector of latent classes. -/
def completeLikelihood {T : ℕ} (θ : Parameters) (x : Fin T → Site) (g : Fin T → Fin 3) : ℝ :=
  ∏ i, θ.mix.weights (g i) * component θ (x i) (g i)

theorem likelihood_eq_sum_completeLikelihood {T : ℕ} (θ : Parameters) (x : Fin T → Site) :
    likelihood θ x = ∑ g, completeLikelihood θ x g :=
  Fintype.prod_sum fun i k => θ.mix.weights k * component θ (x i) k

/-- Conventional Dirichlet concentrations for class weights and Beta shapes for each
reference probability. All six Beta shapes and all three concentrations are positive. -/
structure Prior where
  delta : Fin 3 → ℝ
  alpha : Fin 3 → ℝ
  beta : Fin 3 → ℝ
  delta_pos : ∀ k, 0 < delta k
  alpha_pos : ∀ k, 0 < alpha k
  beta_pos : ∀ k, 0 < beta k

/-- Hyperparameters in Table 1, ordered `aa`, `ab`, `bb`. -/
def defaultPrior : Prior where
  delta := ![1000, 100, 100]
  alpha := ![1000, 500, 1]
  beta := ![1, 500, 1000]
  delta_pos k := by fin_cases k <;> norm_num
  alpha_pos k := by fin_cases k <;> norm_num
  beta_pos k := by fin_cases k <;> norm_num

/-- Initialization at the Dirichlet and Beta means (§2.3). -/
def initial (p : Prior) : Parameters where
  mix := .normalize p.delta fun k => (p.delta_pos k).le
  mu k := ⟨p.alpha k / (p.alpha k + p.beta k),
    div_nonneg (p.alpha_pos k).le (add_pos (p.alpha_pos k) (p.beta_pos k)).le,
    (div_le_one (add_pos (p.alpha_pos k) (p.beta_pos k))).2 (by linarith [p.beta_pos k])⟩

/-- Hard assignments use a one-hot distribution at each site. The soft E-step uses `posterior`
instead; the two generally give different sufficient statistics. -/
def indicators {T : ℕ} (g : Fin T → Fin 3) (i : Fin T) : StdSimplex ℝ (Fin 3) :=
  .single (g i)

/-- Sufficient statistics for one component: assigned sites, successes and failures.
Fractional assignments use the same statistics with real rather than zero-one weights. -/
structure Counts where
  sites : ℝ
  successes : ℝ
  failures : ℝ

def counts {T : ℕ} (x : Fin T → Site) (r : Fin T → StdSimplex ℝ (Fin 3)) (k : Fin 3) : Counts :=
  ⟨∑ i, (r i).weights k, ∑ i, (r i).weights k * ((x i).refCount : ℕ),
    ∑ i, (r i).weights k * ((x i).depth - ((x i).refCount : ℕ) : ℕ)⟩

theorem counts_depth {T : ℕ} (x : Fin T → Site) (r : Fin T → StdSimplex ℝ (Fin 3)) (k : Fin 3) :
    (counts x r k).successes + (counts x r k).failures = ∑ i, (r i).weights k * (x i).depth := by
  unfold counts
  simp only [← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i _
  rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (x i).refCount.isLt)]

/-- Powers of the class probabilities and of the two count probabilities (reference, other)
in the conjugate M-step objective, after constants independent of the candidate are dropped. -/
structure Powers where
  classes : Fin 3 → ℝ
  outcomes : Fin 3 → Fin 2 → ℝ

/-- Posterior exponents for ordinary Dirichlet and Beta *concentrations*: every shape
enters the log density with one subtracted. The assignment weights may be hard or soft. -/
def powers {T : ℕ} (p : Prior) (x : Fin T → Site) (r : Fin T → StdSimplex ℝ (Fin 3)) : Powers where
  classes k := (counts x r k).sites + p.delta k - 1
  outcomes k := ![(counts x r k).successes + p.alpha k - 1,
    (counts x r k).failures + p.beta k - 1]

/-- Multiplicative form of the parameter-dependent part of the expected complete-data
log posterior. For nonnegative exponents it extends to the boundary with `0 ^ 0 = 1`. -/
def Powers.kernel (w : Powers) (θ : Parameters) : ℝ :=
  (∏ k, θ.mix.weights k ^ w.classes k) *
    ∏ k, (θ.mu k : ℝ) ^ w.outcomes k 0 * (1 - (θ.mu k : ℝ)) ^ w.outcomes k 1

/-- The closed simplex admits the normalized-exponent mode when all exponents are
nonnegative, including when a coordinate of the mode is zero. -/
structure Powers.Regular (w : Powers) : Prop where
  classes : ∀ k, 0 ≤ w.classes k
  outcomes : ∀ k j, 0 ≤ w.outcomes k j

/-- The conjugate MAP M-step. On an entirely flat factor any point maximizes the objective;
normalization selects the uniform point for that factor. -/
def Powers.mode (w : Powers) (h : w.Regular) : Parameters where
  mix := .normalize w.classes h.classes
  mu k := let q := StdSimplex.normalize (w.outcomes k) (h.outcomes k)
          ⟨q.weights 0, q.nonneg 0, q.weights_apply_le_one 0⟩

private theorem mode_compl (w : Powers) (h : w.Regular) (k : Fin 3) :
    1 - ((w.mode h).mu k : ℝ) = StdSimplex.normalizeWeights (w.outcomes k) 1 := by
  change 1 - (StdSimplex.normalize _ _).weights 0 = _
  simp only [StdSimplex.normalize_weights]
  have ht := StdSimplex.sum_normalizeWeights (h.outcomes k)
  rw [Fin.sum_univ_two] at ht
  linarith

/-- The normalized class exponents in the M-step for conventional Dirichlet shapes.
Compare the `- 1` here with `paperMix_weights`. -/
theorem mode_mix_eq {T : ℕ} (p : Prior) (x : Fin T → Site) (r : Fin T → StdSimplex ℝ (Fin 3))
    (h : (powers p x r).Regular) (k : Fin 3) (hs : 0 < ∑ j, (powers p x r).classes j) :
    ((powers p x r).mode h).mix.weights k = ((counts x r k).sites + p.delta k - 1) /
      ∑ j, ((counts x r j).sites + p.delta j - 1) :=
  StdSimplex.normalizeWeights_of_pos hs k

private theorem sum_outcomes {T : ℕ} (p : Prior) (x : Fin T → Site)
    (r : Fin T → StdSimplex ℝ (Fin 3)) (k : Fin 3) :
    ∑ j, (powers p x r).outcomes k j =
      (∑ i, (r i).weights k * (x i).depth) + p.alpha k + p.beta k - 2 := by
  rw [Fin.sum_univ_two, ← counts_depth]
  change _ + _ - 1 + (_ + _ - 1) = _
  ring

/-- On every nonflat Beta factor the mode is adjusted successes divided by the adjusted
read depth, including endpoint modes. On a flat factor that quotient is undefined. -/
theorem mode_mu_eq {T : ℕ} (p : Prior) (x : Fin T → Site) (r : Fin T → StdSimplex ℝ (Fin 3))
    (h : (powers p x r).Regular) (k : Fin 3)
    (hd : 0 < (∑ i, (r i).weights k * (x i).depth) + p.alpha k + p.beta k - 2) :
    (((powers p x r).mode h).mu k : ℝ) = ((counts x r k).successes + p.alpha k - 1) /
      ((∑ i, (r i).weights k * (x i).depth) + p.alpha k + p.beta k - 2) := by
  have ht := sum_outcomes p x r k
  change (StdSimplex.normalize _ _).weights 0 = _
  rw [StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos (ht ▸ hd), ht]
  rfl

/-- The conjugate mode maximizes the full product, not just each class weight separately. -/
theorem Powers.kernel_le_mode (w : Powers) (h : w.Regular) (θ : Parameters) :
    w.kernel θ ≤ w.kernel (w.mode h) := by
  apply mul_le_mul
  · exact StdSimplex.prod_rpow_le_prod_rpow_normalizeWeights h.classes θ.mix.nonneg
      θ.mix.total_of_fintype
  · apply prod_le_prod₀
    · intro k _
      exact mul_nonneg (Real.rpow_nonneg (θ.mu k).2.1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr (θ.mu k).2.2) _)
    · intro k _
      have hu : ∀ j : Fin 2, 0 ≤ ![(θ.mu k : ℝ), 1 - (θ.mu k : ℝ)] j := by
        intro j
        fin_cases j
        · exact (θ.mu k).2.1
        · exact sub_nonneg.mpr (θ.mu k).2.2
      have hs : ∑ j : Fin 2, ![(θ.mu k : ℝ), 1 - (θ.mu k : ℝ)] j = 1 := by
        simp [Fin.sum_univ_two]
      have hb := StdSimplex.prod_rpow_le_prod_rpow_normalizeWeights (h.outcomes k) hu hs
      rw [Fin.prod_univ_two, Fin.prod_univ_two] at hb
      rw [mode_compl]
      exact hb
  · exact prod_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (θ.mu k).2.1 _)
      (Real.rpow_nonneg (sub_nonneg.mpr (θ.mu k).2.2) _)
  · exact prod_nonneg fun k _ => Real.rpow_nonneg ((w.mode h).mix.nonneg k) _

/-- Equation (3), with the pseudocounts added as printed. Under the ordinary
`Dirichlet(delta)` convention these are posterior *means*, not posterior modes. -/
def paperMix {T : ℕ} (p : Prior) (g : Fin T → Fin 3) : StdSimplex ℝ (Fin 3) :=
  .normalize (fun k => (univ.filter fun i => g i = k).card + p.delta k)
    fun k => add_nonneg (Nat.cast_nonneg _) (p.delta_pos k).le

theorem paperMix_weights {T : ℕ} (p : Prior) (g : Fin T → Fin 3) (k : Fin 3) :
    (paperMix p g).weights k = ((univ.filter fun i => g i = k).card + p.delta k) /
      ∑ j : Fin 3, ((univ.filter fun i => g i = j).card + p.delta j) := by
  apply StdSimplex.normalizeWeights_of_pos
  exact sum_pos (fun j _ => add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (p.delta_pos j))
    univ_nonempty

/-- Equation (4) as typeset: the indicator is an *exponent*. An unassigned site contributes
one to each sum. The roadmap's indicator-weighted Beta mode is `mode_mu_eq` instead. The
printed ratio is a candidate probability only if the denominator and range are admissible. -/
def printedMuTerms {T : ℕ} (p : Prior) (x : Fin T → Site) (g : Fin T → Fin 3) (k : Fin 3) : ℝ × ℝ :=
  ((∑ i, (((x i).refCount : ℕ) : ℝ) ^ (if g i = k then 1 else 0 : ℕ)) + p.alpha k - 1,
    (∑ i, ((x i).depth : ℝ) ^ (if g i = k then 1 else 0 : ℕ)) + p.alpha k + p.beta k - 2)

/-- Given class assignments, the literal published updates, without silently dividing by zero
or returning an invalid probability. -/
def printedUpdate {T : ℕ} (p : Prior) (x : Fin T → Site) (g : Fin T → Fin 3) : Option Parameters :=
  if h : ∀ k, let (a, d) := printedMuTerms p x g k
              d ≠ 0 ∧ a / d ∈ Set.Icc (0 : ℝ) 1 then
    some ⟨paperMix p g, fun k => ⟨_, (h k).2⟩⟩
  else none

/-- One soft MAP-EM step: compute the responsibilities at the *old* parameters, then maximize
at fixed responsibilities. The explicit hypotheses exclude impossible observations and
singular posterior factors; zero exponents are allowed. -/
def emStep {T : ℕ} (p : Prior) (x : Fin T → Site) (old : Parameters)
    (hE : ∀ i, 0 < evidence old (x i))
    (h : (powers p x fun i => posterior old (x i) (hE i)).Regular) : Parameters :=
  (powers p x fun i => posterior old (x i) (hE i)).mode h

/-- The unnormalized complete-data posterior: joint count-and-assignment likelihood times
independent Dirichlet and Beta density kernels. Use it on the interior, or its continuous
extension for prior shapes at least one. Normalizers do not depend on the fitted parameters. -/
def completeScore {T : ℕ} (p : Prior) (x : Fin T → Site) (g : Fin T → Fin 3) (θ : Parameters) : ℝ :=
  completeLikelihood θ x g *
    (∏ k, θ.mix.weights k ^ (p.delta k - 1)) *
    ∏ k, (θ.mu k : ℝ) ^ (p.alpha k - 1) * (1 - (θ.mu k : ℝ)) ^ (p.beta k - 1)

/-- Stopping comparison in §2.3. For positive scores, nonincrease of the score is equivalent
to nonincrease of its logarithm. This criterion does not assert that it is eventually met. -/
theorem completeScore_stops_iff {T : ℕ} (p : Prior) (x : Fin T → Site) (g g' : Fin T → Fin 3)
    (θ θ' : Parameters) (h : 0 < completeScore p x g θ) (h' : 0 < completeScore p x g' θ') :
    Real.log (completeScore p x g' θ') ≤ Real.log (completeScore p x g θ) ↔
      completeScore p x g' θ' ≤ completeScore p x g θ :=
  Real.log_le_log_iff h' h

/-- The prior log density up to additive normalizing constants, on the interior. -/
def priorLogKernel (p : Prior) (θ : Parameters) : ℝ :=
  ∑ k, ((p.delta k - 1) * Real.log (θ.mix.weights k) +
    (p.alpha k - 1) * Real.log (θ.mu k) + (p.beta k - 1) * Real.log (1 - (θ.mu k : ℝ)))

/-- On interior candidate parameters, the expected complete-data log posterior up to a constant:
weight each site's complete log likelihood by its responsibilities and add the log prior once.
At the boundary `Real.log 0 = 0`, not negative infinity, so this real expression need not be
the statistical objective. Use `Powers.kernel_le_mode` for regular boundary modes. -/
def auxiliary {T : ℕ} (p : Prior) (x : Fin T → Site) (r : Fin T → StdSimplex ℝ (Fin 3))
    (θ : Parameters) : ℝ :=
  (∑ i, ∑ k, (r i).weights k * Real.log (θ.mix.weights k * component θ (x i) k)) +
    priorLogKernel p θ

/-- Interior candidate parameters, so that every log factor is a genuine real logarithm. -/
def Parameters.Interior (θ : Parameters) : Prop :=
  ∀ k, 0 < θ.mix.weights k ∧ 0 < (θ.mu k : ℝ) ∧ (θ.mu k : ℝ) < 1

private theorem log_joint (θ : Parameters) (hθ : θ.Interior) (x : Site) (k : Fin 3) :
    Real.log (θ.mix.weights k * component θ x k) =
      Real.log (x.depth.choose x.refCount) + Real.log (θ.mix.weights k) +
        (x.refCount : ℕ) * Real.log (θ.mu k) +
        ((x.depth - (x.refCount : ℕ) : ℕ) : ℝ) * Real.log (1 - (θ.mu k : ℝ)) := by
  have hc : 0 < (x.depth.choose x.refCount : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ x.refCount.isLt)
  obtain ⟨hπ, hμ, hcμ⟩ := hθ k
  have hq := sub_pos.mpr hcμ
  rw [component_eq, Real.log_mul hπ.ne' (by positivity), Real.log_mul (by positivity)
      (pow_ne_zero _ hq.ne'), Real.log_mul hc.ne' (pow_ne_zero _ hμ.ne'),
    Real.log_pow, Real.log_pow]
  ring

private theorem log_kernel (w : Powers) (θ : Parameters) (hθ : θ.Interior) :
    Real.log (w.kernel θ) = ∑ k, (w.classes k * Real.log (θ.mix.weights k) +
      w.outcomes k 0 * Real.log (θ.mu k) + w.outcomes k 1 * Real.log (1 - (θ.mu k : ℝ))) := by
  have hp k := Real.rpow_pos_of_pos (hθ k).1 (w.classes k)
  have hm k := Real.rpow_pos_of_pos (hθ k).2.1 (w.outcomes k 0)
  have hq k := Real.rpow_pos_of_pos (sub_pos.mpr (hθ k).2.2) (w.outcomes k 1)
  rw [Powers.kernel, Real.log_mul (prod_pos fun k _ => hp k).ne'
    (prod_pos fun k _ => mul_pos (hm k) (hq k)).ne',
    Real.log_prod (fun k _ => (hp k).ne'), Real.log_prod (fun k _ => (mul_pos (hm k) (hq k)).ne'),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [Real.log_mul (hm k).ne' (hq k).ne', Real.log_rpow (hθ k).1, Real.log_rpow (hθ k).2.1,
    Real.log_rpow (sub_pos.mpr (hθ k).2.2), add_assoc]

/-- Regrouping the actual weighted binomial log likelihood gives precisely the conjugate
exponents, plus one log binomial coefficient per site. This constant is independent of the
candidate parameters because each site's responsibilities sum to one. -/
theorem auxiliary_eq {T : ℕ} (p : Prior) (x : Fin T → Site) (r : Fin T → StdSimplex ℝ (Fin 3))
    (θ : Parameters) (hθ : θ.Interior) : auxiliary p x r θ =
      (∑ i, Real.log ((x i).depth.choose (x i).refCount)) + Real.log ((powers p x r).kernel θ) := by
  let L (i : Fin T) (k : Fin 3) := Real.log (θ.mix.weights k) +
    ((x i).refCount : ℕ) * Real.log (θ.mu k) +
    (((x i).depth - ((x i).refCount : ℕ) : ℕ) : ℝ) * Real.log (1 - (θ.mu k : ℝ))
  have site (i : Fin T) : ∑ k, (r i).weights k * Real.log (θ.mix.weights k * component θ (x i) k) =
      Real.log ((x i).depth.choose (x i).refCount) + ∑ k, (r i).weights k * L i k := by
    simp_rw [log_joint θ hθ, add_assoc, mul_add, sum_add_distrib, ← sum_mul, (r i).total_of_fintype]
    simp [L, mul_add, sum_add_distrib, add_assoc]
  simp only [auxiliary, site, sum_add_distrib, add_assoc]
  congr 1
  rw [log_kernel _ θ hθ, sum_comm, priorLogKernel, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  change (∑ i, (r i).weights k * L i k) + _ =
    ((∑ i, (r i).weights k) + p.delta k - 1) * _ +
    ((∑ i, (r i).weights k * ((x i).refCount : ℕ)) + p.alpha k - 1) * _ +
    ((∑ i, (r i).weights k * (((x i).depth - ((x i).refCount : ℕ) : ℕ) : ℝ)) + p.beta k - 1) * _
  simp only [L, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
  ring

/-- A full posterior-responsibility step maximizes the auxiliary objective over interior
competitors when the selected M-step itself is interior. `Powers.kernel_le_mode` also covers
boundary modes without evaluating a logarithm at zero. -/
theorem auxiliary_le_emStep {T : ℕ} (p : Prior) (x : Fin T → Site) (old : Parameters)
    (hE : ∀ i, 0 < evidence old (x i))
    (h : (powers p x fun i => posterior old (x i) (hE i)).Regular)
    (hnew : (emStep p x old hE h).Interior) (θ : Parameters) (hθ : θ.Interior) :
    auxiliary p x (fun i => posterior old (x i) (hE i)) θ ≤
      auxiliary p x (fun i => posterior old (x i) (hE i)) (emStep p x old hE h) := by
  rw [auxiliary_eq p x _ θ hθ, auxiliary_eq p x _ _ hnew]
  apply add_le_add_right
  apply Real.log_le_log
  · exact mul_pos (prod_pos fun k _ => Real.rpow_pos_of_pos (hθ k).1 _)
      (prod_pos fun k _ => mul_pos (Real.rpow_pos_of_pos (hθ k).2.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr (hθ k).2.2) _))
  · exact Powers.kernel_le_mode _ h θ

/-- One-hot indicators reproduce the number of sites assigned to a class. -/
theorem counts_indicators_sites {T : ℕ} (x : Fin T → Site) (g : Fin T → Fin 3) (k : Fin 3) :
    (counts x (indicators g) k).sites = (univ.filter fun i => g i = k).card := by
  simp [counts, indicators, StdSimplex.single, Finsupp.single_apply, sum_boole, eq_comm]

/-- The assignment update with the *indicator-weighted* counts: equation (3) for the class
weights and the conjugate Beta ratio for each nonflat component. This is not asserted to be a
joint MAP update for conventional Dirichlet concentrations. -/
def assignedUpdate {T : ℕ} (p : Prior) (x : Fin T → Site) (g : Fin T → Fin 3)
    (h : ∀ k j, 0 ≤ (powers p x (indicators g)).outcomes k j) : Parameters :=
  let w := powers p x (indicators g)
  let v : Powers := ⟨fun k => (counts x (indicators g) k).sites + p.delta k, w.outcomes⟩
  v.mode ⟨fun k => by
    change 0 ≤ (counts x (indicators g) k).sites + p.delta k
    rw [counts_indicators_sites]
    exact add_nonneg (Nat.cast_nonneg _) (p.delta_pos k).le, h⟩

theorem assignedUpdate_mix {T : ℕ} (p : Prior) (x : Fin T → Site) (g : Fin T → Fin 3)
    (h : ∀ k j, 0 ≤ (powers p x (indicators g)).outcomes k j) :
    (assignedUpdate p x g h).mix = paperMix p g := by
  simp [assignedUpdate, Powers.mode, paperMix, counts_indicators_sites]

theorem assignedUpdate_mu_eq {T : ℕ} (p : Prior) (x : Fin T → Site) (g : Fin T → Fin 3)
    (h : ∀ k j, 0 ≤ (powers p x (indicators g)).outcomes k j) (k : Fin 3)
    (hd : 0 < (∑ i, (indicators g i).weights k * (x i).depth) + p.alpha k + p.beta k - 2) :
    ((assignedUpdate p x g h).mu k : ℝ) = ((counts x (indicators g) k).successes + p.alpha k - 1) /
      ((∑ i, (indicators g i).weights k * (x i).depth) + p.alpha k + p.beta k - 2) := by
  have ht := sum_outcomes p x (indicators g) k
  exact (StdSimplex.normalizeWeights_of_pos (ht ▸ hd) 0).trans (by rw [ht]; rfl)

open MeasureTheory

/-- Conditional on the assignments, (3) is the mean under the updated Dirichlet law. -/
theorem dirichlet_mean_eq_paperMix {T : ℕ} (p : Prior) (g : Fin T → Fin 3) (k : Fin 3) :
    ∫⁻ t, ENNReal.ofReal (t k) ∂dirichletMeasure
      (fun j => (univ.filter fun i => g i = j).card + p.delta j) =
      ENNReal.ofReal ((paperMix p g).weights k) := by
  rw [paperMix_weights]
  exact lintegral_dirichletMeasure_apply
    (fun j => add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (p.delta_pos j)) k

theorem initial_mu_eq_mean (p : Prior) (k : Fin 3) :
    (∫ u, u ∂betaMeasure (p.alpha k) (p.beta k)) = ((initial p).mu k : ℝ) :=
  integral_id_betaMeasure (p.alpha_pos k) (p.beta_pos k)

/-- A hard fit can specify a posterior-maximizing assignment without making a tie unique.
The update functions themselves take `g` explicitly and do not impose this choice. -/
def IsMAPAssignment {T : ℕ} (θ : Parameters) (x : Fin T → Site)
    (hE : ∀ i, 0 < evidence θ (x i)) (g : Fin T → Fin 3) : Prop :=
  ∀ i k, (posterior θ (x i) (hE i)).weights k ≤ (posterior θ (x i) (hE i)).weights (g i)

/-- The non-reference score is one minus the posterior probability of `aa`. -/
theorem variantProbability_eq (θ : Parameters) (x : Site) (h : 0 < evidence θ x) :
    variantProbability θ x h = 1 - (posterior θ x h).weights 0 := by
  have hs := (posterior θ x h).total_of_fintype
  rw [Fin.sum_univ_three] at hs
  unfold variantProbability
  linarith

/-- One hard-assignment pass using the printed updates. Each chosen class must have positive
posterior mass at its site. Within that support the choice is supplied by the caller: this
does not assume argmax selection or a tie rule. Retain the labels for comparing complete-data
scores. An impossible site, unsupported assignment, or undefined update gives no next state. -/
def paperStep {T : ℕ} (p : Prior) (x : Fin T → Site) (θ : Parameters)
    (assign : (Fin T → StdSimplex ℝ (Fin 3)) → Fin T → Fin 3) :
    Option ((Fin T → Fin 3) × Parameters) :=
  if h : ∀ i, 0 < evidence θ (x i) then
    let r := fun i => posterior θ (x i) (h i)
    let g := assign r
    if ∀ i, 0 < (r i).weights (g i) then
      (printedUpdate p x g).map fun θ' => (g, θ')
    else none
  else none

/-- Shapes at least one suffice for a regular M-step, even for empty components or zero depth. -/
theorem powers_regular_of_one_le {T : ℕ} (p : Prior) (x : Fin T → Site)
    (r : Fin T → StdSimplex ℝ (Fin 3)) (hd : ∀ k, 1 ≤ p.delta k)
    (ha : ∀ k, 1 ≤ p.alpha k) (hb : ∀ k, 1 ≤ p.beta k) : (powers p x r).Regular := by
  constructor
  · intro k
    change 0 ≤ (∑ i, (r i).weights k) + p.delta k - 1
    exact sub_nonneg.mpr ((hd k).trans (le_add_of_nonneg_left
      (sum_nonneg fun i _ => (r i).nonneg k)))
  · intro k j
    fin_cases j
    · change 0 ≤ (∑ i, (r i).weights k * ((x i).refCount : ℕ)) + p.alpha k - 1
      exact sub_nonneg.mpr ((ha k).trans (le_add_of_nonneg_left
        (sum_nonneg fun i _ => mul_nonneg ((r i).nonneg k) (Nat.cast_nonneg _))))
    · change 0 ≤ (∑ i, (r i).weights k * (((x i).depth - ((x i).refCount : ℕ) : ℕ) : ℝ)) +
        p.beta k - 1
      exact sub_nonneg.mpr ((hb k).trans (le_add_of_nonneg_left
        (sum_nonneg fun i _ => mul_nonneg ((r i).nonneg k) (Nat.cast_nonneg _))))

private theorem sum_indicator_power {T : ℕ} (g : Fin T → Fin 3) (k : Fin 3) (v : Fin T → ℕ) :
    (∑ i, (v i : ℝ) ^ (if g i = k then 1 else 0 : ℕ)) =
      (∑ i, (indicators g i).weights k * v i) + (univ.filter fun i => g i ≠ k).card := by
  rw [← sum_boole (R := ℝ), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : g i = k <;> simp [indicators, StdSimplex.single, hi]

/-- With hard assignments, equation (4)'s exponent convention adds the number of sites
outside the class to *both* adjusted sums, relative to the indicator-weighted formula. -/
theorem printedMuTerms_eq {T : ℕ} (p : Prior) (x : Fin T → Site) (g : Fin T → Fin 3) (k : Fin 3) :
    let other : ℝ := (univ.filter fun i => g i ≠ k).card
    printedMuTerms p x g k = ((counts x (indicators g) k).successes + other + p.alpha k - 1,
      (∑ i, (indicators g i).weights k * (x i).depth) + other + p.alpha k + p.beta k - 2) := by
  simp only [printedMuTerms, sum_indicator_power, counts]

end Domains.Biology.CancerGenomics.SNVMix
