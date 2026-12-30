/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Domains.Biology.Phylogenetics.SubstitutionModels
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Independence.InfinitePi
import Domains.Biology.Phylogenetics.GTRLogDetRecovery
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkovJumps

/-!
# Discrete-trait phylogeographic diffusion

A discrete trait on finitely many locations evolves along a rooted phylogeny with branch lengths
as a reversible continuous-time Markov chain with generator `μ • gtrRate π s`. This file builds the
model from independent jump-and-hold drivers on the branches, next to an independent sequence
alignment on the same tree, and proves the properties of the generator, of its transition function
and of its paths, the tree likelihoods and the factorization of the unnormalized posterior.

## Main definitions

All names below are in the namespace `WantedExt.Biology.PhylogeographicDiffusionWanted`.

* `NonnegativeLengths`, `tipLabels`: nonnegative branch lengths and the tip labels of a tree.
* `rateGraph`: the graph on the locations that joins two of them when a rate between them is
  positive.
* `jumpCount`: the number of jumps of the chain in `(0, t]`.
* `TreeInput`, `treeInputLaw`: a root state with one jump-and-hold driver for each branch, and
  their law.
* `tipsMatch`, `observedTips`: the event that the evolution along the tree gives the observed tip
  states.
* `alignmentInputLaw`, `jointInputLaw`, `observedData`: independent alignment columns, the joint law
  of the sequences and the locations, and the event of observing both data sets.
* `posteriorWeight`: the unnormalized posterior.

## Main results

* `phylogeographicDiffusion`: the generator is a reversible rate matrix with stationary
  distribution `π`, stationary jump rate `μ` and a real eigendecomposition. Its jump-and-hold paths
  start with an exponential holding time, jump from `a` to `b` with probability `Q a b / (-Q a a)`,
  do not explode, and have the CTMC finite-dimensional distributions and the stationary mean number
  `μ * t` of jumps. Its rate graph is connected, and its transition function converges to `π` from
  every start. The probability of the observed tips is Felsenstein's likelihood, and the
  unnormalized posterior is the product of the two likelihoods and the prior densities.

## Implementation notes

The hypotheses `hA`, `hN`, `htaxa` and `hpriors` of `phylogeographicDiffusion` describe the model
and are not used in its proof: `hA` follows from `hπseqsum` and `hN` from the tree `τ`, and the
conclusion holds without `htaxa` and `hpriors`.

## References

The docstring of `phylogeographicDiffusion` names the sources of the model and of the
jump-and-hold construction.
-/

@[expose] public section

namespace WantedExt.Biology.PhylogeographicDiffusionWanted

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology
open Cslib.Bioinformatics.Phylogenetics
open FelsensteinPruning MathlibExt.Biology.Phylogenetics.SubstitutionModels
open MathlibExt.Biology.Phylogenetics.GTRLogDetRecovery (isSymm_conj_sqrt)
open scoped ENNReal NNReal

/-- Nonnegative elapsed times on every edge of the shared phylogeny. -/
def NonnegativeLengths {L : Type*} : BranchLengthTree L → Prop
  | .leaf _ => True
  | .node t l u r => 0 ≤ t ∧ NonnegativeLengths l ∧ 0 ≤ u ∧ NonnegativeLengths r

/-- Tip labels, retaining multiplicities. -/
def tipLabels {L : Type*} : BranchLengthTree L → List L
  | .leaf l => [l]
  | .node _ l _ r => tipLabels l ++ tipLabels r

/-- An edge joins distinct states when either directed rate is positive. -/
def rateGraph {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) : SimpleGraph (Fin K) where
  Adj a b := a ≠ b ∧ (0 < Q a b ∨ 0 < Q b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Number of jumps in `(0,t]`; non-explosion makes this set finite almost surely. -/
noncomputable def jumpCount {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (a : Fin K)
    (ω : ℕ → (Fin K → Fin K) × ℝ) (t : ℝ≥0) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ ctmcJumpTime Q a ω n ≤ (t : ℝ≥0∞)}

/-- A root state and a sequence of independent branch drivers. Branches use binary-heap
indices, with the root indexed by `0`. -/
abbrev TreeInput (K : ℕ) := Fin K × (ℕ → ℕ → (Fin K → Fin K) × ℝ)

/-- The root has law `ρ`; all branch drivers are independent CTMC input sequences. -/
noncomputable def treeInputLaw {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : IsRateMatrix Q) (ρ : PMF (Fin K)) : Measure (TreeInput K) :=
  ρ.toMeasure.prod (Measure.infinitePi fun _ : ℕ => ctmcInputMeasure hQ)

/-- Observed tips produced by independent branch evolution, conditioned on the current
ancestral state. Both sequence and geographic evolution use the same timed tree. -/
noncomputable def tipsMatch {K N : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (Y : Fin N → Fin K) : BranchLengthTree (Fin N) → Fin K →
      (ℕ → ℕ → (Fin K → Fin K) × ℝ) → ℕ → Prop
  | .leaf l, a, _, _ => a = Y l
  | .node t l u r, a, ω, v =>
      tipsMatch Q Y l (ctmcPath Q a (ω (2 * v + 1)) t.toNNReal) ω (2 * v + 1) ∧
      tipsMatch Q Y r (ctmcPath Q a (ω (2 * v + 2)) u.toNNReal) ω (2 * v + 2)

/-- The event that the root and branch inputs yield the supplied tip observations. -/
def observedTips {K N : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (τ : BranchLengthTree (Fin N)) (Y : Fin N → Fin K) : Set (TreeInput K) :=
  {x | tipsMatch Q Y τ x.1 x.2 0}

/-- Independent alignment columns, conditionally on the fixed tree and sequence parameters. -/
noncomputable def alignmentInputLaw {A : ℕ} {Q : Matrix (Fin A) (Fin A) ℝ}
    (hQ : IsRateMatrix Q) (ρ : PMF (Fin A)) (M : ℕ) : Measure (Fin M → TreeInput A) :=
  Measure.pi fun _ => treeInputLaw hQ ρ

/-- Conditional joint sampling law: sequence and location inputs are independent. -/
noncomputable def jointInputLaw {K A : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    {Qseq : Matrix (Fin A) (Fin A) ℝ} (hQ : IsRateMatrix Q) (hSeq : IsRateMatrix Qseq)
    (ρ : PMF (Fin K)) (ρseq : PMF (Fin A)) (M : ℕ) :
    Measure ((Fin M → TreeInput A) × TreeInput K) :=
  (alignmentInputLaw hSeq ρseq M).prod (treeInputLaw hQ ρ)

/-- The event of observing the whole alignment and the geographic tip states. -/
def observedData {K A N M : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (Qseq : Matrix (Fin A) (Fin A) ℝ) (τ : BranchLengthTree (Fin N))
    (D : Fin M → Fin N → Fin A) (Y : Fin N → Fin K) :
    Set ((Fin M → TreeInput A) × TreeInput K) :=
  {x | (∀ k, x.1 k ∈ observedTips Qseq τ (D k)) ∧ x.2 ∈ observedTips Q τ Y}

/-- Unnormalized posterior weight: conditional joint data probability times the tree,
geographic-rate, sequence-rate and clock/coalescent-parameter prior densities.
Normalization by the data evidence is deliberately not part of this definition. -/
noncomputable def posteriorWeight {K A N M : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    {Qseq : Matrix (Fin A) (Fin A) ℝ} (hQ : IsRateMatrix Q) (hSeq : IsRateMatrix Qseq)
    (ρ : PMF (Fin K)) (ρseq : PMF (Fin A)) (τ : BranchLengthTree (Fin N))
    (D : Fin M → Fin N → Fin A) (Y : Fin N → Fin K)
    (pTree pGeo pSeq pParameters : ℝ) : ℝ :=
  (jointInputLaw hQ hSeq ρ ρseq M).real (observedData Q Qseq τ D Y) *
    pTree * pGeo * pSeq * pParameters

/-! ### The transition function of a reversible generator -/

section Generator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → ℝ} {Q : Matrix ι ι ℝ}

/-- A matrix in detailed balance with a positive vector has a real eigendecomposition, which
diagonalizes its transition function at every time. -/
private theorem exists_eigendecomposition (hπ : ∀ i, 0 < π i) (hQ : IsDetailedBalance π Q) :
    ∃ V : Matrix ι ι ℝ, IsUnit V ∧ ∃ d : ι → ℝ, Q = V * diagonal d * V⁻¹ ∧
      ∀ t : ℝ, ctmcTransition Q t = V * diagonal (fun a => Real.exp (t * d a)) * V⁻¹ := by
  set D : Matrix ι ι ℝ := diagonal fun i => √(π i)
  set E : Matrix ι ι ℝ := diagonal fun i => (√(π i))⁻¹
  have hED : E * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (Real.sqrt_pos.2 (hπ i)).ne')
  have hS : (D * Q * E).IsHermitian := isHermitian_iff_isSymm.2 (isSymm_conj_sqrt hπ hQ)
  set U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : U * star U = 1 := (mem_unitaryGroup_iff (A := U)).1 hS.eigenvectorUnitary.2
  obtain ⟨d, hspec⟩ : ∃ d : ι → ℝ, D * Q * E = U * diagonal d * star U := by
    have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact ⟨_, h⟩
  have hV : E * U * (star U * D) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul, hED]
  have hVu : IsUnit (E * U) := (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse hV)
  have hQV : Q = E * U * diagonal d * (E * U)⁻¹ := by
    calc Q = E * (D * Q * E) * D := by
          rw [Matrix.mul_assoc D, ← Matrix.mul_assoc E, hED, Matrix.one_mul, Matrix.mul_assoc, hED,
            Matrix.mul_one]
      _ = _ := by rw [hspec, inv_eq_right_inv hV]; simp only [Matrix.mul_assoc]
  refine ⟨E * U, hVu, d, hQV, fun t => ?_⟩
  rw [ctmcTransition]
  conv_lhs => rw [hQV, ← Matrix.smul_mul, ← Matrix.mul_smul, exp_conj _ _ hVu, ← diagonal_smul,
    exp_diagonal]
  congr 3
  funext a
  simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- If all off-diagonal rates are positive, the transition function converges to the stationary
distribution from every start. -/
private theorem tendsto_ctmcTransition_of_pos (hQ : IsRateMatrix Q)
    (hoff : ∀ i j, i ≠ j → 0 < Q i j) (hπ : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1)
    (hstat : π ᵥ* Q = 0) (i j : ι) :
    Tendsto (fun t => ctmcTransition Q t i j) atTop (𝓝 (π j)) := by
  have hπ1 : ∀ i, π i ≤ 1 := fun i => hsum ▸ single_le_sum (fun k _ => hπ k) (mem_univ i)
  -- a rate `c > 0` below every off-diagonal rate
  obtain ⟨c, hcQ, hc⟩ : ∃ c : ℝ, (∀ i j, i ≠ j → c ≤ Q i j) ∧ 0 < c := by
    have h : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → c ≤ Q i j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun c h => absurd hij h
      · filter_upwards [Ioc_mem_nhdsGT (hoff i j hij)] with c hc _ using hc.2
    exact (h.and self_mem_nhdsWithin).exists
  -- `Q = R + c • (J - 1)`, where every row of `J` is `π` and `R` is a rate matrix
  set J : Matrix ι ι ℝ := vecMulVec 1 π
  have hJ : ∀ i j, J i j = π j := fun i j => by simp [J]
  set R : Matrix ι ι ℝ := Q + c • (1 : Matrix ι ι ℝ) - c • J
  have hR : IsRateMatrix R := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h1 := hcQ i j hij
      have h2 := mul_le_mul_of_nonneg_left (hπ1 j) hc.le
      simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij, hJ,
        smul_eq_mul]
      linarith
    · simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hJ, smul_eq_mul,
        sum_sub_distrib, sum_add_distrib, hQ.sum_row, ← mul_sum, hsum, Matrix.one_apply,
        sum_ite_eq, mem_univ, ite_true]
      ring
  have hJQ : J * Q = 0 := by rw [vecMulVec_mul, hstat, vecMulVec_zero]
  have hRJ : R * J = 0 := by rw [mul_vecMulVec, hR.mulVec_one, zero_vecMulVec]
  have hsemi : ∀ t : ℝ, SemiconjBy (1 - J) (t • Q) (t • (R + (-c) • (1 : Matrix ι ι ℝ))) := by
    intro t
    have h : (1 - J) * Q = (R + (-c) • (1 : Matrix ι ι ℝ)) * (1 - J) := by
      rw [Matrix.sub_mul, hJQ, Matrix.mul_sub, Matrix.add_mul _ _ J, hRJ]
      simp only [R, Matrix.one_mul, Matrix.mul_one, neg_smul, Matrix.neg_mul, Matrix.smul_mul]
      abel
    rw [SemiconjBy, Matrix.mul_smul, h, Matrix.smul_mul]
  have key : ∀ t : ℝ, ctmcTransition Q t i j =
      π j + Real.exp (-(c * t)) * (ctmcTransition R t i j - π j) := by
    intro t
    have h : (1 - J) * ctmcTransition Q t =
        ctmcTransition (R + (-c) • (1 : Matrix ι ι ℝ)) t * (1 - J) :=
      open scoped Matrix.Norms.Operator in (hsemi t).exp_right
    have hP : J * ctmcTransition Q t = J := by
      rw [vecMulVec_mul, (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition π Q).1 hstat t]
    have hP' : ctmcTransition R t * J = J := by
      rw [mul_vecMulVec, ctmcTransition_mulVec_one hR.mulVec_one t]
    have hu : ctmcTransition (R + (-c) • (1 : Matrix ι ι ℝ)) t =
        Real.exp (-(c * t)) • ctmcTransition R t := by
      rw [ctmcTransition_eq_exp_smul_uniformized R (-c) t, smul_smul, ← Real.exp_add]
      simp
    rw [hu, Matrix.sub_mul, Matrix.one_mul, hP, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      hP'] at h
    have h' := congrFun (congrFun h i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hJ] at h'
    linarith
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(c * t)) * (ctmcTransition R t i j - π j)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h0 := hR.ctmcTransition_nonneg ht i j
    have h1 : ctmcTransition R t i j ≤ 1 := by
      rw [← hR.sum_ctmcTransition t i]
      exact single_le_sum (fun k _ => hR.ctmcTransition_nonneg ht i k) (mem_univ j)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (abs_le.2 ⟨by linarith [hπ1 j], by linarith [hπ j]⟩)
  simpa only [key, add_zero] using hlim.const_add (π j)

open scoped Matrix.Norms.Operator in
private theorem continuous_ctmcTransition (Q : Matrix ι ι ℝ) (i j : ι) :
    Continuous fun s => ctmcTransition Q s i j :=
  (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_elem i j

end Generator

/-! ### Holding times and the number of jumps -/

section Jumps

/-- At a state with a positive exit rate, the first holding time is exponential with that rate. -/
private theorem map_ctmcHoldingTime_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {i : ι} (hi : 0 < -Q i i) :
    (ctmcInputMeasure hQ).map (fun ω => (ctmcHoldingTime Q i ω 0).toReal) =
      expMeasure (-Q i i) := by
  have := isProbabilityMeasure_expMeasure hi
  have := isProbabilityMeasure_expMeasure one_pos
  have hclock : (ctmcInputMeasure hQ).map (fun ω => (ω 0).2) = expMeasure 1 :=
    ctmc_map_clock_infinitePi _ hQ.ctmcStepMeasure_map_snd 0
  set f : ℝ → ℝ := fun e => (ENNReal.ofReal (e / -Q i i)).toReal
  have hf : Measurable f := by fun_prop
  have hhold : (fun ω : ℕ → (ι → ι) × ℝ => (ctmcHoldingTime Q i ω 0).toReal) =
      f ∘ fun ω => (ω 0).2 := by
    funext ω
    simp [f, ctmcHoldingTime, ctmcJumpChain, (neg_pos.1 hi).ne]
  rw [hhold, ← Measure.map_map hf (measurable_pi_apply 0).snd, hclock]
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hf measurableSet_Iic, ← ofReal_cdf (expMeasure (-Q i i)),
    cdf_expMeasure_eq hi]
  rcases lt_or_ge x 0 with hx | hx
  · have : f ⁻¹' Set.Iic x = ∅ := by
      ext e
      simpa [f] using hx.trans_le ENNReal.toReal_nonneg
    simp [this, hx.not_ge]
  · have : f ⁻¹' Set.Iic x = Set.Iic (-Q i i * x) := by
      ext e
      simp only [f, Set.mem_preimage, Set.mem_Iic, ENNReal.toReal_ofReal', max_le_iff,
        div_le_iff₀ hi, mul_comm x, and_iff_left hx]
    rw [this, ← ofReal_cdf (expMeasure 1), cdf_expMeasure_eq one_pos, ite_eq_left hx,
      ite_eq_left (mul_nonneg hi.le hx), one_mul]

/-- If no state is absorbing, almost surely no step fixes a state. -/
private theorem ae_step_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q)
    (hdiag : ∀ i, Q i i ≠ 0) : ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ n i, (ω n).1 i ≠ i := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
  have hm : MeasurableSet {s : (ι → ι) × ℝ | s.1 i = i} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const
  have h : ctmcInputMeasure hQ ((fun ω => ω n) ⁻¹' {s | s.1 i = i}) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply n) hm, ctmcInputMeasure,
      Measure.infinitePi_map_eval, ctmcStepMeasure_apply_eq]
    simp [IsRateMatrix.ctmcJumpPMF, ctmcJumpMatrix, hdiag i]
  simpa [ae_iff] using h

private theorem measurable_ctmcJumpCount {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (Q : Matrix ι ι ℝ) (i a b : ι) (t : ℝ≥0) :
    Measurable (ctmcJumpCount Q i a b t) :=
  Measurable.tsum fun n => Measurable.ite
    ((measurable_ctmcJumpChain i n (measurableSet_singleton a)).inter
      ((measurable_ctmcJumpChain i (n + 1) (measurableSet_singleton b)).inter
        (measurableSet_le (measurable_ctmcJumpTime i (n + 1)) measurable_const)))
    measurable_const measurable_const

/-- The mean number of jumps from `a` to `b` by time `t`, for the chain started at `i`. -/
private theorem lintegral_ctmcJumpCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q)
    {a b : ι} (hab : a ≠ b) (i : ι) (t : ℝ≥0) :
    ∫⁻ ω, ctmcJumpCount Q i a b t ω ∂ctmcInputMeasure hQ =
      ENNReal.ofReal (Q a b * ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a) := by
  have hsplit : ∀ ω, ctmcJumpCount Q i a b t ω =
      ∑ j, ctmcJumpCount Q i a b t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω := by
    intro ω
    simp [Set.indicator_apply]
  have hnn : ∀ j, 0 ≤ Q a b * ∫ s in (0 : ℝ)..t,
      ctmcTransition Q s i a * ctmcTransition Q (t - s) b j := fun j =>
    mul_nonneg (hQ.nonneg_of_ne hab) (intervalIntegral.integral_nonneg t.2 fun s hs =>
      mul_nonneg (hQ.ctmcTransition_nonneg hs.1 i a)
        (hQ.ctmcTransition_nonneg (sub_nonneg.2 hs.2) b j))
  have hint : ∀ j, IntervalIntegrable (fun s : ℝ =>
      ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) volume 0 t := fun j =>
    ((continuous_ctmcTransition Q i a).mul ((continuous_ctmcTransition Q b j).comp
      (continuous_const.sub continuous_id))).intervalIntegrable _ _
  calc ∫⁻ ω, ctmcJumpCount Q i a b t ω ∂ctmcInputMeasure hQ
      = ∑ j, ∫⁻ ω, ctmcJumpCount Q i a b t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω
          ∂ctmcInputMeasure hQ :=
        (lintegral_congr hsplit).trans (lintegral_finsetSum _ fun j _ =>
          (measurable_ctmcJumpCount Q i a b t).mul (measurable_one.indicator
            (measurableSet_eq_fun (measurable_ctmcPath i t) measurable_const)))
    _ = ∑ j, ENNReal.ofReal (Q a b * ∫ s in (0 : ℝ)..t,
          ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) :=
        sum_congr rfl fun j _ =>
          ((hQ.expectation_ctmcJumpCount_ctmcOccupationTime i j t).1 a b hab).1
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j, ← mul_sum,
          ← intervalIntegral.integral_finsetSum fun j _ => hint j]
        simp only [← mul_sum, hQ.sum_ctmcTransition, mul_one]

variable {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}

/-- When the jump times tend to infinity and no step fixes a state, the number of jumps is the sum
of the numbers of jumps from one state to another. -/
private theorem jumpCount_eq_sum (i : Fin K) (t : ℝ≥0) {ω : ℕ → (Fin K → Fin K) × ℝ}
    (hω : Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)) (hne : ∀ n i, (ω n).1 i ≠ i) :
    (jumpCount Q i ω t : ℝ≥0∞) = ∑ p ∈ univ.offDiag, ctmcJumpCount Q i p.1 p.2 t ω := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, (t : ℝ≥0∞) < ctmcJumpTime Q i ω n :=
    eventually_atTop.1 (hω.eventually (lt_mem_nhds ENNReal.coe_lt_top))
  have hcard : jumpCount Q i ω t =
      #{n ∈ range N | ctmcJumpTime Q i ω (n + 1) ≤ (t : ℝ≥0∞)} := by
    rw [jumpCount, ← card_image_of_injective _ Nat.succ_injective]
    refine Nat.subtype_card _ fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      simp only [mem_image, mem_filter, mem_range, Nat.succ_eq_add_one, Nat.succ_inj,
        exists_eq_right, Nat.succ_pos, true_and, and_iff_right_iff_imp]
      intro h
      by_contra hn
      exact absurd h (hN _ (by omega)).not_ge
  have hterm : ∀ n, (∑ p ∈ univ.offDiag, if ctmcJumpChain i ω n = p.1 ∧
      ctmcJumpChain i ω (n + 1) = p.2 ∧ ctmcJumpTime Q i ω (n + 1) ≤ t then (1 : ℝ≥0∞) else 0) =
        if ctmcJumpTime Q i ω (n + 1) ≤ t then 1 else 0 := by
    intro n
    rw [sum_eq_single (ctmcJumpChain i ω n, ctmcJumpChain i ω (n + 1))]
    · simp
    · rintro ⟨a, b⟩ - hab
      exact ite_eq_right fun h => hab (by rw [h.1, h.2.1])
    · exact fun h => absurd (mem_offDiag.2 ⟨mem_univ _, mem_univ _, (hne n _).symm⟩) h
  simp only [ctmcJumpCount]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, tsum_congr hterm, hcard,
    tsum_eq_sum (s := range N) fun n hn => ite_eq_right (hN _ (by
      have := mem_range.not.1 hn; omega)).not_ge, ← sum_filter]
  simp

/-- If no state is absorbing, the number of jumps by time `t` is integrable; its mean is a sum over
the pairs of distinct states. -/
private theorem integrable_and_integral_jumpCount (hQ : IsRateMatrix Q)
    (hdiag : ∀ i, Q i i ≠ 0) (i : Fin K) (t : ℝ≥0) :
    Integrable (fun ω => (jumpCount Q i ω t : ℝ)) (ctmcInputMeasure hQ) ∧
      ∫ ω, (jumpCount Q i ω t : ℝ) ∂ctmcInputMeasure hQ =
        ∑ p ∈ univ.offDiag, Q p.1 p.2 * ∫ s in (0 : ℝ)..t, ctmcTransition Q s i p.1 := by
  set F : (ℕ → (Fin K → Fin K) × ℝ) → ℝ≥0∞ := fun ω =>
    ∑ p ∈ univ.offDiag, ctmcJumpCount Q i p.1 p.2 t ω
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun p _ => measurable_ctmcJumpCount Q i p.1 p.2 t
  have hnn : ∀ p ∈ (univ : Finset (Fin K)).offDiag,
      0 ≤ Q p.1 p.2 * ∫ s in (0 : ℝ)..t, ctmcTransition Q s i p.1 := fun p hp =>
    mul_nonneg (hQ.nonneg_of_ne (mem_offDiag.1 hp).2.2)
      (intervalIntegral.integral_nonneg t.2 fun s hs => hQ.ctmcTransition_nonneg hs.1 i p.1)
  have hF : ∫⁻ ω, F ω ∂ctmcInputMeasure hQ = ENNReal.ofReal
      (∑ p ∈ univ.offDiag, Q p.1 p.2 * ∫ s in (0 : ℝ)..t, ctmcTransition Q s i p.1) := by
    rw [lintegral_finsetSum _ fun p _ => measurable_ctmcJumpCount Q i p.1 p.2 t,
      ENNReal.ofReal_sum_of_nonneg hnn]
    exact sum_congr rfl fun p hp => lintegral_ctmcJumpCount hQ (mem_offDiag.1 hp).2.2 i t
  have hae : (fun ω => (jumpCount Q i ω t : ℝ)) =ᵐ[ctmcInputMeasure hQ] fun ω => (F ω).toReal := by
    filter_upwards [hQ.ae_tendsto_ctmcJumpTime i, ae_step_apply_ne hQ hdiag] with ω h1 h2
    rw [show F ω = (jumpCount Q i ω t : ℝ≥0∞) from (jumpCount_eq_sum i t h1 h2).symm,
      ENNReal.toReal_natCast]
  have hfin : ∫⁻ ω, F ω ∂ctmcInputMeasure hQ ≠ ∞ := hF ▸ ENNReal.ofReal_ne_top
  refine ⟨(integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hfin).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_toReal hFm.aemeasurable (ae_lt_top hFm hfin), hF,
    ENNReal.toReal_ofReal (sum_nonneg hnn)]

/-- From the stationary distribution, the mean number of jumps by time `t` is the stationary exit
rate times `t`. -/
private theorem sum_mul_integral_jumpCount (hQ : IsRateMatrix Q) (hdiag : ∀ i, Q i i ≠ 0)
    {π : Fin K → ℝ} (hstat : π ᵥ* Q = 0) (t : ℝ≥0) :
    ∑ a, π a * ∫ ω, (jumpCount Q a ω t : ℝ) ∂ctmcInputMeasure hQ =
      -(∑ a, π a * Q a a) * (t : ℝ) := by
  have hP : ∀ s b, ∑ a, π a * ctmcTransition Q s a b = π b := fun s b =>
    congrFun ((vecMul_eq_zero_iff_forall_vecMul_ctmcTransition π Q).1 hstat s) b
  have hterm : ∀ p : Fin K × Fin K, ∑ a, π a * (Q p.1 p.2 *
      ∫ s in (0 : ℝ)..t, ctmcTransition Q s a p.1) = π p.1 * Q p.1 p.2 * t := by
    intro p
    calc ∑ a, π a * (Q p.1 p.2 * ∫ s in (0 : ℝ)..t, ctmcTransition Q s a p.1)
        = Q p.1 p.2 * ∑ a, ∫ s in (0 : ℝ)..t, π a * ctmcTransition Q s a p.1 := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by rw [intervalIntegral.integral_const_mul]; ring
      _ = π p.1 * Q p.1 p.2 * t := by
          rw [← intervalIntegral.integral_finsetSum fun a _ =>
            ((continuous_ctmcTransition Q a p.1).const_mul (π a)).intervalIntegrable _ _]
          simp only [hP, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
  have hoff : ∑ p ∈ univ.offDiag, π p.1 * Q p.1 p.2 = -∑ a, π a * Q a a := by
    have h : ∑ p ∈ (univ : Finset (Fin K)).diag, π p.1 * Q p.1 p.2 +
        ∑ p ∈ univ.offDiag, π p.1 * Q p.1 p.2 = 0 := by
      rw [← sum_union (disjoint_diag_offDiag _), diag_union_offDiag, sum_product]
      simp [← mul_sum, hQ.sum_row]
    rw [sum_diag] at h
    linarith
  simp only [(integrable_and_integral_jumpCount hQ hdiag _ t).2, mul_sum]
  rw [sum_comm]
  simp only [hterm]
  rw [← sum_mul, hoff]

end Jumps

/-! ### Independent evolution along the branches of a tree -/

section Tree

variable {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}

/-- The heap indices of the subtree rooted at index `v`, the index `v` included. -/
private def subtreeIndices (v : ℕ) : Set ℕ := {w | ∃ k, (w + 1) / 2 ^ k = v + 1}

/-- The heap indices strictly below index `v`. -/
private def belowIndices (v : ℕ) : Set ℕ :=
  subtreeIndices (2 * v + 1) ∪ subtreeIndices (2 * v + 2)

private theorem mem_subtreeIndices_self (v : ℕ) : v ∈ subtreeIndices v := ⟨0, by simp⟩

private theorem belowIndices_subset (v : ℕ) : belowIndices v ⊆ subtreeIndices v := by
  rintro w (⟨k, hk⟩ | ⟨k, hk⟩) <;> refine ⟨k + 1, ?_⟩ <;>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hk] <;> omega

private theorem notMem_belowIndices (v : ℕ) : v ∉ belowIndices v := by
  rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;>
    · have := Nat.div_le_self (v + 1) (2 ^ k)
      omega

/-- The subtrees of the two children of a node have no index in common. -/
private theorem disjoint_subtreeIndices (v : ℕ) :
    Disjoint (subtreeIndices (2 * v + 1)) (subtreeIndices (2 * v + 2)) := by
  refine Set.disjoint_left.2 ?_
  rintro w ⟨k, hk⟩ ⟨j, hj⟩
  rcases le_total k j with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.div_div_eq_div_mul, hk] at hj
    have := Nat.div_le_self (2 * v + 1 + 1) (2 ^ m)
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.div_div_eq_div_mul, hj] at hk
    cases m with
    | zero => simp at hk
    | succ m =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at hk
      have := Nat.div_le_self ((2 * v + 2 + 1) / 2) (2 ^ m)
      omega

/-- The law of the branch drivers. -/
private noncomputable abbrev driverLaw (hQ : IsRateMatrix Q) :
    Measure (ℕ → ℕ → (Fin K → Fin K) × ℝ) :=
  Measure.infinitePi fun _ => ctmcInputMeasure hQ

/-- The σ-algebra generated by the branch drivers with index in `S`. -/
private abbrev driverSigma (K : ℕ) (S : Set ℕ) :
    MeasurableSpace (ℕ → ℕ → (Fin K → Fin K) × ℝ) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun ω => ω i) inferInstance

private theorem driverSigma_mono {S T : Set ℕ} (h : S ⊆ T) : driverSigma K S ≤ driverSigma K T :=
  biSup_mono h

private theorem driverSigma_le (S : Set ℕ) : driverSigma K S ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-- Events that depend on disjoint sets of branch drivers are independent. -/
private theorem driverLaw_real_inter (hQ : IsRateMatrix Q) {S T : Set ℕ} (hST : Disjoint S T)
    {A B : Set (ℕ → ℕ → (Fin K → Fin K) × ℝ)} (hA : MeasurableSet[driverSigma K S] A)
    (hB : MeasurableSet[driverSigma K T] B) :
    (driverLaw hQ).real (A ∩ B) = (driverLaw hQ).real A * (driverLaw hQ).real B := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => ctmcInputMeasure hQ) (X := fun _ x => x)
    fun _ => measurable_id
  simp only [measureReal_def, (Indep_iff _ _ _).1 (indep_iSup_of_disjoint
    (fun i => (measurable_pi_apply i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 h) hST) A B hA hB,
    ENNReal.toReal_mul]

/-- Let the event `E b` depend only on the drivers below `v`, for each state `b`. The chain with
driver `v` started at `a` is at time `t` in a state `b` for which `E b` holds with probability
`∑ b, exp (t Q) a b * P (E b)`. -/
private theorem driverLaw_real_branch (hQ : IsRateMatrix Q) (t : ℝ≥0) (v : ℕ) (a : Fin K)
    {E : Fin K → Set (ℕ → ℕ → (Fin K → Fin K) × ℝ)}
    (hE : ∀ b, MeasurableSet[driverSigma K (belowIndices v)] (E b)) :
    MeasurableSet[driverSigma K (subtreeIndices v)] {ω | ω ∈ E (ctmcPath Q a (ω v) t)} ∧
      (driverLaw hQ).real {ω | ω ∈ E (ctmcPath Q a (ω v) t)} =
        ∑ b, ctmcTransition Q t a b * (driverLaw hQ).real (E b) := by
  have hXt : ∀ b, MeasurableSet {x | ctmcPath Q a x t = b} := fun b =>
    measurableSet_eq_fun (measurable_ctmcPath a t) measurable_const
  have hX : ∀ b, MeasurableSet[driverSigma K {v}] {ω | ctmcPath Q a (ω v) t = b} := fun b =>
    le_iSup₂ (f := fun i (_ : i ∈ ({v} : Set ℕ)) => MeasurableSpace.comap
      (fun ω : ℕ → ℕ → (Fin K → Fin K) × ℝ => ω i) inferInstance) v rfl _ ⟨_, hXt b, rfl⟩
  have hset : {ω | ω ∈ E (ctmcPath Q a (ω v) t)} =
      ⋃ b ∈ (univ : Finset (Fin K)), {ω | ctmcPath Q a (ω v) t = b} ∩ E b := by
    ext ω
    simp
  rw [hset]
  refine ⟨Finset.measurableSet_biUnion _ fun b _ =>
    (driverSigma_mono (Set.singleton_subset_iff.2 (mem_subtreeIndices_self v)) _ (hX b)).inter
      (driverSigma_mono (belowIndices_subset v) _ (hE b)), ?_⟩
  rw [measureReal_biUnion_finset]
  · refine sum_congr rfl fun b _ => ?_
    rw [driverLaw_real_inter hQ (Set.disjoint_singleton_left.2 (notMem_belowIndices v)) (hX b)
      (hE b), ← hQ.ctmcInputMeasure_real_ctmcPath_eq a b t]
    congr 1
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ctmcInputMeasure hQ)
      v).measureReal_preimage (hXt b).nullMeasurableSet
  · exact fun b _ c _ hbc => Set.disjoint_left.2 fun ω h h' => hbc (h.1.symm.trans h'.1)
  · exact fun b _ => (driverSigma_le _ _ (hX b)).inter (driverSigma_le _ _ (hE b))

/-- Given the state `a` at the node of index `v`, the tips below it match the observations with the
probability that Felsenstein's pruning computes, and this event depends only on the drivers below
`v`. -/
private theorem driverLaw_real_tipsMatch {N : ℕ} (hQ : IsRateMatrix Q) (Y : Fin N → Fin K)
    {τ : BranchLengthTree (Fin N)} (hτ : NonnegativeLengths τ) (a : Fin K) (v : ℕ) :
    MeasurableSet[driverSigma K (belowIndices v)] {ω | tipsMatch Q Y τ a ω v} ∧
      (driverLaw hQ).real {ω | tipsMatch Q Y τ a ω v} =
        prune (fun l => Pi.single (Y l) 1) (τ.toTree Q) a := by
  induction τ generalizing a v with
  | leaf l =>
    refine ⟨MeasurableSet.const _, ?_⟩
    by_cases h : a = Y l <;> simp [tipsMatch, BranchLengthTree.toTree, prune, h]
  | node t l u r ihl ihr =>
    obtain ⟨ht, hl, hu, hr⟩ := hτ
    obtain ⟨hLm, hL⟩ := driverLaw_real_branch hQ t.toNNReal (2 * v + 1) a
      (E := fun b => {ω | tipsMatch Q Y l b ω (2 * v + 1)}) fun b => (ihl hl b _).1
    obtain ⟨hRm, hR⟩ := driverLaw_real_branch hQ u.toNNReal (2 * v + 2) a
      (E := fun b => {ω | tipsMatch Q Y r b ω (2 * v + 2)}) fun b => (ihr hr b _).1
    refine ⟨(driverSigma_mono Set.subset_union_left _ hLm).inter
      (driverSigma_mono Set.subset_union_right _ hRm),
      (driverLaw_real_inter hQ (disjoint_subtreeIndices v) hLm hRm).trans ?_⟩
    simp only [hL, hR, (ihl hl _ _).2, (ihr hr _ _).2, BranchLengthTree.toTree, prune,
      Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hu]

/-- The probability of the observed tips, with the root state drawn from `π`, is Felsenstein's
likelihood. -/
private theorem treeInputLaw_real_observedTips {N : ℕ} (hQ : IsRateMatrix Q) {π : Fin K → ℝ}
    (hπ : ∀ a, 0 ≤ π a) {ρ : PMF (Fin K)} (hρ : ∀ a, ρ a = ENNReal.ofReal (π a))
    {τ : BranchLengthTree (Fin N)} (hτ : NonnegativeLengths τ) (Y : Fin N → Fin K) :
    (treeInputLaw hQ ρ).real (observedTips Q τ Y) =
      likelihood (fun l => Pi.single (Y l) 1) (τ.toTree Q) π := by
  have hm : MeasurableSet (observedTips Q τ Y) := by
    have h : observedTips Q τ Y = ⋃ a : Fin K, {a} ×ˢ {ω | tipsMatch Q Y τ a ω 0} := by
      ext x
      simp [observedTips]
    rw [h]
    exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod
      (driverSigma_le _ _ (driverLaw_real_tipsMatch hQ Y hτ a 0).1)
  rw [likelihood_eq_sum_prune, measureReal_def, treeInputLaw, Measure.prod_apply hm,
    lintegral_fintype, ENNReal.toReal_sum fun a _ => by finiteness]
  refine sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, mul_comm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    hρ, ENNReal.toReal_ofReal (hπ a), ← (driverLaw_real_tipsMatch hQ Y hτ a 0).2]
  rfl

private instance instIsProbabilityMeasureTreeInputLaw (hQ : IsRateMatrix Q) (ρ : PMF (Fin K)) :
    IsProbabilityMeasure (treeInputLaw hQ ρ) := by
  unfold treeInputLaw
  infer_instance

private instance instIsProbabilityMeasureAlignmentInputLaw (hQ : IsRateMatrix Q) (ρ : PMF (Fin K))
    (M : ℕ) : IsProbabilityMeasure (alignmentInputLaw hQ ρ M) := by
  unfold alignmentInputLaw
  infer_instance

end Tree

/-! ### The model -/

set_option linter.unusedVariables false in
/-- **Discrete-trait CTMC phylogeographic diffusion.** Geography is `Fin K`; `τ` is a rooted
binary, time-measured phylogeny, with each of the `N` taxa occurring exactly once, observed
locations `Y`, and latent root/internal states. The geographic generator is `μ • gtrRate π s`,
with symmetric positive off-diagonal exchangeabilities and positive normalized frequencies.
The exchangeability normalization makes the stationary expected number of jumps in time `t`
equal to `μ*t`. Its transition function is the matrix exponential, is stochastic, satisfies
Chapman–Kolmogorov, detailed balance and stationarity, and has a real eigendecomposition.
The jump-and-hold construction uses exponential holding times and jumps of probability
`Q a b / (-Q a a)`; its finite-dimensional distributions are the CTMC transition products.
Connectivity characterizes convergence to `π` from every start. Strict exchangeabilities make
the graph complete here. Symmetric rates are indexed by the `K*(K-1)/2` unordered site pairs;
the displayed normalization fixes their overall scale.

Both chains evolve on the same timed tree with independent branch drivers. Sequence columns
are also conditionally independent. Their joint sampling law is a product, and the
unnormalized posterior factorizes into the two likelihoods and the specified priors. Both
likelihoods integrate out every ancestral state, including the root, using Felsenstein pruning.
The reversible transition clause uses the GTR infrastructure, in particular
`isDetailedBalance_ctmcTransition_gtrRate` after rescaling time.

Positive `μ`, `K ≥ 2`, a nonempty sequence alphabet, and nonnegative branch lengths make the
probabilistic interpretation valid; they exclude zero exit rates and impossible singleton
normalization. A binary resolution with zero-length edges includes multifurcating trees.
Prior densities are only evaluated pointwise; no positive-evidence or posterior-normalization
claim is made.

Source: P. Lemey, A. Rambaut, A. J. Drummond and M. A. Suchard, "Bayesian phylogeography finds
its roots", PLoS Computational Biology 5(9) (2009), e1000520, Methods, Equations (1)–(3) and (8),
https://doi.org/10.1371/journal.pcbi.1000520. The jump-and-hold interpretation is that of
J. R. Norris, *Markov Chains*, Cambridge University Press (1997), Sections 2.6–2.8. -/
public theorem phylogeographicDiffusion (K A N M : ℕ) (hK : 2 ≤ K)
    (hA : 1 ≤ A) (hN : 1 ≤ N) (μ : ℝ) (hμ : 0 < μ)
    (π : Fin K → ℝ) (s : Matrix (Fin K) (Fin K) ℝ)
    (hπ : ∀ a, 0 < π a) (hπsum : ∑ a, π a = 1)
    (hs : ∀ a b, s a b = s b a) (hspos : ∀ a b, a ≠ b → 0 < s a b)
    (hnorm : ∑ a, π a * ∑ b ∈ univ.erase a, s a b * π b = 1)
    (Qseq : Matrix (Fin A) (Fin A) ℝ) (hSeq : IsRateMatrix Qseq)
    (πseq : Fin A → ℝ) (hπseq : ∀ a, 0 ≤ πseq a) (hπseqsum : ∑ a, πseq a = 1)
    (τ : BranchLengthTree (Fin N)) (hτ : NonnegativeLengths τ)
    (htaxa : (tipLabels τ).Perm (List.ofFn (fun a : Fin N => a)))
    (Y : Fin N → Fin K) (D : Fin M → Fin N → Fin A)
    (Θ : Type*) (θ : Θ) (treePrior : BranchLengthTree (Fin N) → Θ → ℝ)
    (geoPrior : Matrix (Fin K) (Fin K) ℝ → ℝ)
    (seqPrior : Matrix (Fin A) (Fin A) ℝ → ℝ) (parameterPrior : Θ → ℝ)
    (hpriors : 0 ≤ treePrior τ θ ∧ 0 ≤ geoPrior (μ • gtrRate π s) ∧
      0 ≤ seqPrior Qseq ∧ 0 ≤ parameterPrior θ) :
    let Q := μ • gtrRate π s
    ∃ hQ : IsRateMatrix Q, ∃ ρ : PMF (Fin K), ∃ ρseq : PMF (Fin A),
      (∀ a, ρ a = ENNReal.ofReal (π a)) ∧
      (∀ a, ρseq a = ENNReal.ofReal (πseq a)) ∧
      (∀ a b, a ≠ b → Q a b = μ * s a b * π b ∧ 0 < Q a b) ∧
      (∀ a, Q a a = -∑ b ∈ univ.erase a, Q a b) ∧
      (∀ t : ℝ, ctmcTransition Q t = NormedSpace.exp (t • Q)) ∧
      ctmcTransition Q 0 = 1 ∧
      (∀ t u : ℝ, ctmcTransition Q (t + u) = ctmcTransition Q t * ctmcTransition Q u) ∧
      (∀ t : ℝ, 0 ≤ t → ctmcTransition Q t ∈ rowStochastic ℝ (Fin K)) ∧
      IsDetailedBalance π Q ∧
      (∀ t : ℝ, IsDetailedBalance π (ctmcTransition Q t) ∧ π ᵥ* ctmcTransition Q t = π) ∧
      (∃ V : Matrix (Fin K) (Fin K) ℝ, IsUnit V ∧
        ∃ d : Fin K → ℝ, Q = V * diagonal d * V⁻¹ ∧
          ∀ t : ℝ, ctmcTransition Q t = V * diagonal (fun a => Real.exp (t * d a)) * V⁻¹) ∧
      Fintype.card {p : Fin K × Fin K // p.1 < p.2} = K * (K - 1) / 2 ∧
      -(∑ a, π a * Q a a) = μ ∧
      (∀ a, 0 < -Q a a ∧
        (ctmcInputMeasure hQ).map (fun ω => (ctmcHoldingTime Q a ω 0).toReal) =
          expMeasure (-Q a a) ∧
        (∀ b, a ≠ b → (hQ.ctmcJumpPMF a b).toReal = Q a b / (-Q a a))) ∧
      (∀ a, ∀ᵐ ω ∂ctmcInputMeasure hQ, Tendsto (ctmcJumpTime Q a ω) atTop (𝓝 ∞)) ∧
      (∀ a (n : ℕ) (t : Fin n → ℝ≥0) (b : Fin n → Fin K),
        (ctmcInputMeasure hQ).real {ω | ∀ k, ctmcPath Q a ω (∑ j ∈ Iic k, t j) = b k} =
          ∏ k, ctmcTransition Q (t k) ((Fin.cons a b : Fin (n + 1) → Fin K) k.castSucc) (b k)) ∧
      (∀ t : ℝ≥0, (∀ a, Integrable (fun ω => (jumpCount Q a ω t : ℝ)) (ctmcInputMeasure hQ)) ∧
        ∑ a, π a * ∫ ω, (jumpCount Q a ω t : ℝ) ∂ctmcInputMeasure hQ = μ * (t : ℝ)) ∧
      (rateGraph Q).Connected ∧
      ((rateGraph Q).Connected ↔ ∀ a b, Tendsto (fun t : ℝ => ctmcTransition Q t a b)
        atTop (𝓝 (π b))) ∧
      iIndepFun (fun v (ω : ℕ → ℕ → (Fin K → Fin K) × ℝ) => ω v)
        (Measure.infinitePi fun _ : ℕ => ctmcInputMeasure hQ) ∧
      IndepFun Prod.fst Prod.snd (jointInputLaw hQ hSeq ρ ρseq M) ∧
      (treeInputLaw hQ ρ).real (observedTips Q τ Y) =
        likelihood (fun l => Pi.single (Y l) 1) (τ.toTree Q) π ∧
      (alignmentInputLaw hSeq ρseq M).real {x | ∀ k, x k ∈ observedTips Qseq τ (D k)} =
        ∏ k, likelihood (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) πseq ∧
      posteriorWeight hQ hSeq ρ ρseq τ D Y (treePrior τ θ) (geoPrior Q)
          (seqPrior Qseq) (parameterPrior θ) =
        (∏ k, likelihood (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) πseq) *
          likelihood (fun l => Pi.single (Y l) 1) (τ.toTree Q) π *
          treePrior τ θ * geoPrior Q * seqPrior Qseq * parameterPrior θ ∧
      likelihood (fun l => Pi.single (Y l) 1) (τ.toTree Q) π =
        ∑ a, π a * prune (fun l => Pi.single (Y l) 1) (τ.toTree Q) a ∧
      (∀ k, likelihood (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) πseq =
        ∑ a, πseq a * prune (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) a) := by
  have hdet : ∀ a b, a ≠ b → (μ • gtrRate π s) a b = μ * s a b * π b := fun a b hab => by
    simp [gtrRate, hab, mul_assoc]
  have hoff : ∀ a b, a ≠ b → 0 < (μ • gtrRate π s) a b := fun a b hab =>
    hdet a b hab ▸ mul_pos (mul_pos hμ (hspos a b hab)) (hπ b)
  have hQ : IsRateMatrix (μ • gtrRate π s) := by
    refine ⟨fun a b hab => (hoff a b hab).le, fun a => ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, sum_gtrRate, mul_zero]
  have hrev : IsDetailedBalance π (μ • gtrRate π s) := fun a b => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination μ * isDetailedBalance_gtrRate π hs a b
  have hstat : π ᵥ* (μ • gtrRate π s) = 0 := hrev.vecMul_eq_zero hQ.sum_row
  have hexit : ∀ a, 0 < -(μ • gtrRate π s) a a := fun a => by
    have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.2 hK
    obtain ⟨b, hb⟩ := exists_ne a
    rw [hQ.diag_eq a, neg_neg]
    exact sum_pos (fun c hc => hoff a c (ne_of_mem_erase hc).symm)
      ⟨b, mem_erase.2 ⟨hb, mem_univ b⟩⟩
  have hmean : -(∑ a, π a * (μ • gtrRate π s) a a) = μ := by
    have h : ∀ a, π a * (μ • gtrRate π s) a a =
        -(μ * (π a * ∑ b ∈ univ.erase a, s a b * π b)) := fun a => by
      simp only [gtrRate, Matrix.smul_apply, of_apply, ite_true, smul_eq_mul]
      ring
    simp only [h, sum_neg_distrib, neg_neg, ← mul_sum, hnorm, mul_one]
  have hconn : (rateGraph (μ • gtrRate π s)).Connected := by
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · exact hab ▸ SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable ⟨hab, Or.inl (hoff a b hab)⟩
  have hlaw : ∀ {n : ℕ} {q : Fin n → ℝ}, (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      ∃ ρ : PMF (Fin n), ∀ a, ρ a = ENNReal.ofReal (q a) := fun {n q} hq hsum =>
    ⟨PMF.ofFintype (fun a => ENNReal.ofReal (q a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hq a, hsum, ENNReal.ofReal_one]),
      fun a => PMF.ofFintype_apply _ a⟩
  have hπ0 : ∀ a, 0 ≤ π a := fun a => (hπ a).le
  obtain ⟨ρ, hρ⟩ := hlaw hπ0 hπsum
  obtain ⟨ρseq, hρseq⟩ := hlaw hπseq hπseqsum
  have hgeo := treeInputLaw_real_observedTips hQ hπ0 hρ hτ Y
  have hali : (alignmentInputLaw hSeq ρseq M).real {x | ∀ k, x k ∈ observedTips Qseq τ (D k)} =
      ∏ k, likelihood (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) πseq := by
    have h : {x : Fin M → TreeInput A | ∀ k, x k ∈ observedTips Qseq τ (D k)} =
        Set.univ.pi fun k => observedTips Qseq τ (D k) := by
      ext x
      simp
    rw [h, alignmentInputLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    exact prod_congr rfl fun k _ => treeInputLaw_real_observedTips hSeq hπseq hρseq hτ (D k)
  refine ⟨hQ, ρ, ρseq, hρ, hρseq, fun a b hab => ⟨hdet a b hab, hoff a b hab⟩, hQ.diag_eq,
    fun _ => rfl, ctmcTransition_zero _, ctmcTransition_add _,
    fun t ht => hQ.ctmcTransition_mem_rowStochastic ht, hrev, fun t => ?_,
    exists_eigendecomposition hπ hrev, ?_, hmean, fun a => ⟨hexit a, map_ctmcHoldingTime_zero hQ
      (hexit a), fun b hab => ?_⟩, hQ.ae_tendsto_ctmcJumpTime,
    fun a n t b => hQ.ctmcInputMeasure_real_ctmcPath_fdd a t b, fun t => ⟨fun a =>
      (integrable_and_integral_jumpCount hQ (fun a => (neg_pos.1 (hexit a)).ne) a t).1, ?_⟩,
    hconn, iff_of_true hconn fun a b => tendsto_ctmcTransition_of_pos hQ hoff hπ0 hπsum hstat a b,
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id,
    indepFun_prod measurable_id measurable_id, hgeo, hali, ?_, likelihood_eq_sum_prune _ _ _,
    fun k => likelihood_eq_sum_prune _ _ _⟩
  · rw [ctmcTransition_smul]
    exact ⟨isDetailedBalance_ctmcTransition_gtrRate π hs _, vecMul_ctmcTransition_gtrRate π hs _⟩
  · rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
      Nat.choose_two_right]
  · rw [IsRateMatrix.ctmcJumpPMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (hQ.ctmcJumpMatrix_nonneg a b)]
    simp only [ctmcJumpMatrix, (neg_pos.1 (hexit a)).ne, hab, ite_false]
  · rw [sum_mul_integral_jumpCount hQ (fun a => (neg_pos.1 (hexit a)).ne) hstat, hmean]
  · have h : observedData (μ • gtrRate π s) Qseq τ D Y =
        {x | ∀ k, x k ∈ observedTips Qseq τ (D k)} ×ˢ observedTips (μ • gtrRate π s) τ Y := by
      ext x
      simp [observedData]
    rw [posteriorWeight, h, jointInputLaw, measureReal_prod_prod, hali, hgeo]

end WantedExt.Biology.PhylogeographicDiffusionWanted
