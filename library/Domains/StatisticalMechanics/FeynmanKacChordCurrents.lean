/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
public import Domains.Biology.Biophysics.CurrentFluctuationTheorem
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Domains.Biology.Biochemistry.FluctuatingCatalyticRate
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import MathlibExt.Probability.MartingaleLpConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Feynman–Kac formula for chord currents

On each uniform grid the expectation pairs the initial law with the row sums of a matrix
power. The one-step matrix has the transpose of the tilted generator as derivative at zero.
Non-explosion makes the grid sums stabilise almost surely; the same matrix limit with twice
the parameters gives the second moment bound needed to pass to expectations.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
open scoped NNReal ENNReal Topology

namespace WantedExt.StatisticalMechanics

/-- The signed current along chord `l` through time `t`, as a limit over uniform partitions.
For each `n`, split `[0, t]` into the `n + 1` intervals with endpoints `t k / (n + 1)` and
`t (k + 1) / (n + 1)`, `k = 0, …, n`, and add `M.increment l a b` over them, where `a` and `b`
are the path's states at the left and right endpoints: `1` when `(a, b) = M.chord l`, `-1`
when `(b, a) = M.chord l`, and `0` otherwise. Both `0` and `t` are sampled. The current is the
limit of these sums as `n → ∞`; when they have no limit, it is the unspecified value that
`limUnder` gives. -/
noncomputable def chordCurrent {Ω ι : Type*} [DecidableEq Ω]
    (M : SchnakenbergNetwork Ω ι) (l : ι) (t : ℝ≥0) (x : ℝ≥0 → Ω) : ℝ :=
  limUnder atTop fun n : ℕ =>
    ∑ k ∈ Finset.range (n + 1),
      M.increment l (x (t * (k : ℝ≥0) / (n + 1 : ℝ≥0)))
        (x (t * (k + 1 : ℝ≥0) / (n + 1 : ℝ≥0)))

section Approximation

variable {Ω : Type*}

private noncomputable def sample (t : ℝ≥0) (n k : ℕ) : ℝ≥0 := t * k / (n + 1 : ℝ≥0)

private lemma sample_succ (t : ℝ≥0) (n k : ℕ) :
    sample t n (k + 1) = sample t n k + t / (n + 1 : ℝ≥0) := by
  simp [sample, mul_add, add_div]

private lemma sample_mono (t : ℝ≥0) (n : ℕ) : Monotone (sample t n) := by
  intro i j hij
  unfold sample
  gcongr

private lemma sample_end (t : ℝ≥0) (n : ℕ) : sample t n (n + 1) = t := by
  simp only [sample, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_right₀ _ (by positivity)

private noncomputable def gridSum (g : Ω → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (x : ℝ≥0 → Ω) : ℝ :=
  ∑ k ∈ range (n + 1), g (x (sample t n k)) (x (sample t n (k + 1)))

-- On sufficiently short intervals the increment is a difference of values of one
-- primitive. Extend this primitive across the last jump, skipping simultaneous jumps.
private lemma local_primitive (x : ℝ≥0 → Ω) (J : ℕ → ℝ≥0∞) (h0 : J 0 = 0)
    (y : ℕ → Ω) (hx : ∀ k (r : ℝ≥0), J k ≤ r → (r : ℝ≥0∞) < J (k + 1) → x r = y k)
    (g : Ω → Ω → ℝ) (hg : ∀ i, g i i = 0) (n : ℕ) (hn : J n ≠ ∞) :
    ∃ (F : ℝ≥0 → ℝ) (δ : ℝ≥0), 0 < δ ∧ (∀ s, J n ≤ (s : ℝ≥0) → F s = F (J n).toNNReal) ∧
      ∀ s r : ℝ≥0, s ≤ r → r < s + δ → (r : ℝ≥0∞) < J (n + 1) →
        g (x s) (x r) = F r - F s := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : J n = 0
    · refine ⟨fun _ => 0, 1, one_pos, fun _ _ => rfl, ?_⟩
      intro s r hsr _ hr
      rw [hx n s (by simp [hz]) ((ENNReal.coe_le_coe.mpr hsr).trans_lt hr),
        hx n r (by simp [hz]) hr, hg, sub_self]
    have hex : ∃ m, J n ≤ J m := ⟨n, le_rfl⟩
    have hm := Nat.find_spec hex
    have hmn := Nat.find_min' hex (le_refl (J n))
    have hp : 0 < Nat.find hex := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, h0] at hm
      exact hz (nonpos_iff_eq_zero.mp hm)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hkn : J k < J n := lt_of_not_ge (Nat.find_min hex (m := k) (by omega))
    rw [hk] at hm
    have hkfin := (hkn.trans (lt_top_iff_ne_top.mpr hn)).ne
    obtain ⟨F, δ, hδ, hF, hlocal⟩ := ih k (by omega) hkfin
    let a := (J n).toNNReal
    let b := (J k).toNNReal
    have hab : b < a := (ENNReal.toNNReal_lt_toNNReal hkfin hn).mpr hkn
    have ha : (a : ℝ≥0∞) = J n := ENNReal.coe_toNNReal hn
    have hb : (b : ℝ≥0∞) = J k := ENNReal.coe_toNNReal hkfin
    let G := fun u : ℝ≥0 => if u < a then F u else F b + g (y k) (y n)
    refine ⟨G, min δ (a - b), lt_min hδ (tsub_pos_of_lt hab), ?_, ?_⟩
    · intro s hs
      have has : a ≤ s := ENNReal.coe_le_coe.mp (ha ▸ hs : (a : ℝ≥0∞) ≤ s)
      simp [G, not_lt.mpr has, a]
    intro s r hsr hshort hr
    by_cases hra : r < a
    · have hr' := ENNReal.coe_lt_coe.mpr hra
      rw [ha] at hr'
      simp only [G, ite_eq_left hra, ite_eq_left (hsr.trans_lt hra)]
      exact hlocal s r hsr (hshort.trans_le (add_le_add_right (min_le_left _ _) _))
        (hr'.trans_le hm)
    have har : J n ≤ r := ha ▸ ENNReal.coe_le_coe.mpr (le_of_not_gt hra)
    rw [hx n r har hr]
    simp only [G, ite_eq_right hra]
    split_ifs with hsa
    · have hbs : b ≤ s := by
        by_contra! hsb
        exact hra (hshort.trans_le (calc
          s + min δ (a - b) ≤ b + (a - b) := add_le_add hsb.le (min_le_right _ _)
          _ = a := add_tsub_cancel_of_le hab.le))
      have hks : J k ≤ s := hb ▸ ENNReal.coe_le_coe.mpr hbs
      have hs' := ENNReal.coe_lt_coe.mpr hsa
      rw [ha] at hs'
      rw [hx k s hks (hs'.trans_le hm), hF s hks]
      change _ = F b + _ - F b
      abel
    · have hns : J n ≤ s := ha ▸ ENNReal.coe_le_coe.mpr (le_of_not_gt hsa)
      rw [hx n s hns ((ENNReal.coe_le_coe.mpr hsr).trans_lt hr), hg, sub_self]

private lemma gridSum_converges {Q : Matrix Ω Ω ℝ} (i : Ω) (ω : ℕ → (Ω → Ω) × ℝ)
    (hω : Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)) (g : Ω → Ω → ℝ)
    (hg : ∀ a, g a a = 0) (t : ℝ≥0) :
    ∃ c, Tendsto (fun n => gridSum g t n (ctmcPath Q i ω)) atTop (𝓝 c) := by
  let J := ctmcJumpTime Q i ω
  have ht : ∃ m, (t : ℝ≥0∞) < J (m + 1) :=
    ((hω.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds ENNReal.coe_lt_top)).exists
  have hn : J (Nat.find ht) ≤ t := by
    cases h : Nat.find ht with
    | zero => simp [J, ctmcJumpTime]
    | succ k => exact not_lt.mp (Nat.find_min ht (m := k) (by omega))
  obtain ⟨F, δ, hδ, _, hF⟩ := local_primitive (ctmcPath Q i ω) J (by simp [J, ctmcJumpTime])
    (ctmcJumpChain i ω) (fun _ _ => ctmcPath_eq_of_mem i ω) g hg (Nat.find ht)
    (hn.trans_lt ENNReal.coe_lt_top).ne
  refine ⟨F t - F 0, EventuallyEq.tendsto ?_⟩
  have hmesh : Tendsto (fun n : ℕ => t / (n + 1 : ℝ≥0)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn'
  unfold gridSum
  calc
    _ = ∑ k ∈ range (n + 1), (F (sample t n (k + 1)) - F (sample t n k)) := by
      refine sum_congr rfl fun k hk => hF _ _ (sample_mono t n (Nat.le_succ k)) ?_ ?_
      · rw [sample_succ]
        exact add_lt_add_right hn' _
      · have hle := sample_mono t n (Nat.succ_le_of_lt (mem_range.mp hk))
        rw [sample_end] at hle
        exact (ENNReal.coe_le_coe.mpr hle).trans_lt (Nat.find_spec ht)
    _ = F t - F 0 := by rw [sum_range_sub (fun k => F (sample t n k)), sample_end]; simp [sample]

variable [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {Q : Matrix Ω Ω ℝ}

omit [DecidableEq Ω] [Fintype Ω] in
private lemma gridSum_measurable [Finite Ω] (g : Ω → Ω → ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (gridSum g t n) := by
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have hm : Measurable (fun x : ℝ≥0 → Ω => (x (sample t n k), x (sample t n (k + 1)))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact (Measurable.of_discrete (f := Function.uncurry g)).comp hm

private lemma gridSum_ae (hQ : IsRateMatrix Q) (ν : Ω → ℝ) (g : Ω → Ω → ℝ)
    (hg : ∀ a, g a a = 0) (t : ℝ≥0) :
    ∀ᵐ x ∂ctmcPathMeasure hQ ν, ∃ c, Tendsto (fun n => gridSum g t n x) atTop (𝓝 c) := by
  refine Measure.ae_sum_iff.mpr fun i => Measure.ae_smul_measure ?_ _
  have hm : Measurable (ctmcPath Q i) := Measurable.of_eval fun u => measurable_ctmcPath i u
  apply (ae_map_iff hm.aemeasurable (measurableSet_exists_tendsto (gridSum_measurable g t))).mpr
  filter_upwards [hQ.ae_tendsto_ctmcJumpTime i] with ω hω
  exact gridSum_converges i ω hω g hg t

private noncomputable def weighted (g : Ω → Ω → ℝ) (A : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  fun i j => A i j * Real.exp (g i j)

-- Evaluate the finite-grid expectation by summing over all state sequences, including
-- observations at both endpoints. The initial time is zero, so `ν` need not be invariant.
private lemma integral_grid (hQ : IsRateMatrix Q) {ν : Ω → ℝ} (hν : ∀ i, 0 ≤ ν i)
    [IsFiniteMeasure (ctmcPathMeasure hQ ν)] (g : Ω → Ω → ℝ) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun x => Real.exp (gridSum g t n x)) (ctmcPathMeasure hQ ν) ∧
    (∫ x, Real.exp (gridSum g t n x) ∂ctmcPathMeasure hQ ν) =
      ∑ i, ∑ j, ν i * (weighted g (ctmcTransition Q (t / (n + 1 : ℝ))) ^ (n + 1)) i j := by
  let u : Fin (n + 1 + 1) → ℝ≥0 := fun k => sample t n k
  let X := fun x : ℝ≥0 → Ω => fun k => x (u k)
  let G := fun j : Fin (n + 1 + 1) → Ω =>
    ∏ k : Fin (n + 1), Real.exp (g (j k.castSucc) (j k.succ))
  have hX : Measurable X := Measurable.of_eval fun _ => measurable_pi_apply _
  have heq : (fun x => Real.exp (gridSum g t n x)) = G ∘ X := by
    funext x
    rw [gridSum, ← Fin.sum_univ_eq_sum_range, Real.exp_sum]
    rfl
  rw [heq]
  refine ⟨Integrable.of_finite.comp_measurable hX, ?_⟩
  let d := t / (n + 1 : ℝ≥0)
  let s : Fin (n + 1 + 1) → ℝ≥0 := Fin.cons 0 (fun _ => d)
  have htime (k : Fin (n + 1 + 1)) : ∑ l ∈ Iic k, s l = u k := by
    have hu : Monotone u := fun _ _ h => sample_mono t n h
    have hgap (i : Fin (n + 1)) : u i.succ - u i.castSucc = d := by
      change sample t n (i.val + 1) - sample t n i.val = d
      rw [sample_succ, add_tsub_cancel_left]
    have hzero : u 0 = 0 := by simp [u, sample]
    simpa only [hgap, hzero, add_zero, s] using shifted_prefix_eq u hu 0 k
  have hmass (j : Fin (n + 1 + 1) → Ω) : ((ctmcPathMeasure hQ ν).map X).real {j} =
      ν (j 0) * ∏ k : Fin (n + 1),
        ctmcTransition Q (t / (n + 1 : ℝ)) (j k.castSucc) (j k.succ) := by
    rw [map_measureReal_apply hX (measurableSet_singleton j)]
    have hset : X ⁻¹' {j} = {x | ∀ k, x (∑ l ∈ Iic k, s l) = j k} := by
      ext x
      simp [X, funext_iff, htime]
    rw [hset, pathMeasure_real_fdd hQ hν]
    simp [s, d]
  let A := weighted g (ctmcTransition Q (t / (n + 1 : ℝ)))
  change (∫ x, G (X x) ∂ctmcPathMeasure hQ ν) = _
  rw [← integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  calc
    _ = ∑ j : Fin (n + 1 + 1) → Ω, ν (j 0) *
          ∏ k : Fin (n + 1), A (j k.castSucc) (j k.succ) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [hmass, smul_eq_mul, A, weighted, prod_mul_distrib, G, mul_assoc]
    _ = ν ⬝ᵥ (A ^ (n + 1) *ᵥ 1) :=
      WantedExt.Biology.FluctuatingCatalyticRateWanted.sum_paths A _ ν
    _ = _ := by simp [dotProduct, mulVec, mul_sum, A]

variable [Nonempty Ω]

-- Weighting fixes the identity when diagonal increments vanish. Thus the derivative
-- of the weighted transition at zero is just the entrywise weighting of the generator.
omit [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] in
open scoped Matrix.Norms.Operator in
private lemma weighted_limit (Q : Matrix Ω Ω ℝ) (g : Ω → Ω → ℝ) (hg : ∀ i, g i i = 0)
    (t : ℝ) :
    Tendsto (fun n : ℕ => weighted g (ctmcTransition Q (t / (n : ℝ))) ^ n) atTop
      (𝓝 (NormedSpace.exp (t • weighted g Q))) := by
  let D := fun n : ℕ => (n : ℝ) • (ctmcTransition Q (t / (n : ℝ)) - 1)
  have hD : Tendsto D atTop (𝓝 (t • Q)) := by
    have h₁ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
      (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
        (nhdsGT_le_nhdsNE 0)
    have hd := hasDerivAt_ctmcTransition_backward (t • Q) 0
    simpa only [Function.comp_def, zero_add, ctmcTransition_zero, mul_one, inv_inv,
      ctmcTransition_smul, div_eq_mul_inv, D] using!
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp h₁
  have hY : Tendsto (fun n => weighted g (D n)) atTop (𝓝 (t • weighted g Q)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hij := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hD i) j).mul_const (Real.exp (g i j))
    simpa only [weighted, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hij
  have hm : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 (1 : ℝ)) := by
    refine EventuallyEq.tendsto ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_self (by positivity)
  have h := NormedSpace.tendsto_one_add_inv_smul_pow (m := id) hY hm
  rw [one_smul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (1 + (n : ℝ)⁻¹ • weighted g (D n)) ^ n = _
  congr 1
  ext i j
  simp only [weighted, D, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [hg, Real.exp_zero, mul_one, mul_one, inv_mul_cancel_left₀ (by positivity)]
    abel
  · rw [Matrix.one_apply_ne hij, zero_add, sub_zero, mul_assoc,
      inv_mul_cancel_left₀ (by positivity)]

private lemma integral_grid_limit (hQ : IsRateMatrix Q) {ν : Ω → ℝ} (hν : ∀ i, 0 ≤ ν i)
    [IsFiniteMeasure (ctmcPathMeasure hQ ν)] (g : Ω → Ω → ℝ) (hg : ∀ i, g i i = 0)
    (t : ℝ≥0) :
    Tendsto (fun n => ∫ x, Real.exp (gridSum g t n x) ∂ctmcPathMeasure hQ ν) atTop
      (𝓝 (∑ i, ∑ j, ν i * NormedSpace.exp ((t : ℝ) • weighted g Q) i j)) := by
  simp_rw [fun n => (integral_grid hQ hν g t n).2]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have h := (weighted_limit Q g hg t).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j).const_mul (ν i)

-- Apply the matrix limit twice: once for the desired expectation and once to obtain
-- uniform integrability via a bounded second moment.
private lemma grid_formula (hQ : IsRateMatrix Q) {ν : Ω → ℝ} (hν : ∀ i, 0 ≤ ν i)
    [IsProbabilityMeasure (ctmcPathMeasure hQ ν)] (g : Ω → Ω → ℝ) (hg : ∀ i, g i i = 0)
    (t : ℝ≥0) (f : (ℝ≥0 → Ω) → ℝ)
    (hf : ∀ᵐ x ∂ctmcPathMeasure hQ ν,
      Tendsto (fun n => Real.exp (gridSum g t n x)) atTop (𝓝 (f x))) :
    Integrable f (ctmcPathMeasure hQ ν) ∧
      (∫ x, f x ∂ctmcPathMeasure hQ ν) =
        ∑ i, ∑ j, ν i * NormedSpace.exp ((t : ℝ) • weighted g Q) i j := by
  let μ := ctmcPathMeasure hQ ν
  let F := fun n x => Real.exp (gridSum g t n x)
  have hI : ∀ n, Integrable (F n) μ := fun n => (integral_grid hQ hν g t n).1
  have hmeas := fun n => (hI n).aestronglyMeasurable
  let g₂ := fun i j => 2 * g i j
  have hs (n : ℕ) : (fun x => F n x ^ 2) = fun x => Real.exp (gridSum g₂ t n x) := by
    funext x
    simp only [F, gridSum, g₂, two_mul, sum_add_distrib, Real.exp_add, sq]
  obtain ⟨B, hB⟩ := (integral_grid_limit hQ hν g₂ (by simp [g₂, hg]) t).bddAbove_range
  have hui : UniformIntegrable F 1 μ := by
    refine uniformIntegrable_one_of_eLpNorm_bdd (p := 2) (by norm_num) (by norm_num) hmeas
      (R := (B ^ (2 : ℝ)⁻¹).toNNReal) fun n => ?_
    have h2 : MemLp (F n) 2 μ := by
      rw [memLp_two_iff_integrable_sq (hmeas n), hs]
      exact (integral_grid hQ hν g₂ t n).1
    rw [h2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.ofReal_le_coe]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hs]
    refine le_trans (Real.rpow_le_rpow ?_ (hB (Set.mem_range_self n)) (by positivity))
      (Real.le_coe_toNNReal _)
    exact integral_nonneg fun x => (Real.exp_pos _).le
  have hint := hui.integrable_of_ae_tendsto hf
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hmeas
    (memLp_one_iff_integrable.mpr hint) hui.1 hf
  exact ⟨hint, tendsto_nhds_unique (tendsto_integral_of_L1' f (Eventually.of_forall hI) hL)
    (integral_grid_limit hQ hν g hg t)⟩

end Approximation

/-- **Feynman–Kac formula for chord currents.** For a valid Schnakenberg network on a finite
nonempty state space, let `Q` be the row-oriented rate matrix with off-diagonal rates `M.W`.
For every initial probability vector `ν`, real chord parameter vector `lam`, and `t ≥ 0`,
the exponential of minus the paired chord current is integrable under `ctmcPathMeasure hQ ν`,
and its expectation is `∑ ω₀, ∑ ω', ν ω₀ * (exp (t L_lam)) ω' ω₀`. The diagonal of `L_lam`
is the original negative exit rate, as in `SchnakenbergNetwork.tilted`.

The discrete measurable space and the explicit nonnegativity and normalization of `ν`
express the finite-state probability law; stationarity of `ν` is not required.

Sources: D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg
network theory*, J. Stat. Phys. 127 (2007), 107–131, Section III, equations (40)–(46),
https://arxiv.org/abs/cond-mat/0512254; A. Faggionato and D. Di Pietro,
*Gallavotti–Cohen-type symmetry related to cycle decompositions for Markov chains and
biochemical applications*, J. Stat. Phys. 143 (2011), 11–32, Section 5.1,
equations (5.1)–(5.2), https://doi.org/10.1007/s10955-011-0161-7. -/
theorem feynmanKac_chordCurrents
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype ι]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (Q : Matrix Ω Ω ℝ) (hQ : IsRateMatrix Q)
    (hW : ∀ ω ω', ω ≠ ω' → Q ω ω' = M.W ω ω')
    (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hνsum : ∑ ω, ν ω = 1)
    (lam : ι → ℝ) (t : ℝ≥0) :
    Integrable (fun x => Real.exp (-∑ l, lam l * chordCurrent M l t x))
      (ctmcPathMeasure hQ ν) ∧
    (∫ x, Real.exp (-∑ l, lam l * chordCurrent M l t x) ∂ctmcPathMeasure hQ ν) =
      ∑ ω₀, ∑ ω', ν ω₀ * NormedSpace.exp ((t : ℝ) • M.tilted lam) ω' ω₀ := by
  let _ := pathMeasure_probability hQ hν hνsum
  let g := fun i j => -∑ l, lam l * M.increment l i j
  have hdiag (l : ι) (i : Ω) : M.increment l i i = 0 := by
    have hne : M.chord l ≠ (i, i) := fun h => (hM.chord_pos l).1 (by rw [h])
    simp [SchnakenbergNetwork.increment, hne]
  have hg : ∀ i, g i i = 0 := by simp [g, hdiag]
  have hmat : weighted g Q = (M.tilted lam)ᵀ := by
    ext i j
    by_cases h : j = i
    · subst j
      simp only [weighted, hg, Real.exp_zero, mul_one, hQ.diag_eq, transpose_apply,
        SchnakenbergNetwork.tilted, ite_true]
      congr 1
      exact sum_congr rfl fun k hk => hW i k (mem_erase.mp hk).1.symm
    · simp [weighted, g, SchnakenbergNetwork.tilted, h, hW i j (Ne.symm h)]
  have hlim : ∀ᵐ x ∂ctmcPathMeasure hQ ν, ∀ l,
      Tendsto (fun n => gridSum (M.increment l) t n x) atTop (𝓝 (chordCurrent M l t x)) := by
    refine ae_all_iff.mpr fun l => ?_
    filter_upwards [gridSum_ae hQ ν _ (hdiag l) t] with x hx
    obtain ⟨c, hc⟩ := hx
    rw [← hc.limUnder_eq] at hc
    simpa only [gridSum, sample, Nat.cast_add, Nat.cast_one, chordCurrent] using hc
  have h := grid_formula hQ hν g hg t (fun x =>
      Real.exp (-∑ l, lam l * chordCurrent M l t x)) (by
    filter_upwards [hlim] with x hx
    apply Tendsto.rexp
    have hsum := (tendsto_finsetSum univ fun l _ => (hx l).const_mul (lam l)).neg
    refine hsum.congr fun n => ?_
    simp only [gridSum, g, mul_sum, sum_neg_distrib]
    rw [sum_comm])
  rw [hmat, ← Matrix.transpose_smul, Matrix.exp_transpose] at h
  exact h

end WantedExt.StatisticalMechanics
