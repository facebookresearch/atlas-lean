/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.ReplicatorPolynomial
public import MathlibExt.Probability.RandomPolynomial.ReciprocalKernel
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Data.Set.Card
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Distributions.SheppardArcsine
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Internal equilibria of a two-strategy game with equicorrelated Gaussian payoffs

Throughout, `n` is the number of **co-players**, so the paper's player count is `d = n + 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory RandomPolynomial Set

namespace EvolutionaryGame.CorrelatedPayoffs

private theorem replicatorPoly_weighted (n : ℕ) (β : Fin (n + 1) → ℝ) (y : ℝ) :
    replicatorPoly n β y = ∑ k : Fin (n + 1), ((n.choose k : ℝ) * y ^ (k : ℕ)) * β k := by
  unfold replicatorPoly
  exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm ..

/-- With `n` co-players, real payoff differences `βₖ`, and an interior strategy frequency
`0 < x < 1`, the fitness difference equals `(1-x)ⁿ P(x/(1-x))`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §2, derivation of (5). -/
theorem fitness_difference_eq (n : ℕ) (β : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∑ k, β k * (n.choose k : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (n - k)) =
      (1 - x) ^ n * replicatorPoly n β (x / (1 - x)) := by
  unfold replicatorPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hb : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hk : (1 - x) ^ n = (1 - x) ^ (n - k) * (1 - x) ^ (k : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : (k : ℕ) ≤ n)]
  rw [hk, div_pow]
  field_simp

/-- With `n` co-players the internal equilibrium count is the number of distinct positive
solutions of `P(y)=0`, where `P(y)=∑ₖ βₖ choose(n,k)yᵏ`; frequencies are `x=y/(1+y)`.
The natural cardinality convention gives zero for the identically zero polynomial with
infinitely many roots (a null event for standardized Gaussian coefficients).

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §2, (5). -/
noncomputable def internalCount (n : ℕ) (β : Fin (n + 1) → ℝ) : ℕ :=
  {y : ℝ | 0 < y ∧ replicatorPoly n β y = 0}.ncard

/-- With `n` co-players and arbitrary real payoff differences `βₖ`, the number of distinct
positive roots of the odds polynomial equals the number of interior frequencies at which the
fitness difference vanishes. The correspondence is `y=x/(1-x)`, with inverse `x=y/(1+y)`.
Both natural cardinalities are zero for the identically zero polynomial.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §2, derivation of (5). -/
theorem internalCount_eq_frequency_count (n : ℕ) (β : Fin (n + 1) → ℝ) :
    internalCount n β = {x : ℝ | x ∈ Ioo 0 1 ∧
      ∑ k, β k * (n.choose k : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (n - k) = 0}.ncard := by
  symm
  unfold internalCount
  apply Set.ncard_congr (fun x _ ↦ x / (1 - x))
  · rintro x ⟨hx, h⟩
    have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
    rw [fitness_difference_eq n β hx] at h
    exact ⟨div_pos hx.1 h₁, (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ h₁.ne')⟩
  · rintro x z ⟨hx, _⟩ ⟨hz, _⟩ h
    have e := (div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hz.2).ne').mp h
    linarith
  · rintro y ⟨hy, hP⟩
    let x := y / (1 + y)
    have hd : 0 < 1 + y := by linarith
    have hx : x ∈ Ioo 0 1 := ⟨div_pos hy hd, (div_lt_one hd).mpr (by linarith)⟩
    have hxy : x / (1 - x) = y := by
      apply (div_eq_iff (sub_pos.mpr hx.2).ne').mpr
      dsimp [x]
      field_simp
      ring
    exact ⟨x, ⟨hx, by rw [fitness_difference_eq n β hx, hxy, hP, mul_zero]⟩, hxy⟩

/-- At correlation `0 ≤ r ≤ 1`, the payoff differences against `k = 0,…,n` co-players have
the centered joint Gaussian law with unit diagonal covariance and off-diagonal covariance `r`.
The formula defines a measure for every real `r`; only the stated range is used as a game model.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §3, Lemma 3.1. -/
noncomputable def payoffLaw (n : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  multivariateGaussian 0 (equicorrelationMatrix (Fin (n + 1)) r)

/-- For `n` co-players and real payoff differences `β`, the number of linearly stable internal
equilibria counts distinct positive roots `y` of the replicator polynomial at which `P′(y) < 0`.
A multiple root, including a tangency, is not counted by this strict linear stability test.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, proof of Theorem 3.6, (22)–(23). -/
noncomputable def stableInternalCount (n : ℕ) (β : Fin (n + 1) → ℝ) : ℕ :=
  {y : ℝ | 0 < y ∧ replicatorPoly n β y = 0 ∧ deriv (replicatorPoly n β) y < 0}.ncard

/-- For `n` co-players and `0 ≤ r ≤ 1`, `expectedInternalCount n r` is the expectation of the
number of distinct positive roots of the game polynomial under the centered Gaussian payoff law
with unit variances and off-diagonal correlations `r`. The displayed integral is defined for all
real `r` but is used as this game model only on `[0,1]`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §2, (5), and §3, Lemma 3.1. -/
noncomputable def expectedInternalCount (n : ℕ) (r : ℝ) : ℝ :=
  ∫ b, (internalCount n (fun i ↦ b i) : ℝ) ∂payoffLaw n r

/-- For `n` co-players and `0 ≤ r ≤ 1`, `expectedStableInternalCount n r` is the expected
number of positive roots with strictly negative derivative under the centered equicorrelated
Gaussian payoff law. The integral is defined for all `r` but is used as this model on `[0,1]`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorem 3.6, (21)–(23). -/
noncomputable def expectedStableInternalCount (n : ℕ) (r : ℝ) : ℝ :=
  ∫ b, (stableInternalCount n (fun i ↦ b i) : ℝ) ∂payoffLaw n r

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- For any co-player count `n` and real parameter `r`, `payoffLaw n r` is invariant under
simultaneous sign reversal of all coefficients. This gives the joint symmetry used in the
stability argument for `0 ≤ r ≤ 1`; symmetry of the marginal laws alone does not suffice in general.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, proof of Theorem 3.6; the invariance here is derived
from the centered Gaussian law itself. -/
theorem payoffLaw_map_neg (n : ℕ) (r : ℝ) : (payoffLaw n r).map Neg.neg = payoffLaw n r := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := equicorrelationMatrix (Fin (n + 1)) r
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  change ((stdGaussian E).map (fun x ↦ 0 + A x)).map Neg.neg =
    (stdGaussian E).map (fun x ↦ 0 + A x)
  simp only [zero_add]
  have hneg : (stdGaussian E).map (LinearIsometryEquiv.neg ℝ (E := E)) = stdGaussian E :=
    stdGaussian_map _
  calc ((stdGaussian E).map A).map Neg.neg =
        ((stdGaussian E).map (LinearIsometryEquiv.neg ℝ (E := E))).map A := by
          rw [Measure.map_map (by fun_prop) A.continuous.measurable,
            Measure.map_map A.continuous.measurable (by fun_prop)]
          congr 1
          funext x
          simp
    _ = _ := by rw [hneg]

/-- For `n` co-players and `0 ≤ r ≤ 1`, the polynomial covariance kernel is
`(1-r) ∑ₖ choose(n,k)² (xy)ᵏ + r(1+x)ⁿ(1+y)ⁿ`. The expression is defined for all real `r,x,y`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Lemma 3.1, (10)–(13a). -/
noncomputable def gameKernel (n : ℕ) (r x y : ℝ) : ℝ :=
  (1 - r) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) ^ 2 * (x * y) ^ k) +
    r * (1 + x) ^ n * (1 + y) ^ n

private theorem binomial_sum (n : ℕ) (x : ℝ) :
    (∑ k : Fin (n + 1), (n.choose k : ℝ) * x ^ (k : ℕ)) = (1 + x) ^ n := by
  rw [add_comm (1 : ℝ), add_pow, Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ) * x ^ k)]
  simp [mul_comm]

/-- With `n` co-players and `0 ≤ r ≤ 1`, the actual covariance of `P(x)` and `P(y)` under the
centered equicorrelated Gaussian payoff law is `gameKernel n r x y`, for all real `x,y`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Lemma 3.1, (9)–(13a). -/
theorem covariance_replicatorPoly (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 1) (x y : ℝ) :
    cov[fun b ↦ replicatorPoly n (fun i ↦ b i) x, fun b ↦ replicatorPoly n (fun i ↦ b i) y;
      payoffLaw n r] = gameKernel n r x y := by
  let μ := payoffLaw n r
  let : IsGaussian μ := isGaussian_multivariateGaussian
  have hL (i : Fin (n + 1)) : MemLp (fun b : EuclideanSpace ℝ (Fin (n + 1)) ↦ b i) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hc (i j : Fin (n + 1)) : cov[fun b ↦ b i, fun b ↦ b j; μ] =
      if i = j then 1 else r := covariance_eval_multivariateGaussian
        (equicorrelationMatrix_posSemidef _ hr) i j
  unfold gameKernel
  simp_rw [replicatorPoly_weighted]
  rw [covariance_weighted_sum_of_equicorrelated (μ := μ) hL hc, binomial_sum, binomial_sum]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((n.choose k : ℝ) * x ^ k) * ((n.choose k : ℝ) * y ^ k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

private theorem kernel_positive (n : ℕ) {r x y : ℝ} (hr : r ∈ Icc 0 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < gameKernel n r x y := by
  have hs : 0 < ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) ^ 2 * (x * y) ^ k :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, by simp, by simp⟩
  unfold gameKernel
  rcases lt_or_eq_of_le hr.2 with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hs)
      (mul_nonneg (mul_nonneg hr.1 (by positivity)) (by positivity))
  · subst r
    simp only [sub_self, zero_mul, zero_add, one_mul]
    positivity

private theorem kernel_reciprocal (n : ℕ) (r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gameKernel n r x y = x ^ n * y ^ n * gameKernel n r x⁻¹ y⁻¹ := by
  have hs : (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2 * (x*y)^k) =
      (x*y)^n * ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2 * (x⁻¹*y⁻¹)^k := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect
      (fun k ↦ (n.choose k : ℝ)^2 * (x*y)^k) (n+1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.choose_symm hkn]
    have hpow : (x*y)^n = (x*y)^(n-k) * (x*y)^k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hpow, ← mul_inv, inv_pow]
    field_simp
  have hxy (z : ℝ) (hz : 0 < z) : (1 + z)^n = z^n * (1 + z⁻¹)^n := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  unfold gameKernel
  rw [hs, mul_pow, hxy x hx, hxy y hy]
  ring

/-- For `n` co-players, `0 ≤ r ≤ 1`, and `t > 0`, the density from the mixed logarithmic
kernel derivative satisfies `f(1/t) = t² f(t)`, including the rank-one endpoint `r = 1`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorem 3.2(1), (14). -/
theorem game_density_inv (n : ℕ) {r t : ℝ} (hr : r ∈ Icc 0 1) (ht : 0 < t) :
    edelmanKostlanDensity (gameKernel n r) t⁻¹ = t ^ 2 * edelmanKostlanDensity (gameKernel n r) t :=
  edelmanKostlanDensity_inv (fun _ hx _ hy ↦ kernel_positive n hr hx.le hy.le)
    (fun x _ y _ ↦ by unfold gameKernel; fun_prop)
    (fun _ hx _ hy ↦ kernel_reciprocal n r hx hy) ht

private theorem density_continuousAt (n : ℕ) {r t : ℝ} (hr : r ∈ Icc 0 1) (ht : 0 ≤ t) :
    ContinuousAt (edelmanKostlanDensity (gameKernel n r)) t := by
  let L := fun x y ↦ Real.log (gameKernel n r x y)
  have hL : ContDiffAt ℝ 2 L.uncurry (t, t) := by
    have hk : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ gameKernel n r p.1 p.2) (t,t) := by
      unfold gameKernel
      fun_prop
    exact hk.log (kernel_positive n hr ht ht).ne'
  have hDy : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv (L p.1) p.2) (t, t) := by
    let F := fun (p : ℝ × ℝ) (y : ℝ) ↦ L p.1 y
    have hF : ContDiffAt ℝ 2 F.uncurry ((t, t), t) :=
      hL.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2)) ((t,t),t) (by fun_prop)
    exact (hF.fderiv (g := Prod.snd) contDiffAt_snd (m := 1) (by decide)).clm_apply contDiffAt_const
  let D := fun y x ↦ deriv (L x) y
  have hD : ContDiffAt ℝ 1 D.uncurry (t, t) :=
    hDy.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) (t, t) (by fun_prop)
  have hxy : ContDiffAt ℝ 0 (fun z ↦ deriv (D z) z) t :=
    (hD.fderiv (g := id) contDiffAt_id (m := 0) (by decide)).clm_apply contDiffAt_const
  exact hxy.continuousAt.sqrt.div_const _

/-- For `n` co-players and `0 ≤ r ≤ 1`, the game kernel's Edelman–Kostlan expression `f` is
integrable on `(0,∞)` and its positive-ray integral equals twice its integral on `(0,1)`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorem 3.2(2), (15)–(17). -/
theorem game_density_integral (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    let f := edelmanKostlanDensity (gameKernel n r)
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = 2 * ∫ t in Ioo 0 1, f t := by
  have hc : ContinuousOn (edelmanKostlanDensity (gameKernel n r)) (Icc 0 1) :=
    fun _ ht ↦ (density_continuousAt n hr ht.1).continuousWithinAt
  exact integral_Ioi_eq_twice_of_reciprocal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (fun _ ht ↦ game_density_inv n hr ht)

private theorem marginal (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 1) (i : Fin (n + 1)) :
    MeasurePreserving (fun b : EuclideanSpace ℝ (Fin (n + 1)) ↦ b i)
      (payoffLaw n r) (gaussianReal 0 1) := by
  simpa [payoffLaw, equicorrelationMatrix] using
    (measurePreserving_eval_multivariateGaussian (μ := 0) (i := i)
      (equicorrelationMatrix_posSemidef (Fin (n + 1)) hr))

private theorem ae_nonzero (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 1) (i : Fin (n + 1)) :
    ∀ᵐ b ∂payoffLaw n r, b i ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  apply ae_iff.mpr
  simp only [not_not]
  exact ((marginal n hr i).measure_preimage
    (measurableSet_singleton (0 : ℝ)).nullMeasurableSet).trans (measure_singleton 0)

/-- At perfect correlation, in every game size `n+1` the internal equilibrium count is almost
surely zero: all standardized Gaussian payoff differences coincide, and the common nonzero
value times `(1+y)ⁿ` has no positive root.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorem 1.1(3), endpoint `r=1`. -/
theorem internalCount_eq_zero_ae_perfect (n : ℕ) :
    ∀ᵐ b ∂payoffLaw n 1, internalCount n (fun i ↦ b i) = 0 := by
  have hr : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let μ := payoffLaw n 1
  let : IsGaussian μ := isGaussian_multivariateGaussian
  let X := fun (i : Fin (n + 1)) (b : EuclideanSpace ℝ (Fin (n + 1))) ↦ b i
  have hL (i) : MemLp (X i) 2 μ := IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hmean (i) : ∫ b, X i b ∂μ = 0 := by
    change ∫ b, (EuclideanSpace.proj i) b ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_id_comm]
    · simp [μ, payoffLaw]
    · exact IsGaussian.integrable_id
  have heq (i) : ∀ᵐ b ∂μ, X i b = X 0 b := by
    have hv : Var[X i - X 0; μ] = 0 := by
      rw [variance_sub (hL i) (hL 0)]
      dsimp only [X, μ, payoffLaw]
      rw [variance_eval_multivariateGaussian (equicorrelationMatrix_posSemidef _ hr),
        covariance_eval_multivariateGaussian (equicorrelationMatrix_posSemidef _ hr),
        variance_eval_multivariateGaussian (equicorrelationMatrix_posSemidef _ hr)]
      norm_num [equicorrelationMatrix]
    have ha := ae_eq_integral_of_variance_eq_zero ((hL i).sub (hL 0)) hv
    filter_upwards [ha] with b hb
    change X i b - X 0 b = ∫ z, X i z - X 0 z ∂μ at hb
    rw [integral_sub ((hL i).integrable (by norm_num)) ((hL 0).integrable (by norm_num)),
      hmean, hmean, sub_zero] at hb
    exact sub_eq_zero.mp hb
  filter_upwards [ae_all_iff.mpr heq, ae_nonzero n hr 0] with b h hb
  have hset : {y : ℝ | 0 < y ∧ replicatorPoly n (fun i ↦ b i) y = 0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy, hzero⟩
    rw [replicatorPoly_weighted] at hzero
    have hall : ∀ i, b i = b 0 := h
    change (∑ i : Fin (n+1), ((n.choose i : ℝ) * y ^ (i : ℕ)) * b i) = 0 at hzero
    have hh : (∑ i : Fin (n+1), ((n.choose i : ℝ) * y ^ (i : ℕ)) * b i) =
        (1 + y) ^ n * b 0 := by
      rw [← binomial_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hall i)
    rw [hh] at hzero
    exact (mul_ne_zero (by positivity) hb) hzero
  simp [internalCount, hset]

/-- For every co-player count `n` the mean number of internal equilibria is zero at `r = 1`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Proposition 4.1, endpoint `r = 1`. -/
theorem expectedInternalCount_perfect (n : ℕ) : expectedInternalCount n 1 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [internalCount_eq_zero_ae_perfect n] with b hb
  simp [hb]

private theorem linear_count (β : Fin 2 → ℝ) (hb : β 1 ≠ 0) :
    internalCount 1 β = if 0 < -(β 0) / β 1 then 1 else 0 := by
  have hP (y : ℝ) : replicatorPoly 1 β y = 0 ↔ y = -(β 0) / β 1 := by
    rw [replicatorPoly_weighted]
    change (∑ i : Fin 2, ((Nat.choose 1 i : ℝ) * y ^ (i : ℕ)) * β i) = 0 ↔ _
    rw [Fin.sum_univ_two, eq_div_iff hb]
    norm_num
    constructor <;> intro h <;> linarith
  unfold internalCount
  by_cases h : 0 < -(β 0) / β 1
  · have hset : {y : ℝ | 0 < y ∧ replicatorPoly 1 β y = 0} = {-(β 0) / β 1} := by
      ext y
      simp only [mem_ofPred_eq, mem_singleton_iff, hP]
      exact ⟨And.right, fun e ↦ ⟨e.symm ▸ h, e⟩⟩
    simp [hset, h]
  · have hset : {y : ℝ | 0 < y ∧ replicatorPoly 1 β y = 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy, hzero⟩
      exact h ((hP y).mp hzero ▸ hy)
    simp [hset, h]

/-- With two players and two strategies, jointly Gaussian, centered, unit-variance differences with
common correlation `0 ≤ r ≤ 1` have one internal equilibrium exactly when the linear polynomial has
opposite-sign coefficients (apart from null coordinate axes). Its expected count is `arccos r / π`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §2 (5); the two-player evaluation is derived
here using Sheppard's bivariate Gaussian quadrant formula, W. F. Sheppard (1899). -/
theorem expected_internalCount_two_players {r : ℝ} (hr : r ∈ Icc 0 1) :
    (∫ b, (internalCount 1 (fun i ↦ b i) : ℝ) ∂payoffLaw 1 r) = Real.arccos r / Real.pi := by
  rcases lt_or_eq_of_le hr.2 with hr' | rfl
  swap
  · rw [Real.arccos_one, zero_div]
    apply integral_eq_zero_of_ae
    filter_upwards [internalCount_eq_zero_ae_perfect 1] with b hb
    simp [hb]
  let μ := payoffLaw 1 r
  let : IsGaussian μ := isGaussian_multivariateGaussian
  let A := fun i : Fin 2 ↦ {b : EuclideanSpace ℝ (Fin 2) | 0 < b i}
  have hA (i) : MeasurableSet (A i) := measurableSet_lt measurable_const (by fun_prop)
  let B := A 0 ∩ A 1
  have hB : MeasurableSet B := (hA 0).inter (hA 1)
  have hhalf (i) : μ.real (A i) = 1 / 2 := by
    calc μ.real (A i) = (gaussianReal 0 1).real (Ioi 0) :=
            (marginal 1 hr i).measureReal_preimage measurableSet_Ioi.nullMeasurableSet
      _ = 1 / 2 := by
        rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
          ← cdf_eq_real, cdf_gaussianReal_zero]
        norm_num
  have hboth : μ.real B = 1 / 4 + Real.arcsin r / (2 * Real.pi) :=
    MathlibExt.Probability.Distributions.SheppardArcsine.sheppard_quadrant_probability_arcsine
      r ⟨by linarith [hr.1], hr'⟩
  have he : (fun b ↦ (internalCount 1 (fun i ↦ b i) : ℝ)) =ᵐ[μ]
      fun b ↦ (A 0).indicator 1 b + (A 1).indicator 1 b - 2 * B.indicator 1 b := by
    filter_upwards [ae_nonzero 1 hr 0, ae_nonzero 1 hr 1] with b h0 h1
    rw [linear_count _ h1]
    rcases lt_or_gt_of_ne h0 with h₀ | h₀ <;> rcases lt_or_gt_of_ne h1 with h₁ | h₁ <;>
      simp [A, B, Set.indicator, div_pos_iff, h₀, h₁, not_lt.mpr (le_of_lt h₀),
        not_lt.mpr (le_of_lt h₁)]
    norm_num
  have hi (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : MeasurableSet s) :
      Integrable (s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) μ :=
    (integrable_const _).indicator hs
  have hsum : Integrable (fun b : EuclideanSpace ℝ (Fin 2) ↦
      (A 0).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) b + (A 1).indicator 1 b) μ :=
    (hi _ (hA 0)).add (hi _ (hA 1))
  rw [integral_congr_ae he, integral_sub hsum ((hi _ hB).const_mul 2),
    integral_add (hi _ (hA 0)) (hi _ (hA 1)), integral_const_mul, integral_indicator_one (hA 0),
    integral_indicator_one (hA 1), integral_indicator_one hB, hhalf, hhalf, hboth,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp [Real.pi_ne_zero]
  ring

end EvolutionaryGame.CorrelatedPayoffs
