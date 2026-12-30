/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TypedCherryStrongLaw.Weights
import MathlibExt.Probability.Martingale.ConditionalVarianceCLT
import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Matrix.Order

/-!
# Gaussian limits for the triangular fluctuation recursion

Let the propagation rows be nonnegative and normalized, and let the bounded martingale increments
have conditional covariance entries converging almost surely to a fixed positive semidefinite
matrix. The count coordinates have a centered Gaussian limit after division by `√n` when the leaf
exponent is below `1/2`, and by `√(n log n)` when it equals `1/2`.
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted
open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped Topology Matrix RealInnerProductSpace

private abbrev I := FluctuationIndex
private abbrev D := (Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)
private abbrev V := I → ℝ
private abbrev M := Matrix I I ℝ
private abbrev Q := Fin 2 → Sym2 (Fin 2) → ℝ
private abbrev E := EuclideanSpace ℝ D

private lemma form_sum (t : V) (A : M) : t ⬝ᵥ A *ᵥ t = ∑ i, ∑ j, t i * A i j * t j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma form_scale (t : V) (A S : M) (s : ℝ) :
    (s⁻¹ • (t ᵥ* A)) ⬝ᵥ S *ᵥ (s⁻¹ • (t ᵥ* A)) = t ⬝ᵥ (A * S * Aᵀ) *ᵥ t / s ^ 2 := by
  rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t,
    ← Matrix.vecMul_transpose (A := Aᵀ), Matrix.transpose_transpose]
  simp only [smul_eq_mul, div_eq_mul_inv]; ring

private lemma form_limit (t : V) (A : ℕ → M) (S : M) (h : ∀ i j, Tendsto (fun n => A n i j) atTop
    (𝓝 (S i j))) :
    Tendsto (fun n => t ⬝ᵥ (A n) *ᵥ t) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)) := by
  simp_rw [form_sum]; exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((h i j).const_mul _).mul_const _

private lemma closed_psd {A : ℕ → M} {S : M} (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝
    (S i j)))
    (hA : ∀ᶠ n in atTop, (A n).PosSemidef) : S.PosSemidef := by
  apply isClosed_setOfPred_posSemidef.mem_of_tendsto _ hA
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h i))

private lemma psd_sum_transport (s : Finset ℕ) (W B : ℕ → M) (hB : ∀ k, (B k).PosSemidef) :
    (∑ k ∈ s, W k * B k * (W k)ᵀ).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : M).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    apply Matrix.PosSemidef.add _ ih
    have he : (W a)ᴴ = (W a)ᵀ := by ext; simp
    simpa only [he] using
      (hB a).mul_mul_conjTranspose_same (W a)

private lemma projected_bound (a t : V) (W : M) {s K δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hW : ∀ i j, |W i j| / s ≤ δ) (ha : ∀ j, |a j| ≤ K) :
    |(s⁻¹ • (t ᵥ* W)) ⬝ᵥ a| ≤ (∑ i, |t i|) * (Fintype.card I * K) * δ := by
  have hc j : |(s⁻¹ • (t ᵥ* W)) j| ≤ (∑ i, |t i|) * δ := by
    change |s⁻¹ * ∑ i, t i * W i j| ≤ _
    rw [abs_mul, abs_inv, abs_of_nonneg hs, Finset.sum_mul]
    calc _ ≤ s⁻¹ * ∑ i, |t i * W i j| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]; apply sum_le_sum; intro i _; rw [abs_mul]
        calc s⁻¹ * (|t i| * |W i j|) = |t i| * (|W i j| / s) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hW i j) (abs_nonneg _)
  calc _ ≤ ∑ j, |(s⁻¹ • (t ᵥ* W)) j * a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : I, ((∑ i, |t i|) * δ) * K := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul (hc j) (ha j) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

private noncomputable def coeff (q : Q) (s : ℕ → ℝ) (t : V) (n k : ℕ) : V :=
  if 2 ≤ k then (s n)⁻¹ • (t ᵥ* fluctuationWeight q (k + 1) n) else 0

private lemma row_lindeberg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : Q) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (t : V) (e : ℕ → Ω → V)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ k ω i, |e k ω i| ≤ K)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ n → ∀ i j,
      |fluctuationWeight q k n i j| / s n < ε) :
    LindebergConditionTriangular (fun n k ω => coeff q s t n k ⬝ᵥ e k ω) P := by
  intro ε hε
  let C : ℝ := (∑ i, |t i|) * (Fintype.card I * K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := ε / (C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply tendsto_const_nhds.congr'; filter_upwards [hv δ hδ] with n hn
  symm; apply Finset.sum_eq_zero; intro k hk
  apply integral_eq_zero_of_ae; apply ae_of_all; intro ω
  have hsmall : |coeff q s t n k ⬝ᵥ e k ω| ≤ ε := by
    by_cases hk' : 2 ≤ k
    · rw [coeff, ite_eq_left hk']
      apply (projected_bound _ _ _ (hs n) hδ.le
        (fun i j => (hn (k + 1) (by omega) (mem_range.mp hk) i j).le) (hb k ω)).trans
      change C * δ ≤ ε; dsimp [δ]; field_simp [show 0 < C + 1 by positivity]; linarith
    · simpa [coeff, hk'] using hε.le
  simp [Set.indicator_of_notMem (show ω ∉ {ω' | ε < |coeff q s t n k ⬝ᵥ e k ω'|} from not_lt.mpr
    hsmall)]

private lemma row_martingale {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (Y : ℕ → Ω → ℝ) (hm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (hi : ∀ k, Integrable (Y k) P) (hz : ∀ k, P[Y k | ℱ k] =ᵐ[P] 0) :
    Martingale (fun k ω => ∑ j ∈ range k, Y j ω) ℱ P := by
  let S (k : ℕ) (ω : Ω) := ∑ j ∈ range k, Y j ω
  have ha (k) : StronglyMeasurable[ℱ k] (S k) := Finset.stronglyMeasurable_fun_sum _ fun j hj =>
    (hm j).mono (ℱ.mono (mem_range.mp hj))
  have hI (k) : Integrable (S k) P := integrable_finsetSum _ fun j _ => hi j
  apply martingale_nat ha hI; intro k
  have h := condExp_add (hI k) (hi k) (ℱ k)
  have he : S (k + 1) = S k + Y k := by ext; simp [S, sum_range_succ]
  rw [he]; filter_upwards [h, hz k] with ω h₁ h₂
  rw [h₁, Pi.add_apply, h₂, Pi.zero_apply, add_zero, condExp_of_stronglyMeasurable (ℱ.le _) (ha _)
    (hI _)]

private lemma unfold_recursion {Ω : Type*} (q : Q) (X e : ℕ → Ω → V)
    (hrec : ∀ n, 2 ≤ n → ∀ ω, X (n + 1) ω =
      (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) *ᵥ X n ω + e n ω) {n : ℕ} (hn : 2 ≤ n) (ω) :
    X n ω = fluctuationWeight q 2 n *ᵥ X 2 ω +
      ∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n *ᵥ e k ω := by
  induction n, hn using Nat.le_induction with
  | base => have hw : fluctuationWeight q 2 2 = 1 := by rw [fluctuationWeight]; simp
            simp [hw]
  | succ n hn ih =>
    have hw : fluctuationWeight q (n + 1) (n + 1) = 1 := by rw [fluctuationWeight]; simp
    rw [hrec _ hn, ih, Matrix.mulVec_add, Matrix.mulVec_sum, Finset.sum_Ico_succ_top hn,
      hw, Matrix.one_mulVec]
    have h (k : ℕ) (hk : k ≤ n) : fluctuationWeight q k (n + 1) =
        (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) * fluctuationWeight q k n := by rw [fluctuationWeight,
          ite_eq_left hk]
    rw [h 2 hn, add_assoc, ← Matrix.mulVec_mulVec]; congr 1; congr 1
    apply Finset.sum_congr rfl; intro k hk; rw [h _ (Finset.mem_Ico.mp hk).2, Matrix.mulVec_mulVec]

private lemma projected_identity (q : Q) (s : ℕ → ℝ) (t : V) {Ω : Type*} (X e : ℕ → Ω → V)
    (hrec : ∀ n, 2 ≤ n → ∀ ω, X (n + 1) ω = (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) *ᵥ X n ω + e n ω)
    {n : ℕ} (hn : 2 ≤ n) (ω) :
    (t ⬝ᵥ X n ω) / s n - ∑ k ∈ range n, coeff q s t n k ⬝ᵥ e k ω =
      ((s n)⁻¹ • (t ᵥ* fluctuationWeight q 2 n)) ⬝ᵥ X 2 ω := by
  have hh : ∑ k ∈ range n, coeff q s t n k ⬝ᵥ e k ω =
      (∑ k ∈ Ico 2 n, t ⬝ᵥ fluctuationWeight q (k + 1) n *ᵥ e k ω) / s n := by
    rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_div]
    have he : ∑ k ∈ range 2, coeff q s t n k ⬝ᵥ e k ω = 0 := by
      apply Finset.sum_eq_zero; intro k hk; simp [coeff, (mem_range.mp hk).not_ge]
    rw [he, zero_add]; apply sum_congr rfl; intro k hk
    rw [coeff, ite_eq_left (mem_Ico.mp hk).1, smul_dotProduct, Matrix.dotProduct_mulVec,
      div_eq_inv_mul]; rfl
  rw [hh, unfold_recursion q X e hrec hn ω, dotProduct_add, dotProduct_sum, add_div,
    add_sub_cancel_right,
    smul_dotProduct, Matrix.dotProduct_mulVec, div_eq_inv_mul]; rfl

private lemma quad_sum_eq (q : Q) (s : ℕ → ℝ) (t : V) (B : ℕ → M) {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ range n, coeff q s t n k ⬝ᵥ B k *ᵥ coeff q s t n k) =
      (t ⬝ᵥ (∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * B k * (fluctuationWeight q (k + 1) n)ᵀ)
        *ᵥ t) / (s n) ^ 2 := by
  rw [← Finset.sum_range_add_sum_Ico _ hn, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_div]
  have h : ∑ k ∈ range 2, coeff q s t n k ⬝ᵥ B k *ᵥ coeff q s t n k = 0 := by
    apply sum_eq_zero; intro k hk; simp [coeff, (mem_range.mp hk).not_ge]
  rw [h, zero_add]; apply sum_congr rfl; intro k hk; rw [coeff, ite_eq_left (mem_Ico.mp hk).1,
    form_scale]

private lemma scaled_partialSum_clt {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (q : Q) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (e : ℕ → Ω → V) (B : ℕ → Ω → M)
    (hm : ∀ k j, StronglyMeasurable[ℱ (k + 1)] (fun ω => e k ω j))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ k ω j, |e k ω j| ≤ K)
    (hz : ∀ k t, P[fun ω => t ⬝ᵥ e k ω | ℱ k] =ᵐ[P] 0)
    (hcov : ∀ k t, P[fun ω => (t ⬝ᵥ e k ω) ^ 2 | ℱ k] =ᵐ[P] fun ω => t ⬝ᵥ B k ω *ᵥ t)
    (S : M) (hS : S.PosSemidef) (hB : ∀ᵐ ω ∂P, ∀ i j,
      Tendsto (fun n : ℕ => (∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * B k ω *
        (fluctuationWeight q (k + 1) n)ᵀ) i j / (s n) ^ 2) atTop (𝓝 (S i j)))
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ n → ∀ i j,
      |fluctuationWeight q k n i j| / s n < ε) (t : V) :
    TendstoInDistribution (fun n ω => ∑ k ∈ range n, coeff q s t n k ⬝ᵥ e k ω) atTop id
      (fun _ => P) (gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal) := by
  let Y (n k : ℕ) (ω : Ω) := coeff q s t n k ⬝ᵥ e k ω
  have hY (n k) : StronglyMeasurable[ℱ (k + 1)] (Y n k) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _ => stronglyMeasurable_const.mul (hm k j))
  have hL (n k) : MemLp (Y n k) 2 P := by
    apply MemLp.of_bound ((hY n k).mono (ℱ.le _)).aestronglyMeasurable (∑ j, |coeff q s t n k j| *
      K)
    apply ae_of_all; intro ω; apply (Finset.abs_sum_le_sum_abs ..).trans; apply sum_le_sum
    intro j _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb ..) (abs_nonneg _)
  apply MathlibExt.Probability.Martingale.tendstoInDistribution_martingale_condVar_lindeberg Y
    (fun _ => ℱ)
    (fun n => row_martingale P ℱ (Y n) (hY n) (fun k => (hL n k).integrable (by norm_num)) (fun k
      => hz k _))
    hL (row_lindeberg P q s hs t e hK hb hv)
  let A (n : ℕ) := predictableQuadraticVariation P ℱ (fun k ω => ∑ j ∈ range k, Y n j ω) n
  have he n ω : A n ω = ∑ k ∈ range n, (P[fun ω => (Y n k ω) ^ 2 | ℱ k]) ω := by
    simp only [A, predictableQuadraticVariation]; apply sum_congr rfl; intro k _; congr 2; ext w
    simp [sum_range_succ]
  have hmeas (n) : AEStronglyMeasurable (A n) P := by
    simp_rw [funext (he n)]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (stronglyMeasurable_condExp.mono
      (ℱ.le _)).aestronglyMeasurable
  apply tendstoInMeasure_of_tendsto_ae hmeas
  have hall := ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun k => hcov k (coeff q s t n k)))
  filter_upwards [hB, hall] with ω hω hc
  let C (n : ℕ) := ∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * B k ω *
    (fluctuationWeight q (k + 1) n)ᵀ
  have hh := form_limit t (fun n => ((s n) ^ 2)⁻¹ • C n) S (fun i j => by
    simpa only [C, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul] using hω i j)
  have hpos : 0 ≤ t ⬝ᵥ S *ᵥ t := by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg t
  rw [Real.coe_toNNReal _ hpos]; apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Matrix.smul_mulVec, dotProduct_smul, he, Finset.sum_congr rfl (fun k _ => hc n k),
    quad_sum_eq q s t _ hn, div_eq_inv_mul]; rfl

private def liftProjection (t : E) : V := fun i => i.elim 0 (fun j => t j)

private lemma lift_quad (t : E) (S : M) :
    liftProjection t ⬝ᵥ S *ᵥ liftProjection t = t.ofLp ⬝ᵥ S.submatrix some some *ᵥ t.ofLp := by
  simp [liftProjection, dotProduct, Matrix.mulVec, Fintype.sum_option, Matrix.submatrix]

private lemma lift_inner (t : E) (s : ℝ) (x : V) :
    inner ℝ (s⁻¹ • WithLp.toLp 2 (fun j => x (some j)) : E) t = (liftProjection t ⬝ᵥ x) / s := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, liftProjection, Fintype.sum_option, div_eq_mul_inv, mul_left_comm,
    ← Finset.mul_sum]; ring

private lemma gaussian_inner_law (S : M) (hS : S.PosSemidef) (t : E) :
    (multivariateGaussian (0 : E) (S.submatrix some some)).map (fun z => inner ℝ z t) =
      gaussianReal 0 (liftProjection t ⬝ᵥ S *ᵥ liftProjection t).toNNReal := by
  let G := multivariateGaussian (0 : E) (S.submatrix some some)
  let L := innerSL ℝ t
  have hL : (fun z : E => inner ℝ z t) = L := funext (fun z => real_inner_comm ..)
  have hvar : Var[L; G] = liftProjection t ⬝ᵥ S *ᵥ liftProjection t := by
    rw [← covariance_self (by fun_prop : AEMeasurable L G), lift_quad,
      ← covarianceBilin_multivariateGaussian (μ := (0:E)) (hS.submatrix some) t t,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    rfl
  have hmean : (∫ z, L z ∂G) = 0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]; simp [G]
  rw [hL]; change G.map L = _
  rw [IsGaussian.map_eq_gaussianReal, hmean, hvar]

private lemma projection_limit {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (q : Q) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (X e : ℕ → Ω → V) (B : ℕ → Ω → M)
    (hX : ∀ n j, Measurable (fun ω => X n ω j))
    (hrec : ∀ n, 2 ≤ n → ∀ ω, X (n + 1) ω = (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) *ᵥ X n ω + e n ω)
    (hm : ∀ k j, StronglyMeasurable[ℱ (k + 1)] (fun ω => e k ω j))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ k ω j, |e k ω j| ≤ K)
    (hz : ∀ k t, P[fun ω => t ⬝ᵥ e k ω | ℱ k] =ᵐ[P] 0)
    (hcov : ∀ k t, P[fun ω => (t ⬝ᵥ e k ω) ^ 2 | ℱ k] =ᵐ[P] fun ω => t ⬝ᵥ B k ω *ᵥ t)
    (S : M) (hS : S.PosSemidef) (hB : ∀ᵐ ω ∂P, ∀ i j,
      Tendsto (fun n : ℕ => (∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * B k ω *
        (fluctuationWeight q (k + 1) n)ᵀ) i j / (s n) ^ 2) atTop (𝓝 (S i j)))
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ n → ∀ i j,
      |fluctuationWeight q k n i j| / s n < ε) :
    TendstoInDistribution (fun n ω => (s n)⁻¹ • (WithLp.toLp 2 (fun j => X n ω (some j)) : E)) atTop
      id (fun _ => P) (multivariateGaussian (0:E) (S.submatrix some some)) := by
  let Z (n : ℕ) (ω : Ω) : E := (s n)⁻¹ • WithLp.toLp 2 (fun j => X n ω (some j))
  have hZ n : Measurable (Z n) := Measurable.const_smul ((WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval (fun j => hX n (some j)))) ((s n)⁻¹)
  apply TendstoInDistribution.of_inner aemeasurable_id (fun n => (hZ n).aemeasurable)
  intro t
  let v := liftProjection t
  let Y (n : ℕ) (ω : Ω) := ∑ k ∈ range n, coeff q s v n k ⬝ᵥ e k ω
  have hy := scaled_partialSum_clt P ℱ q s hs e B hm K hK hb hz hcov S hS hB hv v
  have hh n : Measurable (fun ω => inner ℝ (Z n ω) t) := ((continuous_id.inner (continuous_const
    (y := t))).measurable.comp (hZ n))
  have hdiff : TendstoInMeasure P ((fun n ω => inner ℝ (Z n ω) t) - Y) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae
    · exact fun n => (hh n).aestronglyMeasurable.sub (hy.forall_aemeasurable n).aestronglyMeasurable
    · apply ae_of_all; intro ω
      let b (n : ℕ) := ((s n)⁻¹ • (v ᵥ* fluctuationWeight q 2 n)) ⬝ᵥ X 2 ω
      have hw (i j : I) : Tendsto (fun n => fluctuationWeight q 2 n i j / s n) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [hv ε hε, eventually_ge_atTop 2] with n hn hn'
        simpa only [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (hs n)] using hn 2 le_rfl hn' i j
      have h₀ := tendsto_finsetSum (Finset.univ : Finset I) (fun j _ =>
        (tendsto_finsetSum (Finset.univ : Finset I) (fun i _ =>
          (hw i j).const_mul (v i))).mul_const (X 2 ω j))
      have hlim : Tendsto b atTop (𝓝 0) := by
        simpa only [b, dotProduct, Matrix.vecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, mul_zero, sum_const_zero,
            zero_mul] using h₀
      apply hlim.congr'; filter_upwards [eventually_ge_atTop 2] with n hn
      change b n = inner ℝ (Z n ω) t - Y n ω
      rw [show inner ℝ (Z n ω) t = _ from lift_inner t (s n) (X n ω)]
      exact (projected_identity q s v X e hrec hn ω).symm
  have h := tendstoInDistribution_of_tendstoInMeasure_sub _ _ hy hdiff (fun n =>
    (hh n).aemeasurable)
  refine ⟨h.forall_aemeasurable, by fun_prop, ?_⟩
  simpa only [id_eq, Measure.map_id, gaussian_inner_law S hS t] using h.tendsto

/-- Projecting a bounded martingale perturbation of the typed drift recursion onto the ten
count coordinates gives Gaussian fluctuations at the subcritical or critical scale whenever
its conditional covariance entries converge almost surely to a fixed positive semidefinite matrix.
-/
public theorem propagated_martingale_gaussian {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (X e : ℕ → Ω → (FluctuationIndex → ℝ))
    (B : ℕ → Ω → Matrix FluctuationIndex FluctuationIndex ℝ)
    (hX : ∀ n j, Measurable (fun ω => X n ω j))
    (hrec : ∀ n, 2 ≤ n → ∀ ω, X (n + 1) ω = (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) *ᵥ X n ω + e n ω)
    (hm : ∀ k j, StronglyMeasurable[ℱ (k + 1)] (fun ω => e k ω j))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ k ω j, |e k ω j| ≤ K)
    (hz : ∀ k t, P[fun ω => t ⬝ᵥ e k ω | ℱ k] =ᵐ[P] 0)
    (hcov : ∀ k t, P[fun ω => (t ⬝ᵥ e k ω) ^ 2 | ℱ k] =ᵐ[P] fun ω => t ⬝ᵥ B k ω *ᵥ t)
    (M₀ : Matrix FluctuationIndex FluctuationIndex ℝ) (hM : M₀.PosSemidef)
    (hB : ∀ᵐ ω ∂P, ∀ i j, Tendsto (fun n => B n ω i j) atTop (𝓝 (M₀ i j)))
    (critical : Bool) (hρ : if critical then leafExponent q = 1 / 2 else leafExponent q < 1 / 2) :
    let s (n : ℕ) := if critical then Real.sqrt (n * Real.log n) else Real.sqrt n
    ∃ S, TendstoInDistribution (fun (n : ℕ) ω => (s n)⁻¹ • (WithLp.toLp 2 (fun j =>
      X n ω (some j)) :
      EuclideanSpace ℝ ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)))) atTop id (fun _ => P)
      (multivariateGaussian 0 S) ∧ Matrix.PosSemidef S := by
  intro s
  have hs n : 0 ≤ s n := by cases critical <;> exact Real.sqrt_nonneg _
  have hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k, 2 ≤ k → k ≤ n → ∀ i j,
      |fluctuationWeight q k n i j| / s n < ε := by
    cases critical
    · exact subcritical_weights_vanish q hq hsum hρ
    · exact critical_weights_vanish q hq hsum hρ
  let A (v : ℕ → M) (n : ℕ) := ∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * v k *
    (fluctuationWeight q (k + 1) n)ᵀ
  have hnorm : ∃ S : M, ∀ v : ℕ → M, (∀ i j, Tendsto (fun n => v n i j) atTop (𝓝 (M₀ i j))) →
      ∀ i j, Tendsto (fun n => A v n i j / (s n) ^ 2) atTop (𝓝 (S i j)) := by
    cases critical
    · simpa only [s, Bool.false_eq_true, ite_false, Real.sq_sqrt (Nat.cast_nonneg _), A]
        using subcritical_covariance_transport q hρ M₀
    · obtain ⟨S, hS⟩ := critical_covariance_transport q hρ M₀
      refine ⟨S, fun v hv i j => (hS v hv i j).congr' ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [s, ite_true, A, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg
        (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))))]
  obtain ⟨S, hS⟩ := hnorm
  have hpos : S.PosSemidef := by
    let A₀ (n : ℕ) := ((s n) ^ 2)⁻¹ • A (fun _ => M₀) n
    apply closed_psd (A := A₀)
    · intro i j; simpa only [A₀, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul] using
        hS (fun _ => M₀) (fun _ _ => tendsto_const_nhds) i j
    · exact Eventually.of_forall fun n => (psd_sum_transport _ _ _ (fun _ =>
      hM)).smul (by positivity : 0 ≤ ((s n) ^ 2)⁻¹)
  refine ⟨S.submatrix some some, projection_limit P ℱ q s hs X e B hX hrec hm hK hb hz hcov S hpos
    ?_ hv, hpos.submatrix some⟩
  filter_upwards [hB] with ω hω
  exact hS (fun n => B n ω) hω

end WantedExt.Biology.TypedCherryStrongLawWanted
