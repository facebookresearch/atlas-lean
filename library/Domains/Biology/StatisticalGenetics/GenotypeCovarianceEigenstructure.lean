/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigenstructure of the K-population genotype covariance matrix

The sample-centred genotype covariance of diploid samples from `K` populations,
scaled by `2P(1-P)`, and its eigenvalues: within-population contrasts with
eigenvalues `1 - τ_k`, and the between-population structure matrix.

## References

* [N. Patterson, A. L. Price and D. Reich, *Population Structure and Eigenanalysis*
  (Theorem 3 and its proof)][patterson2006population].
-/

namespace WantedExt.Biology.GenotypeCovarianceEigenstructureWanted

open Matrix

@[expose] public section

/-- Genetic drift coefficient `τ_k = B_{kk}` of population `k`. -/
def driftCoeff {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) (a : Fin K) : ℝ := B a a

/-- Sample-centred allele count `C*_j = C_j - C̄` of sample `j`, where
`C̄` is the mean count over the `Fintype.card J` samples. -/
noncomputable def centeredCount {J Ω : Type*} [Fintype J] (C : Ω → (J → ℕ))
    (j : J) : Ω → ℝ :=
  fun ω => (C ω j : ℝ) - (Fintype.card J : ℝ)⁻¹ * ∑ i, (C ω i : ℝ)

/-- Sample-centred genotype covariance matrix `V*`, with entries
`V*_{ij} = Cov(C*_i, C*_j)`. -/
noncomputable def centeredCov {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (C : Ω → (J → ℕ)) (μ : MeasureTheory.Measure Ω) : Matrix J J ℝ :=
  Matrix.of fun i j =>
    ProbabilityTheory.covariance (centeredCount C i) (centeredCount C j) μ

/-- Scaled genotype covariance matrix `R* = V* / (2P(1-P))`. -/
noncomputable def scaledCov {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (C : Ω → (J → ℕ)) (μ : MeasureTheory.Measure Ω) (P : ℝ) : Matrix J J ℝ :=
  (2 * P * (1 - P))⁻¹ • centeredCov C μ

/-- Population-size vector `u = (√M(1), …, √M(K))`. -/
noncomputable def sqrtPopSize {K : ℕ} (M : Fin K → ℕ) : Fin K → ℝ :=
  fun a => √((M a : ℝ))

/-- Diagonal matrix `D = diag(u)` of population-size square roots. -/
noncomputable def sizeDiag {K : ℕ} (M : Fin K → ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (sqrtPopSize M)

/-- Population centring matrix `T = I_K - uuᵀ/M`, where `M` is the total
sample count. -/
noncomputable def popCenter {K : ℕ} (M : Fin K → ℕ) (Mtot : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  1 - Matrix.of fun a b => sqrtPopSize M a * sqrtPopSize M b / (Mtot : ℝ)

/-- Population basis vector `f^[k] = M(k)^{-1/2} 1_{j : k(j) = k}`. -/
noncomputable def popBasis {K : ℕ} {J : Type*} (pop : J → Fin K)
    (M : Fin K → ℕ) (a : Fin K) : J → ℝ :=
  fun j => if pop j = a then (√((M a : ℝ)))⁻¹ else 0

/-- Between-population structure matrix
`S = T[diag(1 - τ_1, …, 1 - τ_K) + 2DBD]T`. -/
noncomputable def structMat {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ)
    (M : Fin K → ℕ) (Mtot : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  popCenter M Mtot *
    (Matrix.diagonal (fun a => 1 - driftCoeff B a) +
      2 • (sizeDiag M * B * sizeDiag M)) * popCenter M Mtot

/-- Space `F` spanned by the population basis vectors. -/
noncomputable def popSpace {K : ℕ} {J : Type*} (pop : J → Fin K)
    (M : Fin K → ℕ) : Submodule ℝ (J → ℝ) :=
  Submodule.span ℝ (Set.range (popBasis pop M))

/-- Coordinate lift from population weights to sample vectors,
`w ↦ ∑_k w_k f^[k]`. -/
noncomputable def liftPop {K : ℕ} {J : Type*} (pop : J → Fin K)
    (M : Fin K → ℕ) (w : Fin K → ℝ) : J → ℝ :=
  fun j => ∑ a, w a • popBasis pop M a j

-- Keep the unused `[Fintype J]` binder to preserve the frozen signature from `WantedExt`.
/-- Sample centring matrix `H = I - 11ᵀ/M`. -/
@[nolint unusedArguments]
noncomputable def sampleCenter {J : Type*} [Fintype J] [DecidableEq J]
    (Mtot : ℕ) : Matrix J J ℝ :=
  1 - Matrix.of (fun _ _ : J => (1 : ℝ) / (Mtot : ℝ))

/-- Uncentred covariance form `A` with
`A_{ij} = (1 - τ_{k(i)}) δ_{ij} + 2B_{k(i),k(j)}`. -/
def uncenteredForm {K : ℕ} {J : Type*} [DecidableEq J]
    (pop : J → Fin K) (B : Matrix (Fin K) (Fin K) ℝ) : Matrix J J ℝ :=
  Matrix.diagonal (fun j => 1 - driftCoeff B (pop j)) +
    2 • Matrix.of (fun i j => B (pop i) (pop j))

/-- Closed form `HAH` of the scaled covariance matrix, built from the drift
matrix, the population assignment and the total sample count only. -/
noncomputable def closedForm {K : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (pop : J → Fin K) (B : Matrix (Fin K) (Fin K) ℝ) (Mtot : ℕ) :
    Matrix J J ℝ :=
  sampleCenter Mtot * uncenteredForm pop B * sampleCenter Mtot

/-- Infimum of the real eigenvalue set of `B`: its least element when nonempty,
and zero when empty. -/
noncomputable def leastEigenvalue {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  sInf {μ : ℝ | ∃ w : Fin K → ℝ, w ≠ 0 ∧ B *ᵥ w = μ • w}

/-- Infimum of the population sizes as real numbers: their minimum when `K > 0`,
and zero when `K = 0`. -/
noncomputable def minPopSize {K : ℕ} (M : Fin K → ℕ) : ℝ :=
  sInf (Set.range fun a => (M a : ℝ))

end

section Population

variable {K : ℕ} {J : Type*} [Fintype J] (pop : J → Fin K) (M : Fin K → ℕ)

private lemma sum_over_pop
    (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a) (f : Fin K → ℝ) :
    ∑ j, f (pop j) = ∑ a, (M a : ℝ) * f a := by
  classical
  calc
    _ = ∑ a, ∑ j ∈ Finset.univ.filter (fun j => pop j = a), f (pop j) :=
      (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_congr rfl (g := fun _ => f a) (fun j hj =>
        congrArg f (Finset.mem_filter.mp hj).2)]
      simp [hM]

private lemma card_total
    (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a) :
    Fintype.card J = ∑ a, M a := by
  simpa [hM] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := pop) (fun _ _ => Finset.mem_univ _))

private lemma size_pos (hMpos : ∀ a, 1 ≤ M a) (a : Fin K) : 0 < sqrtPopSize M a :=
  Real.sqrt_pos.2 (by exact_mod_cast hMpos a : (0 : ℝ) < M a)

omit [Fintype J] in
private lemma lift_apply (w : Fin K → ℝ) (j : J) :
    liftPop pop M w j = w (pop j) / sqrtPopSize M (pop j) := by
  simp [liftPop, popBasis, sqrtPopSize, mul_ite, div_eq_mul_inv]

private noncomputable def liftMap : (Fin K → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun := liftPop pop M
  map_add' x y := by ext j; simp [lift_apply, add_div]
  map_smul' c x := by ext j; simp [lift_apply, mul_div_assoc]

omit [Fintype J] in
-- A population coordinate is a coefficient of a normalized indicator, not its sample value.
private lemma lift_range : LinearMap.range (liftMap pop M) = popSpace pop M := by
  classical
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    change liftPop pop M w ∈ _
    have e : liftPop pop M w = ∑ a, w a • popBasis pop M a := by ext j; simp [liftPop]
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, ?_⟩
    ext j
    change liftPop pop M (Pi.single a 1) j = _
    by_cases h : pop j = a <;> simp [lift_apply, popBasis, sqrtPopSize, h]

private lemma pop_surj (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) : Function.Surjective pop := by
  intro a
  obtain ⟨j, hj⟩ := Finset.card_pos.mp ((hM a).symm ▸ hMpos a : 0 < _)
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

omit [Fintype J] in
private lemma lift_inj (hs : Function.Surjective pop) (hMpos : ∀ a, 1 ≤ M a) :
    Function.Injective (liftMap pop M) := by
  intro x y h
  ext a
  obtain ⟨j, rfl⟩ := hs a
  have he := congrFun h j
  change liftPop pop M x j = liftPop pop M y j at he
  simpa [lift_apply, (size_pos M hMpos _).ne'] using he

omit [Fintype J] in
private lemma population_constant (hs : Function.Surjective pop) (hMpos : ∀ a, 1 ≤ M a)
    (v : J → ℝ) : v ∈ popSpace pop M ↔ ∀ i j, pop i = pop j → v i = v j := by
  rw [← lift_range]
  constructor
  · rintro ⟨w, rfl⟩ i j h
    change liftPop pop M w i = liftPop pop M w j
    simp [lift_apply, h]
  · intro h
    refine ⟨fun a => v (hs a).choose * sqrtPopSize M a, ?_⟩
    ext j
    change liftPop pop M _ j = _
    rw [lift_apply, mul_div_cancel_right₀ _ (size_pos M hMpos _).ne']
    exact h _ _ (hs _).choose_spec

end Population

section Centering

variable {K : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (pop : J → Fin K) (M : Fin K → ℕ)

private lemma size_sq (a : Fin K) : sqrtPopSize M a ^ 2 = M a := Real.sq_sqrt (by positivity)

omit [DecidableEq J] in
private lemma basis_dot (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) (a b : Fin K) :
    popBasis pop M a ⬝ᵥ popBasis pop M b = if a = b then 1 else 0 := by
  classical
  unfold dotProduct popBasis
  by_cases hab : a = b
  · subst b
    simp_rw [← sq, ite_pow, zero_pow (by decide : 2 ≠ 0), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp [← Finset.sum_filter, hM, Nat.ne_of_gt (hMpos a)]
  · rw [ite_eq_right hab]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : pop j = a <;> simp [h, hab]

private lemma sampleCenter_apply (N : ℕ) (v : J → ℝ) (i : J) :
    (sampleCenter N *ᵥ v) i = v i - (N : ℝ)⁻¹ * ∑ j, v j := by
  rw [sampleCenter, sub_mulVec, one_mulVec]
  simp [mulVec, dotProduct, ← Finset.mul_sum]

private lemma popCenter_apply (N : ℕ) (w : Fin K → ℝ) (a : Fin K) :
    (popCenter M N *ᵥ w) a = w a - sqrtPopSize M a / N * (sqrtPopSize M ⬝ᵥ w) := by
  rw [popCenter, sub_mulVec, one_mulVec]
  simp only [Pi.sub_apply, mulVec, dotProduct, of_apply, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq J] in
private lemma sum_lift (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) (w : Fin K → ℝ) :
    ∑ j, liftPop pop M w j = sqrtPopSize M ⬝ᵥ w := by
  simp_rw [lift_apply]
  rw [sum_over_pop pop M hM (fun a => w a / sqrtPopSize M a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [← size_sq M a]
  field_simp [(size_pos M hMpos a).ne']

-- Summing a lifted vector pairs its population coordinates with the size vector u.
private lemma center_lift (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) (N : ℕ) (w : Fin K → ℝ) :
    sampleCenter N *ᵥ liftPop pop M w = liftPop pop M (popCenter M N *ᵥ w) := by
  ext j
  rw [sampleCenter_apply, sum_lift pop M hM hMpos, lift_apply, lift_apply, popCenter_apply]
  field_simp [(size_pos M hMpos (pop j)).ne']

private lemma uncentered_lift (B : Matrix (Fin K) (Fin K) ℝ)
    (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) (w : Fin K → ℝ) :
    uncenteredForm pop B *ᵥ liftPop pop M w = liftPop pop M
      ((diagonal (fun a => 1 - driftCoeff B a) + 2 • (sizeDiag M * B * sizeDiag M)) *ᵥ w) := by
  ext j
  simp only [uncenteredForm, two_nsmul, add_mulVec, Pi.add_apply, mulVec_diagonal, lift_apply,
    ← mulVec_mulVec, sizeDiag]
  change _ + ((∑ i, B (pop j) (pop i) * liftPop pop M w i) +
    (∑ i, B (pop j) (pop i) * liftPop pop M w i)) = _
  simp_rw [lift_apply]
  rw [sum_over_pop pop M hM (fun a => B (pop j) a * (w a / sqrtPopSize M a))]
  have he : ∑ a, (M a : ℝ) * (B (pop j) a * (w a / sqrtPopSize M a)) =
      (B *ᵥ (diagonal (sqrtPopSize M) *ᵥ w)) (pop j) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [mulVec_diagonal, ← size_sq M a]
    field_simp [(size_pos M hMpos a).ne']
  simp only [he]
  field_simp [(size_pos M hMpos (pop j)).ne']

private lemma closed_lift (B : Matrix (Fin K) (Fin K) ℝ)
    (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) (N : ℕ) (w : Fin K → ℝ) :
    closedForm pop B N *ᵥ liftPop pop M w = liftPop pop M (structMat B M N *ᵥ w) := by
  simp only [closedForm, structMat, ← mulVec_mulVec, center_lift pop M hM hMpos,
    uncentered_lift pop M B hM hMpos]

end Centering

section Contrasts

variable {K : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (pop : J → Fin K)
  (B : Matrix (Fin K) (Fin K) ℝ)

private lemma center_one [Nonempty J] : (sampleCenter (J := J) (Fintype.card J)) *ᵥ 1 = 0 := by
  ext j
  simp [sampleCenter_apply, Nat.ne_of_gt (Fintype.card_pos (α := J))]

private lemma within_contrast (N : ℕ) (a : Fin K) (v : J → ℝ)
    (hs : ∀ j, pop j ≠ a → v j = 0) (hz : (∑ j, v j) = 0) :
    closedForm pop B N *ᵥ v = (1 - driftCoeff B a) • v := by
  have hc : sampleCenter N *ᵥ v = v := by ext j; simp [sampleCenter_apply, hz]
  have hB (i : J) : (∑ j, B (pop i) (pop j) * v j) = 0 := by
    calc
      _ = ∑ j, B (pop i) a * v j := Finset.sum_congr rfl fun j _ => by
        by_cases h : pop j = a <;> simp [h, hs]
      _ = 0 := by rw [← Finset.mul_sum, hz, mul_zero]
  have hu : uncenteredForm pop B *ᵥ v = (1 - driftCoeff B a) • v := by
    ext i
    simp only [uncenteredForm, two_nsmul, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul]
    change _ + ((∑ j, B (pop i) (pop j) * v j) + (∑ j, B (pop i) (pop j) * v j)) = _
    rw [hB, add_zero, add_zero]
    by_cases h : pop i = a <;> simp [h, hs]
  rw [closedForm, ← mulVec_mulVec, ← mulVec_mulVec, hc, hu, mulVec_smul, hc]

-- In each population subtract one fixed sample from every other sample. Evaluation
-- at those other samples recovers the coefficients of a linear combination.
private lemma contrast_family (M : Fin K → ℕ)
    (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) (a : Fin K) (N : ℕ) :
    ∃ w : Fin (M a - 1) → (J → ℝ), LinearIndependent ℝ w ∧
      ∀ i, closedForm pop B N *ᵥ w i = (1 - driftCoeff B a) • w i := by
  classical
  let s := Finset.univ.filter (fun j => pop j = a)
  have hc : Fintype.card s = M a - 1 + 1 := by
    rw [Fintype.card_coe, hM]
    exact (Nat.sub_add_cancel (hMpos a)).symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f (i : Fin (M a - 1 + 1)) : J := (e i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hf i : pop (f i) = a := (Finset.mem_filter.mp (e i).property).2
  let w (i : Fin (M a - 1)) (j : J) : ℝ :=
    (if f i.succ = j then 1 else 0) - (if f 0 = j then 1 else 0)
  refine ⟨w, Fintype.linearIndependent_iff.mpr ?_, fun i => within_contrast pop B N a (w i) ?_ ?_⟩
  · intro c h i
    have h' := congrFun h (f i.succ)
    simpa [w, Finset.sum_apply, hinj.eq_iff, (Fin.succ_ne_zero i).symm, mul_ite] using h'
  · intro j hj
    have h₁ : f i.succ ≠ j := fun h => hj (h ▸ hf i.succ)
    have h₀ : f 0 ≠ j := fun h => hj (h ▸ hf 0)
    simp [w, h₁, h₀]
  · simp [w, Finset.sum_sub_distrib]

end Contrasts

section Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Off the diagonal the two conditional means multiply; on the diagonal use the
-- second moment of a single binomial count.
private lemma diploid_mean_cross {J : Type*} [Fintype J] [DecidableEq J]
    (q : J → unitInterval) (i j : J) :
    let ν := Measure.pi (fun k => binomial 2 (q k))
    (∫ y, (y i : ℝ) ∂ν) = 2 * q i ∧
    (∫ y, (y i : ℝ) * y j ∂ν) =
      if i = j then 2 * q i + 2 * (q i : ℝ) * q i else 4 * q i * q j := by
  classical
  let ν := Measure.pi (fun k => binomial 2 (q k))
  have hl (k : J) : HasLaw (fun y : J → ℕ => (y k : ℝ))
      ((binomial 2 (q k)).map Nat.cast) ν :=
    (hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (by fun_prop)).comp
      (measurePreserving_eval (fun k => binomial 2 (q k)) k).hasLaw
  have hm (k : J) := integral_of_hasLaw_binomial (hl k)
  refine ⟨by simpa [mul_comm] using hm i, ?_⟩
  split_ifs with h
  · subst j
    have h := integral_sq_of_hasLaw_binomial (hl i)
    simp only [Pi.pow_apply, Nat.cast_ofNat, sq] at h
    linarith
  · have hi := (iIndepFun_pi (μ := fun k => binomial 2 (q k))
        (X := fun _ => (Nat.cast : ℕ → ℝ)) (fun _ => by fun_prop)).indepFun h
    rw [IndepFun.integral_fun_mul_eq_mul_integral (X := fun y : J → ℕ => (y i : ℝ))
      (Y := fun y : J → ℕ => (y j : ℝ)) hi (hl i).aemeasurable.aestronglyMeasurable
        (hl j).aemeasurable.aestronglyMeasurable, hm i, hm j]
    push_cast
    ring

end Probability

section Counts

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {K : ℕ} {J Ω : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → (Fin K → ℝ)} {C : Ω → J → ℕ}
  {κ : Kernel (Fin K → ℝ) (J → ℕ)}

private lemma count_moments (pop : J → Fin K) (hp : Measurable p)
    (hr : ∀ ω a, p ω a ∈ Set.Icc 0 1)
    (hk : ∀ x : Fin K → ℝ, ∀ hx : ∀ a, x a ∈ Set.Icc 0 1,
      κ x = Measure.pi (fun j => binomial 2 ⟨x (pop j), hx (pop j)⟩))
    (hj : HasLaw (fun ω => (p ω, C ω)) ((μ.map p).compProd κ) μ) :
    (∀ i, MemLp (fun ω => (C ω i : ℝ)) 2 μ) ∧
    (∀ i, (∫ ω, (C ω i : ℝ) ∂μ) = ∫ ω, 2 * p ω (pop i) ∂μ) ∧
    (∀ i j, (∫ ω, (C ω i : ℝ) * C ω j ∂μ) = ∫ ω, if i = j then
      2 * p ω (pop i) + 2 * p ω (pop i) * p ω (pop i) else 4 * p ω (pop i) * p ω (pop j) ∂μ) := by
  let ν := (μ.map p).compProd κ
  have : IsProbabilityMeasure ν := hj.isProbabilityMeasure_iff.mp inferInstance
  -- No global finiteness of the kernel was assumed. A non-s-finite kernel has
  -- zero composition-product, whereas the joint law here is a probability.
  have : IsSFiniteKernel κ := by
    by_contra hn
    exact (IsProbabilityMeasure.ne_zero ν) (Measure.compProd_of_not_isSFiniteKernel _ _ hn)
  have hr' : ∀ᵐ x ∂μ.map p, ∀ a, x a ∈ Set.Icc 0 1 :=
    ae_all_iff.2 fun a =>
      (ae_map_iff hp.aemeasurable ((measurable_pi_apply a) measurableSet_Icc)).2
        (ae_of_all _ fun ω => hr ω a)
  let Y (i : J) (z : (Fin K → ℝ) × (J → ℕ)) : ℝ := z.2 i
  have hY (i : J) : MemLp (Y i) 2 ν := by
    apply memLp_of_bounded (a := 0) (b := 2) _ (by dsimp [Y]; fun_prop)
    apply Measure.ae_compProd_of_ae_ae (by dsimp [Y]; measurability)
    filter_upwards [hr'] with x hx
    rw [hk x hx]
    filter_upwards [ae_le_of_hasLaw_binomial ((measurePreserving_eval
      (fun j => binomial 2 ⟨x (pop j), hx (pop j)⟩) i).hasLaw)] with y hy
    change (y i : ℝ) ∈ Set.Icc 0 2
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hy⟩
  have trans (f : (Fin K → ℝ) × (J → ℕ) → ℝ) (g : (Fin K → ℝ) → ℝ)
      (hi : Integrable f ν) (hg : Measurable g)
      (he : ∀ x, (∀ a, x a ∈ Set.Icc 0 1) → (∫ y, f (x, y) ∂κ x) = g x) :
      (∫ ω, f (p ω, C ω) ∂μ) = ∫ ω, g (p ω) ∂μ := by
    calc
      _ = ∫ z, f z ∂ν := hj.integral_comp hi.aestronglyMeasurable
      _ = ∫ x, ∫ y, f (x, y) ∂κ x ∂μ.map p := Measure.integral_compProd hi
      _ = ∫ x, g x ∂μ.map p := integral_congr_ae (hr'.mono he)
      _ = _ := integral_map hp.aemeasurable hg.aestronglyMeasurable
  refine ⟨fun i => hj.memLp_comp (hY i), fun i => ?_, fun i j => ?_⟩
  · apply trans (Y i) (fun x => 2 * x (pop i)) ((hY i).integrable (by norm_num)) (by fun_prop)
    intro x hx
    rw [hk x hx]
    exact (diploid_mean_cross (fun j => ⟨x (pop j), hx (pop j)⟩) i i).1
  · apply trans (Y i * Y j) (fun x => if i = j then
        2 * x (pop i) + 2 * x (pop i) * x (pop i) else 4 * x (pop i) * x (pop j))
        ((hY i).integrable_mul (hY j)) (by split_ifs <;> fun_prop)
    intro x hx
    rw [hk x hx]
    exact (diploid_mean_cross (fun j => ⟨x (pop j), hx (pop j)⟩) i j).2

end Counts

section Covariance

open MeasureTheory ProbabilityTheory

variable {K : ℕ} {J Ω : Type*} [DecidableEq J] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → (Fin K → ℝ)} {C : Ω → J → ℕ}

private lemma raw_covariance (pop : J → Fin K) {P : ℝ} (hP : P ∈ Set.Ioo 0 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hp : Measurable p) (hr : ∀ ω a, p ω a ∈ Set.Icc 0 1)
    (hm : ∀ a, ∫ ω, p ω a ∂μ = P)
    (hb : ∀ a b, covariance (fun ω => p ω a) (fun ω => p ω b) μ = P * (1 - P) * B a b)
    (hc : ∀ i, MemLp (fun ω => (C ω i : ℝ)) 2 μ)
    (he : ∀ i, (∫ ω, (C ω i : ℝ) ∂μ) = ∫ ω, 2 * p ω (pop i) ∂μ)
    (hxy : ∀ i j, (∫ ω, (C ω i : ℝ) * C ω j ∂μ) = ∫ ω, if i = j then
      2 * p ω (pop i) + 2 * p ω (pop i) * p ω (pop i) else 4 * p ω (pop i) * p ω (pop j) ∂μ) :
    (∀ a, driftCoeff B a ∈ Set.Icc 0 1) ∧ ∀ i j,
      covariance (fun ω => (C ω i : ℝ)) (fun ω => (C ω j : ℝ)) μ =
        (2 * P * (1 - P)) * uncenteredForm pop B i j := by
  have hpm (a : Fin K) : Measurable (fun ω => p ω a) := (measurable_pi_apply a).comp hp
  have hpr (a : Fin K) := ae_of_all μ fun ω => hr ω a
  have hl a := memLp_of_bounded (hpr a) (hpm a).aestronglyMeasurable 2
  have cross (a b : Fin K) : (∫ ω, p ω a * p ω b ∂μ) = P * (1 - P) * B a b + P * P := by
    have e := hb a b
    rw [covariance_eq_sub (hl a) (hl b), hm, hm] at e
    exact eq_add_of_sub_eq e
  constructor
  · intro a
    have h := hb a a
    rw [covariance_self (hpm a).aemeasurable] at h
    have lo := variance_nonneg (fun ω => p ω a) μ
    have hi := variance_le_sub_mul_sub (hpr a) (hpm a).aemeasurable
    rw [hm, sub_zero] at hi
    have hd : 0 < P * (1 - P) := mul_pos hP.1 (sub_pos.mpr hP.2)
    rw [h] at lo hi
    exact ⟨nonneg_of_mul_nonneg_right lo hd, (mul_le_mul_iff_right₀ hd).mp
      (by simpa [mul_comm P, driftCoeff] using hi)⟩
  · intro i j
    rw [covariance_eq_sub (hc i) (hc j)]
    change (∫ ω, (C ω i : ℝ) * C ω j ∂μ) - _ * _ = _
    rw [he, he, integral_const_mul, integral_const_mul, hm, hm, hxy]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, uncenteredForm, Matrix.add_apply, diagonal_apply_eq,
        two_nsmul, of_apply, driftCoeff]
      simp_rw [mul_assoc (2 : ℝ)]
      rw [integral_add ((hl (pop i)).integrable (by norm_num) |>.const_mul 2)
        (show Integrable (fun ω => 2 * (p ω (pop i) * p ω (pop i))) μ from
          ((hl (pop i)).integrable_mul (hl (pop i))).const_mul 2),
        integral_const_mul, integral_const_mul, hm, cross]
      ring
    · simp only [hij, ite_false, uncenteredForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
        two_nsmul, of_apply, zero_add]
      simp_rw [mul_assoc (4 : ℝ)]
      rw [integral_const_mul, cross]
      ring

end Covariance

section Scaled

open MeasureTheory ProbabilityTheory

-- Covariance is bilinear in the rows of the sample centering matrix H. Its
-- symmetry makes the right factor H rather than a separate transpose.
private lemma scaled_closed {K : ℕ} {J Ω : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Ω → J → ℕ)
    (pop : J → Fin K) (B : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP : P ∈ Set.Ioo 0 1)
    (hc : ∀ i, MemLp (fun ω => (C ω i : ℝ)) 2 μ)
    (hraw : ∀ i j, covariance (fun ω => (C ω i : ℝ)) (fun ω => (C ω j : ℝ)) μ =
      (2 * P * (1 - P)) * uncenteredForm pop B i j) :
    scaledCov C μ P = closedForm pop B (Fintype.card J) := by
  let H := sampleCenter (J := J) (Fintype.card J)
  let A := uncenteredForm pop B
  let d := 2 * P * (1 - P)
  have hd : d ≠ 0 := (mul_pos (mul_pos (by norm_num) hP.1) (sub_pos.mpr hP.2)).ne'
  have hsym (i j : J) : H i j = H j i := by
    simp [H, sampleCenter, Matrix.one_apply, eq_comm]
  have hcenter (i : J) : centeredCount C i = fun ω => ∑ j, H i j * (C ω j : ℝ) := by
    funext ω
    exact (sampleCenter_apply (Fintype.card J) (fun j => (C ω j : ℝ)) i).symm
  have hcov : centeredCov C μ = d • (H * (A * H)) := by
    ext i j
    change covariance (centeredCount C i) (centeredCount C j) μ = _
    rw [hcenter, hcenter, covariance_fun_sum_fun_sum
      (fun a => (hc a).const_mul (H i a)) (fun b => (hc b).const_mul (H j b))]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hraw, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym j b]
    change _ = d * (H i a * (A a b * H b j))
    dsimp only [A, d]
    ring
  change d⁻¹ • centeredCov C μ = H * A * H
  rw [hcov, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.mul_assoc]

end Scaled

section Spectral

open WithLp
open scoped InnerProductSpace

variable {K : ℕ} (M : Fin K → ℕ) (B : Matrix (Fin K) (Fin K) ℝ)

private lemma center_symm (N : ℕ) : (popCenter M N).IsHermitian := by
  ext i j
  simp [popCenter, Matrix.one_apply, eq_comm, mul_comm]

private lemma structure_symm (hB : B.IsHermitian) (N : ℕ) : (structMat B M N).IsHermitian := by
  have hd : (sizeDiag M).IsHermitian := isHermitian_diagonal _
  have hdb := isHermitian_conjTranspose_mul_mul (sizeDiag M) hB
  rw [hd.eq] at hdb
  have he : (diagonal (fun a => 1 - driftCoeff B a)).IsHermitian :=
    isHermitian_diagonal _
  simpa only [structMat, two_nsmul, (center_symm M N).eq] using
    isHermitian_conjTranspose_mul_mul (popCenter M N) (he.add (hdb.add hdb))

private lemma center_kills_size (hK : 1 ≤ K) (hMpos : ∀ a, 1 ≤ M a) :
    popCenter M (∑ a, M a) *ᵥ sqrtPopSize M = 0 := by
  have hN : 0 < ∑ a, M a := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨0, hK⟩, by simp, hMpos _⟩
  have hu : sqrtPopSize M ⬝ᵥ sqrtPopSize M = (∑ a, M a : ℕ) := by
    simp only [dotProduct, ← sq, size_sq, Nat.cast_sum]
  ext a
  rw [popCenter_apply, hu, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  simp

private lemma population_spectrum {J : Type*} [Fintype J] [DecidableEq J] (pop : J → Fin K)
    (hK : 1 ≤ K) (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a) (hB : B.IsHermitian) :
    ∃ v : Fin (K - 1) → (J → ℝ), ∃ lam : Fin (K - 1) → ℝ,
      LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) =
        popSpace pop M ⊓ LinearMap.ker (∑ j, LinearMap.proj j) ∧
      (∀ i, closedForm pop B (Fintype.card J) *ᵥ v i = lam i • v i) ∧
      ∀ i, ∃ w : Fin K → ℝ, sqrtPopSize M ⬝ᵥ w = 0 ∧
        structMat B M (Fintype.card J) *ᵥ w = lam i • w ∧ v i = liftPop pop M w := by
  let S := structMat B M (Fintype.card J)
  let u := toLp 2 (sqrtPopSize M)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin K)) := (ℝ ∙ u)ᗮ
  have hV (x : EuclideanSpace ℝ (Fin K)) : x ∈ V ↔ sqrtPopSize M ⬝ᵥ ofLp x = 0 := by
    simp [V, u, Submodule.mem_orthogonal_singleton_iff_inner_left,
      EuclideanSpace.inner_eq_star_dotProduct]
  have hu : u ≠ 0 := by
    intro h
    exact (size_pos M hMpos ⟨0, hK⟩).ne'
      (congrArg (fun x : EuclideanSpace ℝ (Fin K) => x ⟨0, hK⟩) h)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hK]⟩
  have hn : Module.finrank ℝ V = K - 1 := Submodule.finrank_orthogonal_span_singleton hu
  have hS := structure_symm M B hB (Fintype.card J)
  have hSu : S *ᵥ sqrtPopSize M = 0 := by
    simp only [S, structMat, ← mulVec_mulVec, card_total pop M hM, center_kills_size M hK hMpos,
      mulVec_zero]
  have hSt : Sᵀ = S := hS.isSymm.eq
  have hinv (x : EuclideanSpace ℝ (Fin K)) (_ : x ∈ V) : S.toEuclideanLin x ∈ V := by
    rw [hV]
    change sqrtPopSize M ⬝ᵥ S *ᵥ ofLp x = 0
    conv_lhs => rw [← hSt, dotProduct_transpose_mulVec, hSu, dotProduct_zero]
  -- Diagonalize the restriction itself, so a repeated zero eigenvalue cannot
  -- mix the discarded size direction with the desired contrast basis.
  have hs := (isSymmetric_toEuclideanLin_iff.mpr hS).restrict_invariant hinv
  let b := (hs.eigenvectorBasis hn).toBasis
  let L : V →ₗ[ℝ] (J → ℝ) := (liftMap pop M).comp
    ((WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).toLinearMap.comp V.subtype)
  have hL : Function.Injective L := (lift_inj pop M (pop_surj pop M hM hMpos) hMpos).comp
    ((WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).injective.comp Subtype.val_injective)
  have he i : S *ᵥ ofLp (b i).val = hs.eigenvalues hn i • ofLp (b i).val :=
    congrArg (fun z : V => ofLp z.val) (hs.apply_eigenvectorBasis hn i)
  refine ⟨L ∘ b, hs.eigenvalues hn, b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL),
    ?_, ?_, fun i => ⟨_, (hV _).mp (b i).property, he i, rfl⟩⟩
  · rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(lift_range pop M) ▸ ⟨_, rfl⟩, ?_⟩
      change (∑ j : J, LinearMap.proj j) (L w) = (0 : ℝ)
      simpa [LinearMap.sum_apply, L, liftMap, sum_lift pop M hM hMpos] using (hV _).mp w.property
    · rintro ⟨hv, hz⟩
      rw [← lift_range] at hv
      obtain ⟨w, rfl⟩ := hv
      refine ⟨⟨toLp 2 w, (hV _).mpr ?_⟩, rfl⟩
      change (∑ j : J, LinearMap.proj j) (liftPop pop M w) = (0 : ℝ) at hz
      simpa [LinearMap.sum_apply, sum_lift pop M hM hMpos] using hz
  · intro i
    change closedForm pop B _ *ᵥ liftPop pop M (ofLp (b i).val) = _
    rw [closed_lift pop M B hM hMpos]
    change liftPop pop M (S *ᵥ ofLp (b i).val) = _
    rw [he i]
    exact (liftMap pop M).map_smul _ _

end Spectral

section LowerBound

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {K : ℕ} {B : Matrix (Fin K) (Fin K) ℝ}

private lemma eigen_set_eq : {t : ℝ | ∃ w : Fin K → ℝ, w ≠ 0 ∧ B *ᵥ w = t • w} =
    spectrum ℝ B := by
  ext t
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨w, hw, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := w) ⟨Module.End.mem_eigenspace_iff.mpr he, hw⟩
  · intro he
    obtain ⟨w, hw, hn⟩ := he.exists_hasEigenvector
    exact ⟨w, hn, Module.End.mem_eigenspace_iff.mp hw⟩

private lemma least_bound [Nonempty (Fin K)] (hB : B.PosDef) :
    0 < leastEigenvalue B ∧ ∀ z : Fin K → ℝ,
      leastEigenvalue B * (z ⬝ᵥ z) ≤ z ⬝ᵥ B *ᵥ z := by
  obtain ⟨i, hi⟩ := Finite.exists_min hB.1.eigenvalues
  have hset : IsLeast (spectrum ℝ B) (hB.1.eigenvalues i) := by
    rw [hB.1.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨i, rfl⟩, fun _ ⟨j, hj⟩ => hj ▸ hi j⟩
  have hmin : leastEigenvalue B = hB.1.eigenvalues i := by
    rw [leastEigenvalue, eigen_set_eq, hset.csInf_eq]
  refine ⟨hmin ▸ hB.eigenvalues_pos i, fun z => ?_⟩
  have hle : algebraMap ℝ _ (leastEigenvalue B) ≤ B :=
    (algebraMap_le_iff_le_spectrum hB.1.isSelfAdjoint).mpr (hmin ▸ hset.2)
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg z
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec,
    star_trivial, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

private lemma dot_move {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian)
    (x y : Fin K → ℝ) : x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  calc
    _ = x ⬝ᵥ Aᵀ *ᵥ y := congrArg (fun D : Matrix _ _ ℝ => x ⬝ᵥ D *ᵥ y) hA.isSymm.eq.symm
    _ = _ := (dotProduct_transpose_mulVec A x y).trans (dotProduct_comm _ _)

private lemma structure_bound [Nonempty (Fin K)] (hB : B.PosDef)
    (ht : ∀ a, driftCoeff B a ≤ 1) (M : Fin K → ℕ) (N : ℕ) {lam : ℝ} {w : Fin K → ℝ}
    (ho : sqrtPopSize M ⬝ᵥ w = 0) (hw : w ≠ 0) (he : structMat B M N *ᵥ w = lam • w) :
    2 * leastEigenvalue B * minPopSize M ≤ lam := by
  let E := diagonal (fun a => 1 - driftCoeff B a)
  let z := sizeDiag M *ᵥ w
  have hc : popCenter M N *ᵥ w = w := by ext a; simp [popCenter_apply, ho]
  have hz : minPopSize M * (w ⬝ᵥ w) ≤ z ⬝ᵥ z := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have hm : minPopSize M ≤ (M a : ℝ) :=
      csInf_le (Set.finite_range (fun a => (M a : ℝ))).bddBelow ⟨a, rfl⟩
    have heq : z a * z a = (M a : ℝ) * (w a * w a) := by
      change ((diagonal _ *ᵥ w) a) * ((diagonal _ *ᵥ w) a) = _
      simp only [mulVec_diagonal, ← size_sq M a]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hm (mul_self_nonneg _)
  have hE : 0 ≤ w ⬝ᵥ E *ᵥ w := by
    have hp : E.PosSemidef := posSemidef_diagonal_iff.mpr fun a => sub_nonneg.mpr (ht a)
    simpa using hp.dotProduct_mulVec_nonneg w
  have hd : (sizeDiag M).IsHermitian := isHermitian_diagonal _
  -- On the orthogonal complement, centering fixes w and the quadratic form
  -- splits into nonnegative sampling noise and twice the drift energy of Dw.
  have hq : w ⬝ᵥ E *ᵥ w + (z ⬝ᵥ B *ᵥ z + z ⬝ᵥ B *ᵥ z) = lam * (w ⬝ᵥ w) := by
    have h := congrArg (fun x => w ⬝ᵥ x) he
    simpa only [structMat, ← mulVec_mulVec, hc, dot_move (center_symm M N), two_nsmul,
      add_mulVec, dotProduct_add, dot_move hd, dotProduct_smul, smul_eq_mul, E, z] using h
  have hleast := least_bound hB
  have hpos : 0 < w ⬝ᵥ w := by simpa using (dotProduct_star_self_pos_iff.mpr hw)
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith [hleast.2 z, mul_le_mul_of_nonneg_left hz hleast.1.le,
    mul_assoc (leastEigenvalue B) (minPopSize M) (w ⬝ᵥ w)]

private lemma divergent_structure [Nonempty (Fin K)] (hB : B.PosDef)
    (ht : ∀ a, driftCoeff B a ≤ 1) (Ms : ℕ → Fin K → ℕ)
    (hdiv : ∀ a, Filter.Tendsto (fun n => (Ms n a : ℝ)) Filter.atTop Filter.atTop)
    (lam : ℕ → ℝ) (w : ℕ → Fin K → ℝ) (ho : ∀ n, sqrtPopSize (Ms n) ⬝ᵥ w n = 0)
    (hw : ∀ n, w n ≠ 0) (he : ∀ n, structMat B (Ms n) (∑ a, Ms n a) *ᵥ w n = lam n • w n) :
    Filter.Tendsto lam Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro r
  have hc : 0 < 2 * leastEigenvalue B := mul_pos (by norm_num) (least_bound hB).1
  have hall := Filter.eventually_all.mpr fun a =>
    Filter.tendsto_atTop.mp (hdiv a) (r / (2 * leastEigenvalue B))
  filter_upwards [hall] with n hn
  apply le_trans _ (structure_bound hB ht _ _ (ho n) (hw n) (he n))
  rw [← div_le_iff₀' hc]
  exact le_csInf (Set.range_nonempty _) (fun _ ⟨a, ha⟩ => ha ▸ hn a)

end LowerBound

/-- **Eigenstructure of the K-population genotype covariance matrix**
(Patterson, Price and Reich 2006, Theorem 3). Diploid samples `J` are
partitioned into `K ≥ 1` populations by `pop`, with population sizes
`M(k) ≥ 1`. The ancestral allele frequency is `P ∈ (0, 1)` and the random
population frequencies `p` satisfy `E[p_k] = P` and
`Cov(p_a, p_b) = P(1-P)B_{ab}` for a fixed symmetric positive semidefinite
`B`. Given `p`, the allele counts `C_j` are independent with
`C_j ~ Binomial(2, p_{k(j)})`, stated through the product kernel `κ` and the
joint law `(μ.map p).compProd κ`. With `C*` the sample-centred counts,
`V*` their covariance matrix and `R* = V*/(2P(1-P))`, and with `S`, `F`,
`u`, `f^[k]` as defined above: the total is `M = ∑_k M(k)`; each
`τ_k = B_{kk}` lies in `[0, 1]`; the `f^[k]` are orthonormal and span exactly
the population-constant vectors `F`; `R*` equals the closed form `HAH`, hence
does not depend on `P`; `R* 1 = 0`; every nonzero population-`k` contrast is
an eigenvector with eigenvalue `1 - τ_k`, giving `M(k) - 1` such eigenvalues;
`F` is invariant with restriction `S` in the basis `f^[k]`, so `R*` has
`K - 1` eigenvectors spanning `F ∩ 1^⊥` with the eigenvalues of `S` on `u^⊥`;
when `B` is positive definite each of those eigenvalues is at least
`2 λ_min(B) min_k M(k)`; and for fixed positive-definite `B`, along any
sequence of positive population-size families with every `Mₙ(k) → ∞`, the
eigenvalues of `S` on `u^⊥` tend to `+∞` (the bound is derived from the
source's Eq. (33) for `S`).

The ancestral frequency `P` is a fixed parameter, so conditioning on `P` is
absorbed into the model. Measurability of `p` and the joint law are supplied
as the source's standard conditions. The divergence is stated as a separate
limit clause over sequences of population-size families.

Source: N. Patterson, A. L. Price and D. Reich, "Population structure and
eigenanalysis", PLOS Genetics 2 (2006), e190,
https://doi.org/10.1371/journal.pgen.0020190 (Theorem 3 and its proof). -/
public theorem covariance_eigenstructure
    (K : ℕ) (hK : 1 ≤ K)
    (J : Type*) [Fintype J] [DecidableEq J]
    (pop : J → Fin K) (M : Fin K → ℕ)
    (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a)
    (P : ℝ) (hP : P ∈ Set.Ioo 0 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (p : Ω → (Fin K → ℝ)) (hp_meas : Measurable p)
    (hp_range : ∀ ω a, p ω a ∈ Set.Icc 0 1)
    (hp_mean : ∀ a, ∫ ω, p ω a ∂μ = P)
    (hp_cov : ∀ a b, ProbabilityTheory.covariance (fun ω => p ω a)
      (fun ω => p ω b) μ = P * (1 - P) * B a b)
    (C : Ω → (J → ℕ))
    (κ : ProbabilityTheory.Kernel (Fin K → ℝ) (J → ℕ))
    (hκ : ∀ x : Fin K → ℝ, ∀ hx : ∀ a, x a ∈ Set.Icc 0 1,
      κ x = MeasureTheory.Measure.pi
        (fun j => ProbabilityTheory.binomial 2 ⟨x (pop j), hx (pop j)⟩))
    (hjoint : ProbabilityTheory.HasLaw (fun ω => (p ω, C ω))
      ((μ.map p).compProd κ) μ) :
    (Fintype.card J = ∑ a, M a) ∧
    (∀ a, driftCoeff B a ∈ Set.Icc 0 1) ∧
    (∀ a b, popBasis pop M a ⬝ᵥ popBasis pop M b =
      (if a = b then 1 else 0)) ∧
    (∀ v, v ∈ popSpace pop M ↔
      ∀ j₁ j₂, pop j₁ = pop j₂ → v j₁ = v j₂) ∧
    (scaledCov C μ P = closedForm pop B (Fintype.card J)) ∧
    (scaledCov C μ P *ᵥ 1 = 0) ∧
    (∀ a v, v ≠ 0 → (∀ j, pop j ≠ a → v j = 0) → (∑ j, v j) = 0 →
      scaledCov C μ P *ᵥ v = (1 - driftCoeff B a) • v) ∧
    (∀ a, ∃ w : Fin (M a - 1) → (J → ℝ), LinearIndependent ℝ w ∧
      ∀ i, scaledCov C μ P *ᵥ (w i) = (1 - driftCoeff B a) • w i) ∧
    (∀ v, v ∈ popSpace pop M → scaledCov C μ P *ᵥ v ∈ popSpace pop M) ∧
    (∀ w : Fin K → ℝ, scaledCov C μ P *ᵥ (liftPop pop M w) =
      liftPop pop M (structMat B M (Fintype.card J) *ᵥ w)) ∧
    (∀ lam : ℝ, ∀ w : Fin K → ℝ, sqrtPopSize M ⬝ᵥ w = 0 →
      structMat B M (Fintype.card J) *ᵥ w = lam • w →
      scaledCov C μ P *ᵥ (liftPop pop M w) = lam • (liftPop pop M w)) ∧
    (∃ v : Fin (K - 1) → (J → ℝ), ∃ lam : Fin (K - 1) → ℝ,
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) =
        popSpace pop M ⊓ LinearMap.ker (∑ j, LinearMap.proj j) ∧
      (∀ i, scaledCov C μ P *ᵥ (v i) = lam i • v i) ∧
      ∀ i, ∃ w : Fin K → ℝ, sqrtPopSize M ⬝ᵥ w = 0 ∧
        structMat B M (Fintype.card J) *ᵥ w = lam i • w ∧
        v i = liftPop pop M w) ∧
    (B.PosDef → ∀ lam : ℝ, ∀ w : Fin K → ℝ, sqrtPopSize M ⬝ᵥ w = 0 → w ≠ 0 →
      structMat B M (Fintype.card J) *ᵥ w = lam • w →
      2 * leastEigenvalue B * minPopSize M ≤ lam) ∧
    (B.PosDef →
      ∀ Ms : ℕ → (Fin K → ℕ),
        (∀ n a, 1 ≤ Ms n a) →
        (∀ a, Filter.Tendsto (fun n => (Ms n a : ℝ)) Filter.atTop
          Filter.atTop) →
        ∀ lam : ℕ → ℝ, ∀ w : ℕ → (Fin K → ℝ),
          (∀ n, sqrtPopSize (Ms n) ⬝ᵥ w n = 0) →
          (∀ n, w n ≠ 0) →
          (∀ n, structMat B (Ms n) (∑ a, Ms n a) *ᵥ w n = lam n • w n) →
          Filter.Tendsto lam Filter.atTop Filter.atTop) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsurj := pop_surj pop M hM hMpos
  have : Nonempty J := ⟨(hsurj ⟨0, hK⟩).choose⟩
  obtain ⟨hc, hmean, hcross⟩ := count_moments pop hp_meas hp_range hκ hjoint
  obtain ⟨ht, hraw⟩ := raw_covariance pop hP B hp_meas hp_range hp_mean hp_cov hc hmean hcross
  rw [scaled_closed μ C pop B hP hc hraw]
  refine ⟨card_total pop M hM, ht, basis_dot pop M hM hMpos,
    population_constant pop M hsurj hMpos, rfl, ?_, fun a v _ => within_contrast pop B _ a v,
    fun a => contrast_family pop B M hM hMpos a _, ?_, closed_lift pop M B hM hMpos _, ?_,
    population_spectrum M B pop hK hM hMpos hB.1, ?_, ?_⟩
  · simp only [closedForm, ← mulVec_mulVec, center_one, mulVec_zero]
  · intro v hv
    rw [← lift_range] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    exact ⟨_, (closed_lift pop M B hM hMpos _ w).symm⟩
  · intro lam w _ he
    rw [closed_lift pop M B hM hMpos, he]
    exact (liftMap pop M).map_smul _ _
  · intro hpd lam w ho hw he
    exact structure_bound hpd (fun a => (ht a).2) M _ ho hw he
  · intro hpd Ms _ hdiv lam w ho hw he
    exact divergent_structure hpd (fun a => (ht a).2) Ms hdiv lam w ho hw he

end WantedExt.Biology.GenotypeCovarianceEigenstructureWanted
