/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.HighDimensional.LassoBasicInequality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.Convex.FinsetSum
import MathlibExt.LinearAlgebra.Matrix.StrictConvexQuadratic
import MathlibExt.Probability.Statistics.LinearModel.FittedProjection

/-! # Sparse group-lasso cross-tissue expression imputation

For a gene with $M$ cis-SNPs and $P$ tissues, tissue $i$ has $N_i > 0$ samples, an
$N_i \times M$ genotype matrix $X_i$ and an expression vector $Y_i \in \mathbb R^{N_i}$. For an
$M \times P$ effect matrix $B$, with columns $B_{\cdot i}$ and rows $B_{j \cdot}$, and tuning
parameters $\lambda_1, \lambda_2 \ge 0$, the sparse group-lasso criterion is
$F(B) = L(B) + \lambda_1 \sum_i \|B_{\cdot i}\|_1 / N_i + \lambda_2 \sum_j \|B_{j \cdot}\|_2$
(`sparseGroupLassoObjective`), where
$L(B) = \sum_i \|Y_i - X_i B_{\cdot i}\|_2^2 / (2 N_i)$ is the least-squares loss
(`leastSquaresLoss`). `sparseGroupLassoExpressionImputation` proves that $F$ is convex and
attains its minimum, that the minimizer is unique when $L$ is strictly convex, and that $L$ is
strictly convex when every $X_i$ has full column rank.

## Implementation notes

* For weights $a, b$ with $a + b = 1$, $a L(B) + b L(B') - L(a B + b B')$ equals
  $a b \sum_i \|X_i (B_{\cdot i} - B'_{\cdot i})\|_2^2 / (2 N_i)$, by the Jensen gap of a
  quadratic form (`MetaMathlibExt.Matrix.quadratic_jensen_gap`) at the residuals. This gives
  the convexity of $L$, and its strict convexity when every $X_i$ is injective. Both penalties
  are sums of norms of linear functions of $B$, hence convex (`convexOn_norm`,
  `ConvexOn.comp_linearMap`, `MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum`).
* When $\lambda_1 > 0$ or $\lambda_2 > 0$, every entry satisfies
  $(\lambda_1 / N_i + \lambda_2) |B_{j i}| \le F(B)$, so $F(B) \ge F(0)$ outside a compact box,
  and the continuous function $F$ attains its minimum (`Continuous.exists_forall_le'`). When
  $\lambda_1 = \lambda_2 = 0$, $F = L$, which a least-squares fit in each tissue minimizes
  (`MathlibExt.Probability.Statistics.LinearModel.least_squares_fitted_projection`).
* A strictly convex $L$ plus the convex penalties is strictly convex, and a strictly convex
  function has at most one minimizer (`StrictConvexOn.eq_of_isMinOn`).
-/

@[expose] public section

namespace WantedExt.Biology.SparseGroupLassoExpressionImputationWanted

open Matrix WithLp MathlibExt.Probability.Statistics.HighDimensional

/-- Least-squares loss summed over the tissues: `∑ i, ‖Y i - X i B·i‖² / (2 * N i)`, the
squared Euclidean residual of tissue `i` divided by twice its sample count `N i`. -/
noncomputable def leastSquaresLoss {M P : ℕ} (N : Fin P → ℕ)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ) (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  ∑ i : Fin P, sqL2norm (Y i - (X i).mulVec (fun j ↦ B j i)) / (2 * (N i : ℝ))

/-- Sparse group-lasso criterion: the least-squares loss plus `lam₁ * ∑ i, ‖B·i‖₁ / N i`
(an ℓ₁ penalty on each tissue's effect column, divided by its sample count) plus
`lam₂ * ∑ j, ‖Bj·‖₂` (a Euclidean penalty on each SNP's effects across the tissues). -/
noncomputable def sparseGroupLassoObjective {M P : ℕ} (N : Fin P → ℕ)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ) (lam₁ lam₂ : ℝ)
    (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  leastSquaresLoss N X Y B +
    lam₁ * (∑ i : Fin P, l1norm (fun j ↦ B j i) / (N i : ℝ)) +
    lam₂ * (∑ j : Fin M, ‖(toLp 2 (B j) : EuclideanSpace ℝ (Fin P))‖)

/-- Expression imputed in tissue `i` from a genotype vector `x` and a SNP-effect matrix `B`:
the dot product `∑ j, x j * B j i` of `x` with the `i`-th column of `B`. -/
noncomputable def imputedExpression {M P : ℕ} (B : Matrix (Fin M) (Fin P) ℝ)
    (x : Fin M → ℝ) (i : Fin P) : ℝ :=
  x ⬝ᵥ (fun j ↦ B j i)

section Helpers

variable {M P : ℕ} {N : Fin P → ℕ} {X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ}
  {Y : (i : Fin P) → Fin (N i) → ℝ}

private lemma l1norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l1norm v := by
  rw [l1norm_eq_sum]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma sqL2norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ sqL2norm v := by
  rw [sqL2norm_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

-- The squared Euclidean norm as the quadratic form of the identity matrix.
private lemma sqL2norm_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    sqL2norm v = v ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
  rw [sqL2norm_eq_sum, one_mulVec]
  simp [dotProduct, sq]

-- The Jensen gap of the least-squares loss, from the Jensen gap of a quadratic form.
private lemma leastSquaresLoss_gap (B B' : Matrix (Fin M) (Fin P) ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    a * leastSquaresLoss N X Y B + b * leastSquaresLoss N X Y B' -
        leastSquaresLoss N X Y (a • B + b • B') =
      a * b * ∑ i, sqL2norm ((X i) *ᵥ (fun j ↦ B j i - B' j i)) / (2 * (N i : ℝ)) := by
  simp only [leastSquaresLoss, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set u := Y i - (X i) *ᵥ (fun j ↦ B j i)
  set w := Y i - (X i) *ᵥ (fun j ↦ B' j i)
  have hcomb : Y i - (X i) *ᵥ (fun j ↦ (a • B + b • B') j i) = a • u + b • w := by
    have hcol : (fun j ↦ (a • B + b • B') j i) = a • (fun j ↦ B j i) + b • (fun j ↦ B' j i) := by
      funext j; simp
    rw [hcol, mulVec_add, mulVec_smul, mulVec_smul]
    ext k
    simp only [u, w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : Y i k = a * Y i k + b * Y i k := by rw [← add_mul, hab, one_mul]
    linarith
  have hdiff : u - w = (X i) *ᵥ (fun j ↦ B' j i - B j i) := by
    have hcol : (fun j ↦ B' j i - B j i) = (fun j ↦ B' j i) - (fun j ↦ B j i) := rfl
    rw [hcol, mulVec_sub]
    simp only [u, w]
    abel
  have hneg : (fun j ↦ B j i - B' j i) = -(fun j ↦ B' j i - B j i) := by
    funext j; simp
  have hsq : sqL2norm ((X i) *ᵥ (fun j ↦ B j i - B' j i)) =
      sqL2norm ((X i) *ᵥ (fun j ↦ B' j i - B j i)) := by
    rw [hneg, mulVec_neg, sqL2norm_eq_sum, sqL2norm_eq_sum]
    simp
  have hgap := MetaMathlibExt.Matrix.quadratic_jensen_gap (1 : Matrix (Fin (N i)) (Fin (N i)) ℝ)
    u w a b hab
  rw [hcomb, hsq, ← hdiff]
  simp only [← sqL2norm_eq_dotProduct] at hgap
  linear_combination (1 / (2 * (N i : ℝ))) * hgap

-- The ℓ₁ penalty of the criterion, without its tuning parameter.
private noncomputable def l1Penalty (N : Fin P → ℕ) (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  ∑ i : Fin P, l1norm (fun j ↦ B j i) / (N i : ℝ)

-- The group penalty of the criterion, without its tuning parameter.
private noncomputable def groupPenalty (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  ∑ j : Fin M, ‖(toLp 2 (B j) : EuclideanSpace ℝ (Fin P))‖

private lemma objective_eq (lam₁ lam₂ : ℝ) (B : Matrix (Fin M) (Fin P) ℝ) :
    sparseGroupLassoObjective N X Y lam₁ lam₂ B =
      leastSquaresLoss N X Y B + lam₁ * l1Penalty N B + lam₂ * groupPenalty B :=
  rfl

private lemma leastSquaresLoss_nonneg (B : Matrix (Fin M) (Fin P) ℝ) :
    0 ≤ leastSquaresLoss N X Y B :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sqL2norm_nonneg _) (by positivity)

private lemma l1Penalty_nonneg (B : Matrix (Fin M) (Fin P) ℝ) : 0 ≤ l1Penalty N B :=
  Finset.sum_nonneg fun _ _ => div_nonneg (l1norm_nonneg _) (Nat.cast_nonneg _)

private lemma groupPenalty_nonneg (B : Matrix (Fin M) (Fin P) ℝ) : 0 ≤ groupPenalty B :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

-- Each entry, divided by its tissue's sample count, is bounded by the ℓ₁ penalty.
private lemma abs_div_le_l1Penalty (B : Matrix (Fin M) (Fin P) ℝ) (j : Fin M) (i : Fin P) :
    |B j i| / (N i : ℝ) ≤ l1Penalty N B := by
  have h1 : |B j i| ≤ l1norm (fun j ↦ B j i) := by
    rw [l1norm_eq_sum]
    exact Finset.single_le_sum (f := fun j' => |B j' i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  calc |B j i| / (N i : ℝ) ≤ l1norm (fun j ↦ B j i) / (N i : ℝ) :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ ≤ l1Penalty N B :=
        Finset.single_le_sum (f := fun i' => l1norm (fun j ↦ B j i') / (N i' : ℝ))
          (fun _ _ => div_nonneg (l1norm_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)

-- Each entry is bounded by the group penalty.
private lemma abs_le_groupPenalty (B : Matrix (Fin M) (Fin P) ℝ) (j : Fin M) (i : Fin P) :
    |B j i| ≤ groupPenalty B := by
  have h1 : |B j i| ≤ ‖(toLp 2 (B j) : EuclideanSpace ℝ (Fin P))‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (toLp 2 (B j) : EuclideanSpace ℝ (Fin P)) i
  exact h1.trans (Finset.single_le_sum (f := fun j' => ‖(toLp 2 (B j') : EuclideanSpace ℝ (Fin P))‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j))

private lemma continuous_objective (lam₁ lam₂ : ℝ) :
    Continuous (sparseGroupLassoObjective N X Y lam₁ lam₂) := by
  unfold sparseGroupLassoObjective leastSquaresLoss
  simp only [sqL2norm_eq_sum, l1norm_eq_sum]
  fun_prop

-- With a positive tuning parameter, the criterion grows away from a compact box.
private lemma exists_isMinOn_of_pos (hN : ∀ i, 0 < N i) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) (hpos : 0 < lam₁ ∨ 0 < lam₂) :
    ∃ Bhat, IsMinOn (sparseGroupLassoObjective N X Y lam₁ lam₂) Set.univ Bhat := by
  set F := sparseGroupLassoObjective N X Y lam₁ lam₂ with hF
  have hκ : ∀ i, 0 < lam₁ / (N i : ℝ) + lam₂ := fun i => by
    rcases hpos with h | h
    · have : 0 < lam₁ / (N i : ℝ) := div_pos h (by exact_mod_cast hN i)
      linarith
    · have : 0 ≤ lam₁ / (N i : ℝ) := div_nonneg hlam₁ (Nat.cast_nonneg _)
      linarith
  have hbound : ∀ B j i, (lam₁ / (N i : ℝ) + lam₂) * |B j i| ≤ F B := by
    intro B j i
    have h1 := abs_div_le_l1Penalty (N := N) B j i
    have h2 := abs_le_groupPenalty B j i
    have h0 := leastSquaresLoss_nonneg (N := N) (X := X) (Y := Y) B
    rw [hF, objective_eq]
    have e : (lam₁ / (N i : ℝ) + lam₂) * |B j i| =
        lam₁ * (|B j i| / (N i : ℝ)) + lam₂ * |B j i| := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam₁, mul_le_mul_of_nonneg_left h2 hlam₂]
  have hF0 : 0 ≤ F 0 := by
    rw [hF, objective_eq]
    have := leastSquaresLoss_nonneg (N := N) (X := X) (Y := Y) 0
    have := l1Penalty_nonneg (N := N) (0 : Matrix (Fin M) (Fin P) ℝ)
    have := groupPenalty_nonneg (0 : Matrix (Fin M) (Fin P) ℝ)
    positivity
  set R : ℝ := ∑ i, F 0 / (lam₁ / (N i : ℝ) + lam₂) with hR
  have hRi : ∀ i, F 0 ≤ (lam₁ / (N i : ℝ) + lam₂) * R := fun i => by
    have : F 0 / (lam₁ / (N i : ℝ) + lam₂) ≤ R :=
      Finset.single_le_sum (f := fun i' => F 0 / (lam₁ / (N i' : ℝ) + lam₂))
        (fun i' _ => div_nonneg hF0 (hκ i').le) (Finset.mem_univ i)
    rw [div_le_iff₀ (hκ i)] at this
    linarith
  let K : Set (Matrix (Fin M) (Fin P) ℝ) := {B | ∀ j i, |B j i| ≤ R}
  have hK : IsCompact K := by
    have h := isCompact_univ_pi
      (fun _ : Fin M => isCompact_univ_pi (fun _ : Fin P => isCompact_Icc (a := -R) (b := R)))
    have hKeq : K = Set.univ.pi fun _ : Fin M => Set.univ.pi fun _ : Fin P => Set.Icc (-R) R := by
      ext B
      exact ⟨fun h j _ i _ => abs_le.1 (h j i), fun h j i => abs_le.2 (h j trivial i trivial)⟩
    rw [hKeq]
    exact h
  have hev : ∀ᶠ B in Filter.cocompact (Matrix (Fin M) (Fin P) ℝ), F 0 ≤ F B := by
    refine Filter.mem_cocompact.2 ⟨K, hK, fun B hB => ?_⟩
    simp only [Set.mem_compl_iff, K, Set.mem_ofPred_eq, not_forall, not_le] at hB
    obtain ⟨j, i, hji⟩ := hB
    calc F 0 ≤ (lam₁ / (N i : ℝ) + lam₂) * R := hRi i
      _ ≤ (lam₁ / (N i : ℝ) + lam₂) * |B j i| := mul_le_mul_of_nonneg_left hji.le (hκ i).le
      _ ≤ F B := hbound B j i
  obtain ⟨Bhat, hBhat⟩ :=
    (continuous_objective (N := N) (X := X) (Y := Y) lam₁ lam₂).exists_forall_le' 0 hev
  exact ⟨Bhat, isMinOn_iff.2 fun B _ => hBhat B⟩

-- The least-squares loss attains its minimum, one least-squares fit per tissue.
private lemma exists_isMinOn_leastSquaresLoss :
    ∃ Bhat, IsMinOn (leastSquaresLoss N X Y) Set.univ Bhat := by
  have hcol : ∀ i, ∃ β : EuclideanSpace ℝ (Fin M), ∀ γ : EuclideanSpace ℝ (Fin M),
      ‖(toLp 2 (Y i) : EuclideanSpace ℝ (Fin (N i))) - (X i).toEuclideanLin β‖ ≤
        ‖(toLp 2 (Y i) : EuclideanSpace ℝ (Fin (N i))) - (X i).toEuclideanLin γ‖ := by
    intro i
    obtain ⟨β₀, hβ₀, -⟩ :=
      (MathlibExt.Probability.Statistics.LinearModel.least_squares_fitted_projection (X i)
        (toLp 2 (Y i))).2.1
    exact ⟨β₀, hβ₀⟩
  choose β hβ using hcol
  have key : ∀ i (v : Fin M → ℝ), sqL2norm (Y i - (X i) *ᵥ v) =
      ‖(toLp 2 (Y i) : EuclideanSpace ℝ (Fin (N i))) - (X i).toEuclideanLin (toLp 2 v)‖ ^ 2 := by
    intro i v
    rw [EuclideanSpace.real_norm_sq_eq, sqL2norm_eq_sum]
    simp [Matrix.toLpLin_apply]
  refine ⟨Matrix.of fun j i => (β i).ofLp j, isMinOn_iff.2 fun B _ => ?_⟩
  refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 := key i (fun j => B j i)
  have h0 := key i (β i).ofLp
  have hc : (fun j ↦ (Matrix.of fun j i => (β i).ofLp j) j i) = (β i).ofLp := rfl
  rw [hc, h0, h1]
  simp only [toLp_ofLp]
  exact pow_le_pow_left₀ (norm_nonneg _) (hβ i _) 2

private lemma exists_isMinOn_objective (hN : ∀ i, 0 < N i) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) :
    ∃ Bhat, IsMinOn (sparseGroupLassoObjective N X Y lam₁ lam₂) Set.univ Bhat := by
  by_cases hpos : 0 < lam₁ ∨ 0 < lam₂
  · exact exists_isMinOn_of_pos hN hlam₁ hlam₂ hpos
  · push Not at hpos
    obtain rfl : lam₁ = 0 := le_antisymm hpos.1 hlam₁
    obtain rfl : lam₂ = 0 := le_antisymm hpos.2 hlam₂
    have hF : sparseGroupLassoObjective N X Y 0 0 = leastSquaresLoss N X Y := by
      funext B
      simp [objective_eq]
    rw [hF]
    exact exists_isMinOn_leastSquaresLoss

private lemma convexOn_leastSquaresLoss : ConvexOn ℝ Set.univ (leastSquaresLoss N X Y) := by
  refine ⟨convex_univ, fun B _ B' _ a b ha hb hab => ?_⟩
  have hgap := leastSquaresLoss_gap (N := N) (X := X) (Y := Y) B B' hab
  have hnn : 0 ≤ a * b * ∑ i, sqL2norm ((X i) *ᵥ (fun j ↦ B j i - B' j i)) / (2 * (N i : ℝ)) :=
    mul_nonneg (mul_nonneg ha hb)
      (Finset.sum_nonneg fun _ _ => div_nonneg (sqL2norm_nonneg _) (by positivity))
  simp only [smul_eq_mul]
  linarith

private lemma strictConvexOn_leastSquaresLoss (hinj : ∀ i, Function.Injective (X i).mulVec) :
    StrictConvexOn ℝ Set.univ (leastSquaresLoss N X Y) := by
  refine ⟨convex_univ, fun B _ B' _ hBB' a b ha hb hab => ?_⟩
  have hgap := leastSquaresLoss_gap (N := N) (X := X) (Y := Y) B B' hab
  obtain ⟨j, i, hji⟩ : ∃ j i, B j i ≠ B' j i := by
    by_contra h
    push Not at h
    exact hBB' (Matrix.ext h)
  have hv : (fun j ↦ B j i - B' j i) ≠ 0 := fun h => hji (sub_eq_zero.1 (congrFun h j))
  have hXv : (X i) *ᵥ (fun j ↦ B j i - B' j i) ≠ 0 := fun h =>
    hv (hinj i (h.trans (mulVec_zero _).symm))
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hXv
  have hsq : 0 < sqL2norm ((X i) *ᵥ (fun j ↦ B j i - B' j i)) := by
    rw [sqL2norm_eq_sum]
    have hk' : ((X i) *ᵥ (fun j ↦ B j i - B' j i)) k ≠ 0 := by simpa using hk
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hk').symm⟩
  have hNi : (0 : ℝ) < N i := by exact_mod_cast k.pos
  have hsum : 0 < ∑ i, sqL2norm ((X i) *ᵥ (fun j ↦ B j i - B' j i)) / (2 * (N i : ℝ)) :=
    Finset.sum_pos' (fun _ _ => div_nonneg (sqL2norm_nonneg _) (by positivity))
      ⟨i, Finset.mem_univ _, div_pos hsq (by positivity)⟩
  simp only [smul_eq_mul]
  nlinarith [mul_pos (mul_pos ha hb) hsum]

-- Each entry, as a linear function of the effect matrix, has a convex absolute value.
private lemma convexOn_abs_entry (j : Fin M) (i : Fin P) :
    ConvexOn ℝ Set.univ fun B : Matrix (Fin M) (Fin P) ℝ => |B j i| := by
  let e : Matrix (Fin M) (Fin P) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun B => B j i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).comp_linearMap e
  rw [Set.preimage_univ] at h
  exact h

private lemma convexOn_l1Penalty : ConvexOn ℝ Set.univ (l1Penalty (M := M) N) := by
  refine MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ Finset.univ
    fun i _ => ?_
  have hcol : ConvexOn ℝ Set.univ fun B : Matrix (Fin M) (Fin P) ℝ => l1norm (fun j ↦ B j i) := by
    simpa only [l1norm_eq_sum] using
      MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ Finset.univ
        fun j _ => convexOn_abs_entry j i
  refine (hcol.smul (by positivity : (0 : ℝ) ≤ 1 / (N i : ℝ))).congr fun B _ => ?_
  simp only [smul_eq_mul]
  ring

private lemma convexOn_groupPenalty : ConvexOn ℝ Set.univ (groupPenalty (M := M) (P := P)) := by
  refine MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ Finset.univ
    fun j _ => ?_
  let r : Matrix (Fin M) (Fin P) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
    { toFun := fun B => toLp 2 (B j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin P)))).comp_linearMap r
  rw [Set.preimage_univ] at h
  exact h

private lemma convexOn_penalties {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    ConvexOn ℝ Set.univ fun B : Matrix (Fin M) (Fin P) ℝ =>
      lam₁ * l1Penalty N B + lam₂ * groupPenalty B :=
  (convexOn_l1Penalty.smul hlam₁).add (convexOn_groupPenalty.smul hlam₂)

end Helpers

/-- **The sparse group-lasso criterion is convex and attains its minimum.**
For a fixed gene with `M` cis-SNPs and `P` tissues, sample counts `N i > 0` and tuning
parameters `0 ≤ lam₁` and `0 ≤ lam₂`, the criterion
`∑ i, ‖Y i - X i B·i‖² / (2 * N i) + lam₁ * ∑ i, ‖B·i‖₁ / N i + lam₂ * ∑ j, ‖Bj·‖₂`
is convex in the effect matrix `B` and has a global minimizer. The minimizer is unique
whenever the least-squares part is strictly convex in `B`, and full column rank of every
tissue's design matrix, expressed by injectivity of its matrix action, makes that part
strictly convex.

The claims are deterministic: no model, noise distribution or independence assumption is
used, and existence holds for every such criterion, zero tuning parameters and
rank-deficient designs included. Each tissue has its own observed samples, so donor sets
may overlap or be incomplete. In the source, `X i` holds centered genotypes and `Y i`
covariate-adjusted expression under the model `Y i = X i B·i + ε i`.

Source: Y. Hu, M. Li, Q. Lu, H. Weng et al., "A statistical framework for cross-tissue
transcriptome-wide association analysis", Nature Genetics 51 (2019), 568–576,
Online Methods, "Penalized regression model for cross-tissue expression imputation",
https://doi.org/10.1038/s41588-019-0345-7, PMCID PMC6788740. The source defines the
estimator as a minimizer of this criterion; it does not state the convexity, existence,
uniqueness or rank claims. -/
theorem sparseGroupLassoExpressionImputation {M P : ℕ}
    (N : Fin P → ℕ) (hN : ∀ i, 0 < N i)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ)
    (lam₁ lam₂ : ℝ) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    let F := sparseGroupLassoObjective N X Y lam₁ lam₂
    ConvexOn ℝ Set.univ F ∧
      (∃ Bhat : Matrix (Fin M) (Fin P) ℝ, IsMinOn F Set.univ Bhat) ∧
      (StrictConvexOn ℝ Set.univ (leastSquaresLoss N X Y) →
        ∃! Bhat : Matrix (Fin M) (Fin P) ℝ, IsMinOn F Set.univ Bhat) ∧
      ((∀ i, Function.Injective (X i).mulVec) →
        StrictConvexOn ℝ Set.univ (leastSquaresLoss N X Y)) := by
  intro F
  have hpen := convexOn_penalties (N := N) (M := M) hlam₁ hlam₂
  have hFeq : F = leastSquaresLoss N X Y +
      fun B => lam₁ * l1Penalty N B + lam₂ * groupPenalty B := by
    funext B
    simp only [F, objective_eq, Pi.add_apply]
    ring
  have hex : ∃ Bhat, IsMinOn F Set.univ Bhat := exists_isMinOn_objective hN hlam₁ hlam₂
  refine ⟨hFeq ▸ convexOn_leastSquaresLoss.add hpen, hex, fun hstrict => ?_,
    strictConvexOn_leastSquaresLoss⟩
  have hFs : StrictConvexOn ℝ Set.univ F := hFeq ▸ hstrict.add_convexOn hpen
  obtain ⟨Bhat, hBhat⟩ := hex
  exact ⟨Bhat, hBhat, fun B hB => hFs.eq_of_isMinOn hB hBhat (Set.mem_univ _) (Set.mem_univ _)⟩

end WantedExt.Biology.SparseGroupLassoExpressionImputationWanted
