/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.BaselineFiniteMixtureDynamicDiscreteChoices
import MathlibExt.Probability.FiniteProbability
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Identification of finite mixtures of dynamic discrete choices from three periods

In the baseline finite mixture model of dynamic discrete choices, the transition-adjusted law of
the first three periods determines, up to a relabelling of the types, the type probabilities
$\pi_m$, the probabilities $\lambda^{*m}_\xi = p^{*m}(1, \xi)$ that type $m$ starts in the state
$\xi$ and chooses $1$, and the probabilities $\lambda^m_\xi = P^m(1 \mid \xi)$ that type $m$
chooses $1$ when in the state $\xi$ in a later period. This holds under either of two conditions:
the matrix $L$ of the choice probabilities at $M - 1$ states is nonsingular and the first-period
probabilities $\lambda^{*m}_k$ at one state $k$ are positive and pairwise distinct; or the
observable matrix $\mathbf P$ has full rank and $\mathbf P^{-1} \mathbf P_k$ has distinct
eigenvalues.

## Main results

* `parameters_unique_of_three_periods`: both identification results.

## Conventions

The model and its observables are those of
`WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices.baselineFiniteMixtureModel`.

## References

* [H. Kasahara and K. Shimotsu, *Nonparametric identification of finite mixture models of dynamic
  discrete choices* (Section 2.1, Proposition 1, Corollary 1 and Remark 2, with the proofs in the
  Appendix) (not read; unverified)][kasahara2009nonparametric]
-/

public section

noncomputable section

open Matrix Polynomial WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

namespace Domains.Economics.FiniteMixtureIdentification

section Moments

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

variable [Fintype κ]

-- If the products of `x` with the rows of `L` equal those of `y` with the rows of `L` relabelled
-- by `σ`, then `y` is `x` relabelled by `σ`.
private theorem comp_eq_of_sum_eq {L : Matrix ι κ ℝ} {Linv : Matrix κ ι ℝ} (hLinv : L * Linv = 1)
    (σ : Equiv.Perm ι) {x y : ι → ℝ} (h : ∀ j, ∑ m, x m * L m j = ∑ n, y n * L (σ n) j)
    (n : ι) : y n = x (σ n) := by
  -- A row vector is determined by its product with `L`, which has a right inverse.
  have hxy : x = fun m => y (σ.symm m) := by
    have hv : x ᵥ* L = (fun m => y (σ.symm m)) ᵥ* L := funext fun j => by
      simp only [vecMul, dotProduct]
      rw [h j, ← Equiv.sum_comp σ fun m => y (σ.symm m) * L m j]
      simp
    rw [← vecMul_one x, ← vecMul_one fun m => y (σ.symm m), ← hLinv, ← vecMul_vecMul,
      ← vecMul_vecMul, hv]
  simp [hxy]

variable [DecidableEq κ]

-- Two type mixtures with the same moment matrices `Lᵀ V L` and `Lᵀ V D L`, the first with an
-- invertible `L`, nonzero weights `v` and pairwise distinct entries `d`, and both with a column
-- `i₀` of ones, differ by a relabelling `σ` of the types.
private theorem exists_perm_of_moments (hcard : Fintype.card ι = Fintype.card κ) (i₀ : κ)
    {L L' : Matrix ι κ ℝ} {Linv : Matrix κ ι ℝ} (hLinv : L * Linv = 1) (hinvL : Linv * L = 1)
    {v v' d d' : ι → ℝ} (hv : ∀ m, v m ≠ 0) (hd : Function.Injective d)
    (h1 : ∀ m, L m i₀ = 1) (h1' : ∀ m, L' m i₀ = 1)
    (hP : Lᵀ * diagonal v * L = L'ᵀ * diagonal v' * L')
    (hPd : Lᵀ * diagonal v * diagonal d * L = L'ᵀ * diagonal v' * diagonal d' * L') :
    ∃ σ : Equiv.Perm ι, (∀ n j, L' n j = L (σ n) j) ∧ ∀ n, d' n = d (σ n) := by
  -- `W = Lᵀ V` has the left inverse `Wl = V⁻¹ Linvᵀ`.
  obtain ⟨W, hW⟩ : ∃ W, W = Lᵀ * diagonal v := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = L'ᵀ * diagonal v' := ⟨_, rfl⟩
  obtain ⟨Wl, hWl⟩ : ∃ Wl : Matrix ι κ ℝ, Wl = diagonal (fun m => (v m)⁻¹) * Linvᵀ :=
    ⟨_, rfl⟩
  have hWlW : Wl * W = 1 := by
    rw [hWl, hW, Matrix.mul_assoc, ← Matrix.mul_assoc Linvᵀ, ← transpose_mul, hLinv,
      transpose_one, Matrix.one_mul, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun m => inv_mul_cancel₀ (hv m))
  have hWL : W * L = W' * L' := by rw [hW, hW']; exact hP
  -- `G = (W L)⁻¹ W'` is an inverse of `L'`, where `(W L)⁻¹ = Linv Wl`.
  obtain ⟨G, hG⟩ : ∃ G, G = Linv * Wl * W' := ⟨_, rfl⟩
  have hGL' : G * L' = 1 := by
    rw [hG, Matrix.mul_assoc, ← hWL, Matrix.mul_assoc, ← Matrix.mul_assoc Wl, hWlW,
      Matrix.one_mul, hinvL]
  have hL'G : L' * G = 1 := (mul_eq_one_comm_of_card_eq _ _ _ hcard.symm).mp hGL'
  -- `N = L G` relates `L` and `L'`, and commutes `D` into `D'`.
  obtain ⟨N, hN⟩ : ∃ N, N = L * G := ⟨_, rfl⟩
  have hNL' : N * L' = L := by rw [hN, Matrix.mul_assoc, hGL', Matrix.mul_one]
  have hW'N : W' = W * N := by
    rw [hN, ← Matrix.mul_assoc, hWL, Matrix.mul_assoc, hL'G, Matrix.mul_one]
  have hDL : diagonal d * L = N * (diagonal d' * L') := by
    have h2 : W * (diagonal d * L) = W * (N * (diagonal d' * L')) := by
      calc W * (diagonal d * L) = Lᵀ * diagonal v * diagonal d * L := by
            rw [hW, Matrix.mul_assoc (Lᵀ * diagonal v)]
        _ = W' * (diagonal d' * L') := by rw [hPd, hW', Matrix.mul_assoc (L'ᵀ * diagonal v')]
        _ = W * (N * (diagonal d' * L')) := by rw [hW'N, Matrix.mul_assoc]
    calc diagonal d * L = Wl * W * (diagonal d * L) := by rw [hWlW, Matrix.one_mul]
      _ = Wl * W * (N * (diagonal d' * L')) := by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
      _ = N * (diagonal d' * L') := by rw [hWlW, Matrix.one_mul]
  have hDN : diagonal d * N = N * diagonal d' := by
    calc diagonal d * N = diagonal d * L * G := by rw [hN, Matrix.mul_assoc]
      _ = N * (diagonal d' * L') * G := by rw [hDL]
      _ = N * diagonal d' * (L' * G) := by simp only [Matrix.mul_assoc]
      _ = N * diagonal d' := by rw [hL'G, Matrix.mul_one]
  -- `N` is invertible.
  have hNNi : N * (L' * Linv) = 1 := by
    rw [hN, Matrix.mul_assoc, ← Matrix.mul_assoc G, hGL', Matrix.one_mul, hLinv]
  have hNiN : L' * Linv * N = 1 := mul_eq_one_comm.mp hNNi
  -- A nonzero entry of `N` joins a type of the first mixture and one of the second with equal
  -- entries of `d` and `d'`.
  have hrel : ∀ m n, N m n ≠ 0 → d m = d' n := by
    intro m n hmn
    have h := congrFun (congrFun hDN m) n
    rw [diagonal_mul, mul_diagonal, mul_comm] at h
    exact mul_left_cancel₀ hmn h
  have hcol : ∀ n, ∃ m, N m n ≠ 0 := by
    intro n
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h := congrFun (congrFun hNiN n) n
    simp [Matrix.mul_apply, hcon] at h
  have hrow : ∀ m, ∃ n, N m n ≠ 0 := by
    intro m
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h := congrFun (congrFun hNNi m) m
    simp [Matrix.mul_apply, hcon] at h
  choose τ hτ using hcol
  have huniq : ∀ m n, N m n ≠ 0 → m = τ n :=
    fun m n h => hd ((hrel m n h).trans (hrel (τ n) n (hτ n)).symm)
  have hsurj : Function.Surjective τ := fun m =>
    let ⟨n, hn⟩ := hrow m
    ⟨n, (huniq m n hn).symm⟩
  have hbij : Function.Bijective τ := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  -- Row `τ n` of `L` is the entry `N (τ n) n` times row `n` of `L'`.
  have hrowL : ∀ n j, L (τ n) j = N (τ n) n * L' n j := by
    intro n j
    rw [← hNL', Matrix.mul_apply]
    refine Finset.sum_eq_single n (fun n' _ hn' => ?_) (by simp)
    by_cases h : N (τ n) n' = 0
    · rw [h, zero_mul]
    · exact absurd (hbij.1 (huniq _ _ h)).symm hn'
  have hNone : ∀ n, N (τ n) n = 1 := by
    intro n
    have h := hrowL n i₀
    rwa [h1, h1', mul_one, eq_comm] at h
  refine ⟨Equiv.ofBijective τ hbij, fun n j => ?_, fun n => ?_⟩
  · rw [Equiv.ofBijective_apply, hrowL n j, hNone, one_mul]
  · rw [Equiv.ofBijective_apply, hrel (τ n) n (by rw [hNone]; exact one_ne_zero)]

-- If `L G = 1`, then `G D L` has the characteristic polynomial of the diagonal matrix `D`.
private theorem charpoly_eq_prod (hcard : Fintype.card ι = Fintype.card κ) {L : Matrix ι κ ℝ}
    {G : Matrix κ ι ℝ} (hLG : L * G = 1) (d : ι → ℝ) :
    (G * (diagonal d * L)).charpoly = ∏ m, (Polynomial.X - Polynomial.C (d m)) := by
  rw [← charpoly_diagonal, ← (isRegular_X_pow (R := ℝ) (Fintype.card ι)).left.eq_iff]
  have h := charpoly_mul_comm' G (diagonal d * L)
  rw [Matrix.mul_assoc, hLG, Matrix.mul_one, ← hcard] at h
  exact h

end Moments

section Model

variable {X : Type*} {M T : ℕ}

-- For two baseline models with the same adjusted law of their first three periods, the first with
-- a nonsingular `L` and pairwise distinct probabilities `λ*ᵐₖ`, one relabelling of the types
-- matches their weights and their probabilities `λ*ᵐₓ` and `λᵐₓ`.
private theorem exists_perm_of_invertible (hT : 3 ≤ T) {q q' : ModelData X M T}
    (hq : q ∈ (baselineFiniteMixtureModel X M).models T)
    (hq' : q' ∈ (baselineFiniteMixtureModel X M).models T)
    (hlaw : ∀ h, (baselineFiniteMixtureModel X M).adjustedProbability 3 (by decide)
        (truncateModel X M T 3 hT q') h =
      (baselineFiniteMixtureModel X M).adjustedProbability 3 (by decide)
        (truncateModel X M T 3 hT q) h)
    {ξ : Fin (M - 1) → X} {Linv : Matrix (Option (Fin (M - 1))) (Fin M) ℝ}
    (hLinv : (baselineFiniteMixtureModel X M).L T q ξ * Linv = 1)
    (hinvL : Linv * (baselineFiniteMixtureModel X M).L T q ξ = 1) {k : X}
    (hk : Function.Injective fun m => (baselineFiniteMixtureModel X M).lambdaStar T q m k) :
    ∃ σ : Equiv.Perm (Fin M), ∀ m, q'.weights m = q.weights (σ m) ∧
      ∀ x, (baselineFiniteMixtureModel X M).lambdaStar T q' m x =
          (baselineFiniteMixtureModel X M).lambdaStar T q (σ m) x ∧
        (baselineFiniteMixtureModel X M).lambda T q' m x =
          (baselineFiniteMixtureModel X M).lambda T q (σ m) x := by
  set B := baselineFiniteMixtureModel X M with hB
  obtain ⟨hM, -, hw, -⟩ := (B.models_iff T q).mp hq
  have hq₃ : truncateModel X M T 3 hT q ∈ B.models 3 :=
    (B.models_iff _ _).mpr (isBaseline_truncateModel (by decide) hT q ((B.models_iff T q).mp hq))
  have hq'₃ : truncateModel X M T 3 hT q' ∈ B.models 3 :=
    (B.models_iff _ _).mpr
      (isBaseline_truncateModel (by decide) hT q' ((B.models_iff T q').mp hq'))
  -- The observable functions of the two models agree.
  have hF : ∀ x, ∑ m, (q'.weights m).toReal * (q'.choice m x true).toReal =
      ∑ m, (q.weights m).toReal * (q.choice m x true).toReal := fun x => by
    have h := (B.F_marginal _ hq'₃ x x).trans
      ((tsum_congr fun o => Finset.sum_congr rfl fun a _ => hlaw _).trans
        (B.F_marginal _ hq₃ x x).symm)
    exact h
  have hFP : ∀ x y, ∑ m, (q'.weights m).toReal * (q'.choice m x true).toReal *
        (q'.choice m y true).toReal =
      ∑ m, (q.weights m).toReal * (q.choice m x true).toReal * (q.choice m y true).toReal :=
    fun x y => (B.FPair_marginal _ hq'₃ x y).trans
      ((tsum_congr fun o => hlaw _).trans (B.FPair_marginal _ hq₃ x y).symm)
  have hFS : ∀ k, ∑ m, (q'.weights m).toReal * (q'.initial m (true, k)).toReal =
      ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal := fun k =>
    (B.FStar_marginal _ hq'₃ k k k).trans
      ((Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hlaw _).trans
        (B.FStar_marginal _ hq₃ k k k).symm)
  have hFSP : ∀ k x, ∑ m, (q'.weights m).toReal * (q'.initial m (true, k)).toReal *
        (q'.choice m x true).toReal =
      ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal * (q.choice m x true).toReal :=
    fun k x => (B.FStarPair_marginal _ hq'₃ k x x).trans
      ((Finset.sum_congr rfl fun a _ => hlaw _).trans (B.FStarPair_marginal _ hq₃ k x x).symm)
  have hFST : ∀ k x y, ∑ m, (q'.weights m).toReal * (q'.initial m (true, k)).toReal *
        (q'.choice m x true).toReal * (q'.choice m y true).toReal =
      ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal * (q.choice m x true).toReal *
        (q.choice m y true).toReal :=
    fun k x y => (B.FStarTriple_observable _ hq'₃ k x y).trans
      ((hlaw _).trans (B.FStarTriple_observable _ hq₃ k x y).symm)
  -- The moment matrices of the two models agree.
  have hL : ∀ (r : ModelData X M T) m j, B.L T r ξ m j = match j with
      | none => 1
      | some i => (r.choice m (ξ i) true).toReal := fun r m j => by cases j <;> rfl
  have hL1 : ∀ (r : ModelData X M T) m, B.L T r ξ m none = 1 := fun r m => rfl
  have hP : (B.L T q ξ)ᵀ * diagonal (fun m => (q.weights m).toReal) * B.L T q ξ =
      (B.L T q' ξ)ᵀ * diagonal (fun m => (q'.weights m).toReal) * B.L T q' ξ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, mul_comm (B.L T q ξ _ i), mul_comm (B.L T q' ξ _ i)]
    rcases i with _ | i <;> rcases j with _ | j <;> simp only [hL, mul_one]
    · rw [sum_toReal_eq_one, sum_toReal_eq_one]
    · exact (hF (ξ j)).symm
    · exact (hF (ξ i)).symm
    · exact (hFP (ξ i) (ξ j)).symm
  have hPd : (B.L T q ξ)ᵀ * diagonal (fun m => (q.weights m).toReal) *
        diagonal (fun m => B.lambdaStar T q m k) * B.L T q ξ =
      (B.L T q' ξ)ᵀ * diagonal (fun m => (q'.weights m).toReal) *
        diagonal (fun m => B.lambdaStar T q' m k) * B.L T q' ξ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, mul_comm (B.L T q ξ _ i), mul_comm (B.L T q' ξ _ i),
      mul_right_comm ((q.weights _).toReal) (B.L T q ξ _ i),
      mul_right_comm ((q'.weights _).toReal) (B.L T q' ξ _ i)]
    rcases i with _ | i <;> rcases j with _ | j <;> simp only [hL, mul_one, B.lambdaStar_eq]
    · exact (hFS k).symm
    · exact (hFSP k (ξ j)).symm
    · exact (hFSP k (ξ i)).symm
    · exact (hFST k (ξ i) (ξ j)).symm
  obtain ⟨σ, hσL, -⟩ := exists_perm_of_moments
    (by rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hM]) none
    hLinv hinvL (fun m => (hw m).ne') hk (fun m => rfl) (fun m => rfl) hP hPd
  -- The weights, then the probabilities at every state.
  have hv : ∀ n, (q'.weights n).toReal = (q.weights (σ n)).toReal := by
    refine comp_eq_of_sum_eq hLinv σ (x := fun m => (q.weights m).toReal)
      (y := fun n => (q'.weights n).toReal) fun j => ?_
    have h := congrFun (congrFun hP j) none
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [mul_diagonal, transpose_apply, mul_comm (B.L T q ξ _ j), mul_comm (B.L T q' ξ _ j)]
      at h
    simp only [hL1, mul_one] at h
    rw [h]
    exact Finset.sum_congr rfl fun n _ => by rw [hσL]
  refine ⟨σ, fun m => ⟨(ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp (hv m), fun x => ⟨?_, ?_⟩⟩⟩
  · have h := comp_eq_of_sum_eq hLinv σ (x := fun m => (q.weights m).toReal *
      (q.initial m (true, x)).toReal) (y := fun n => (q'.weights n).toReal *
      (q'.initial n (true, x)).toReal) (fun j => by
        rcases j with _ | j
        · simp only [hL, mul_one]
          exact (hFS x).symm
        · simp only [← hσL, hL]
          exact (hFSP x (ξ j)).symm) m
    rw [B.lambdaStar_eq, B.lambdaStar_eq]
    exact mul_left_cancel₀ (hw (σ m)).ne' ((hv m).symm ▸ h)
  · have h := comp_eq_of_sum_eq hLinv σ (x := fun m => (q.weights m).toReal *
      (q.choice m x true).toReal) (y := fun n => (q'.weights n).toReal *
      (q'.choice n x true).toReal) (fun j => by
        rcases j with _ | j
        · simp only [hL, mul_one]
          exact (hF x).symm
        · simp only [← hσL, hL]
          rw [Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _]
          exact ((hFP (ξ j) x).symm.trans
            (Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _))) m
    rw [B.lambda_eq, B.lambda_eq]
    exact mul_left_cancel₀ (hw (σ m)).ne' ((hv m).symm ▸ h)

-- The observable matrix of the first three periods is the moment matrix `Lᵀ V L`.
private theorem observableMatrix_eq (hT : 3 ≤ T) (q : ModelData X M T) (ξ : Fin (M - 1) → X) :
    (baselineFiniteMixtureModel X M).observableMatrix (truncateModel X M T 3 hT q) ξ =
      ((baselineFiniteMixtureModel X M).L T q ξ)ᵀ * diagonal (fun m => (q.weights m).toReal) *
        (baselineFiniteMixtureModel X M).L T q ξ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, mul_comm ((baselineFiniteMixtureModel X M).L T q ξ _ i)]
  rcases i with _ | i <;> rcases j with _ | j
  · change (1 : ℝ) = ∑ m, (q.weights m).toReal * 1 * 1
    simp only [mul_one, sum_toReal_eq_one]
  · change ∑ m, (q.weights m).toReal * (q.choice m (ξ j) true).toReal =
      ∑ m, (q.weights m).toReal * 1 * (q.choice m (ξ j) true).toReal
    simp only [mul_one]
  · change ∑ m, (q.weights m).toReal * (q.choice m (ξ i) true).toReal =
      ∑ m, (q.weights m).toReal * (q.choice m (ξ i) true).toReal * 1
    simp only [mul_one]
  · rfl

-- The initial observable matrix of the first three periods is the moment matrix `Lᵀ V Dₖ L`.
private theorem initialObservableMatrix_eq (hT : 3 ≤ T) (q : ModelData X M T)
    (ξ : Fin (M - 1) → X) (k : X) :
    (baselineFiniteMixtureModel X M).initialObservableMatrix (truncateModel X M T 3 hT q) ξ k =
      ((baselineFiniteMixtureModel X M).L T q ξ)ᵀ * diagonal (fun m => (q.weights m).toReal) *
        diagonal (fun m => (q.initial m (true, k)).toReal) *
          (baselineFiniteMixtureModel X M).L T q ξ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, mul_comm ((baselineFiniteMixtureModel X M).L T q ξ _ i),
    mul_right_comm ((q.weights _).toReal) ((baselineFiniteMixtureModel X M).L T q ξ _ i)]
  rcases i with _ | i <;> rcases j with _ | j
  · change ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal =
      ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal * 1 * 1
    simp only [mul_one]
  · change ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
        (q.choice m (ξ j) true).toReal =
      ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal * 1 *
        (q.choice m (ξ j) true).toReal
    simp only [mul_one]
  · change ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
        (q.choice m (ξ i) true).toReal =
      ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
        (q.choice m (ξ i) true).toReal * 1
    simp only [mul_one]
  · rfl

end Model

/-- **Identification of finite mixtures of dynamic discrete choices from three periods.** Consider
the baseline finite mixture model (`baselineFiniteMixtureModel`) of dynamic discrete choices with
$M$ types and $T \ge 3$ periods, and a baseline model of it. Write $\pi_m$ for its type
probabilities; $\lambda^{*m}_\xi = p^{*m}(1, \xi)$ for the probability that type $m$ starts in the
state $\xi$ and chooses $1$; $\lambda^m_\xi = P^m(1 \mid \xi)$ for the probability that type $m$
chooses $1$ when in the state $\xi$ in a later period; $L$ for the matrix whose $m$-th row is
$(1, \lambda^m_{\xi_1}, \dots, \lambda^m_{\xi_{M-1}})$; $\tilde P$ for the transition-adjusted law
of its histories of three periods; and $\mathbf P$ and $\mathbf P_k$ for the $M \times M$
observable matrices of its first three periods, $\mathbf P$ with the entries $1$, $F_{\xi_j}$ and
$F_{\xi_i, \xi_j}$ and $\mathbf P_k$ with the entries $F^*_k$, $F^*_{k, \xi_j}$ and
$F^*_{k, \xi_i, \xi_j}$ in the same pattern, where $F_x$, $F_{x, y}$, $F^*_k$, $F^*_{k, x}$ and
$F^*_{k, x, y}$ are the observable functions of the baseline model, adjusted probabilities and
marginals of $\tilde P$.

1. If there are $\xi_1, \dots, \xi_{M-1} \in X$ such that $L$ is nonsingular, and $k \in X$ such
   that $\lambda^{*m}_k > 0$ for all $m$ and $\lambda^{*m}_k \ne \lambda^{*n}_k$ for all
   $m \ne n$, then $\{\pi_m, \{\lambda^{*m}_\xi, \lambda^m_\xi\}_{\xi \in X}\}_{m=1}^M$ is uniquely
   determined, up to a permutation of the types, by $\tilde P$: every baseline model with $T$
   periods and the same $\tilde P$ has, after one permutation $\sigma$ of its types, the type
   probabilities $\pi_{\sigma(m)}$ and the probabilities $\lambda^{*\sigma(m)}_\xi$ and
   $\lambda^{\sigma(m)}_\xi$ for every state $\xi$.
2. The same conclusion holds if there are $\xi_1, \dots, \xi_{M-1}$ and $k$ such that $\mathbf P$
   is of full rank and all eigenvalues of $\mathbf P^{-1} \mathbf P_k$ are distinct, that is, its
   characteristic polynomial is separable.

Source: [H. Kasahara and K. Shimotsu, *Nonparametric identification of finite mixture models of
dynamic discrete choices* (Section 2.1, Proposition 1, Corollary 1 and Remark 2, with the proofs in
the Appendix) (not read; unverified)][kasahara2009nonparametric]. -/
theorem parameters_unique_of_three_periods (X : Type*) (M T : ℕ) (hT : 3 ≤ T)
    (q : ModelData X M T) (hq : q ∈ (baselineFiniteMixtureModel X M).models T) :
    ((∃ ξ : Fin (M - 1) → X, ∃ Linv : Matrix (Option (Fin (M - 1))) (Fin M) ℝ,
        (baselineFiniteMixtureModel X M).L T q ξ * Linv = 1 ∧
          Linv * (baselineFiniteMixtureModel X M).L T q ξ = 1) →
      (∃ k : X, (∀ m, 0 < (baselineFiniteMixtureModel X M).lambdaStar T q m k) ∧
        ∀ m n, m ≠ n → (baselineFiniteMixtureModel X M).lambdaStar T q m k ≠
          (baselineFiniteMixtureModel X M).lambdaStar T q n k) →
      ∀ q' ∈ (baselineFiniteMixtureModel X M).models T,
        (∀ h, (baselineFiniteMixtureModel X M).adjustedProbability 3 (by decide)
            (truncateModel X M T 3 hT q') h =
          (baselineFiniteMixtureModel X M).adjustedProbability 3 (by decide)
            (truncateModel X M T 3 hT q) h) →
        ∃ σ : Equiv.Perm (Fin M), ∀ m, q'.weights m = q.weights (σ m) ∧
          ∀ x, (baselineFiniteMixtureModel X M).lambdaStar T q' m x =
              (baselineFiniteMixtureModel X M).lambdaStar T q (σ m) x ∧
            (baselineFiniteMixtureModel X M).lambda T q' m x =
              (baselineFiniteMixtureModel X M).lambda T q (σ m) x) ∧
    ((∃ (ξ : Fin (M - 1) → X) (k : X),
        ((baselineFiniteMixtureModel X M).observableMatrix
          (truncateModel X M T 3 hT q) ξ).rank = M ∧
        (((baselineFiniteMixtureModel X M).observableMatrix (truncateModel X M T 3 hT q) ξ)⁻¹ *
          (baselineFiniteMixtureModel X M).initialObservableMatrix
            (truncateModel X M T 3 hT q) ξ k).charpoly.Separable) →
      ∀ q' ∈ (baselineFiniteMixtureModel X M).models T,
        (∀ h, (baselineFiniteMixtureModel X M).adjustedProbability 3 (by decide)
            (truncateModel X M T 3 hT q') h =
          (baselineFiniteMixtureModel X M).adjustedProbability 3 (by decide)
            (truncateModel X M T 3 hT q) h) →
        ∃ σ : Equiv.Perm (Fin M), ∀ m, q'.weights m = q.weights (σ m) ∧
          ∀ x, (baselineFiniteMixtureModel X M).lambdaStar T q' m x =
              (baselineFiniteMixtureModel X M).lambdaStar T q (σ m) x ∧
            (baselineFiniteMixtureModel X M).lambda T q' m x =
              (baselineFiniteMixtureModel X M).lambda T q (σ m) x) := by
  obtain ⟨hM, -⟩ := ((baselineFiniteMixtureModel X M).models_iff T q).mp hq
  refine ⟨fun ⟨ξ, Linv, hLinv, hinvL⟩ ⟨k, _, hk⟩ q' hq' hlaw =>
    exists_perm_of_invertible hT hq hq' hlaw hLinv hinvL
      fun m n hmn => by_contra fun hne => hk m n hne hmn, ?_⟩
  rintro ⟨ξ, k, hrank, hsep⟩ q' hq' hlaw
  rw [observableMatrix_eq] at hrank
  rw [observableMatrix_eq, initialObservableMatrix_eq] at hsep
  have hcard : Fintype.card (Option (Fin (M - 1))) = Fintype.card (Fin M) := by
    rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hM]
  -- Full rank makes `P = Lᵀ V L` invertible, so `L` has the inverse `G = P⁻¹ Lᵀ V`.
  have hunit : IsUnit (((baselineFiniteMixtureModel X M).L T q ξ)ᵀ *
      diagonal (fun m => (q.weights m).toReal) * (baselineFiniteMixtureModel X M).L T q ξ) :=
    mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr
      (by rw [hrank, hcard, Fintype.card_fin]))
  obtain ⟨G, hG⟩ : ∃ G, G = (((baselineFiniteMixtureModel X M).L T q ξ)ᵀ *
      diagonal (fun m => (q.weights m).toReal) * (baselineFiniteMixtureModel X M).L T q ξ)⁻¹ *
        (((baselineFiniteMixtureModel X M).L T q ξ)ᵀ *
          diagonal (fun m => (q.weights m).toReal)) := ⟨_, rfl⟩
  have hGL : G * (baselineFiniteMixtureModel X M).L T q ξ = 1 := by
    rw [hG, Matrix.mul_assoc]
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit)
  have hLG : (baselineFiniteMixtureModel X M).L T q ξ * G = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ hcard).mp hGL
  -- `P⁻¹ Pₖ = G Dₖ L` has the characteristic polynomial of `Dₖ`, whose roots are the `λ*ᵐₖ`.
  rw [show (((baselineFiniteMixtureModel X M).L T q ξ)ᵀ *
      diagonal (fun m => (q.weights m).toReal) * (baselineFiniteMixtureModel X M).L T q ξ)⁻¹ *
        (((baselineFiniteMixtureModel X M).L T q ξ)ᵀ * diagonal (fun m => (q.weights m).toReal) *
          diagonal (fun m => (q.initial m (true, k)).toReal) *
            (baselineFiniteMixtureModel X M).L T q ξ) =
      G * (diagonal (fun m => (q.initial m (true, k)).toReal) *
        (baselineFiniteMixtureModel X M).L T q ξ) by rw [hG]; simp only [Matrix.mul_assoc],
    charpoly_eq_prod hcard.symm hLG] at hsep
  exact exists_perm_of_invertible hT hq hq' hlaw hLG hGL fun m n hmn =>
    (separable_prod_X_sub_C_iff'.mp hsep) m (Finset.mem_univ _) n (Finset.mem_univ _) hmn

end Domains.Economics.FiniteMixtureIdentification
