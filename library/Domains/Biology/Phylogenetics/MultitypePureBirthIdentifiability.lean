/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.NNReal.Defs
public import MathlibExt.LinearAlgebra.Matrix.AllOnesKrylov
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Generic identifiability of the multitype pure-birth tree model

In the multitype pure-birth tree model with positive speciation rates `λ` and a type-switching
generator `S`, the limiting joint CDF `nodeCDF` of the three edge lengths around a node determines
`λ` and `S` up to a permutation of the type labels, when the speciation rates are distinct and the
Krylov matrix `krylovMatrix` of `U = S - diag(λ)` is nonsingular.

## Main results

* `identifiable_of_generic`: identifiability in the source's setting.
* `identifiable_of_nodeCDF_eq`: the same conclusion without normalizing `u` and with no condition
  on the frequency vector of the comparison model.

## Implementation notes

The matrix `U` is strictly diagonally dominant, hence invertible. The first two derivatives of
`nodeCDF` in the parental time at `0`, followed by the derivatives of all positive orders in the
two daughter times at `0`, give the quadratic forms `∑ⱼ cⱼ (Uᵏ 1)ⱼ (Uˡ 1)ⱼ`, with `cⱼ = uⱼ λⱼ` and
`cⱼ = (ω - 2λⱼ) uⱼ λⱼ` for the eigenvalue `ω` of `u`. As the rates are distinct, simultaneous
diagonalization of the two forms determines the vectors `Uᵏ 1` up to one permutation and scaling
of their entries; this replaces the source's use of its Theorem 5.1, a uniqueness theorem for
finite mixtures of product distributions. Recovering `U` from the vectors `Uᵏ 1` with the Krylov
matrix follows the source's proof of Theorem 5.6. The derivatives at `0` within `[0, ∞)` are the
two-sided ones because the matrix exponential is analytic.

## References

* D. Dragomir, E. S. Allman and J. A. Rhodes, "Parameter Identifiability of a Multitype
  Pure-Birth Model of Speciation", Journal of Computational Biology 30 (2023), 277–292,
  https://doi.org/10.1089/cmb.2022.0330; arXiv:2206.09057, Lemma 5.5 and Theorem 5.6.
-/

@[expose] public section

namespace WantedExt.Biology.MultitypePureBirthIdentifiabilityWanted

open scoped BigOperators NNReal

/-- The matrix with columns `1, U 1, …, U^(m - 1) 1`, indexed by `Fin m`. -/
noncomputable abbrev krylovMatrix {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := U.allOnesKrylov m

/-- The edge-length CDF for initial type `i` at nonnegative time `t`, where
`U = S - diag(λ)`: the `i`th entry of `1 - exp(t U) 1`. -/
noncomputable def edgeLengthCDF {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ≥0) (i : Fin m) : ℝ :=
  1 - (NormedSpace.exp ((t : ℝ) • U)).mulVec (fun _ => 1) i

/-- The value $\sum_i \sum_j u_i P_{ij}(t_0) F_j(t_1) F_j(t_2)$ for the rates $\lambda$, a matrix
$S$, a vector $u$ and times $t_0, t_1, t_2 \ge 0$, where $U = S - \operatorname{diag}(\lambda)$,
$P(t_0) = (\exp(t_0 U) - I)\, U^{-1} \operatorname{diag}(\lambda)$ with $U^{-1}$ taken as $0$ when
$U$ is singular, and $F_j(t) = (1 - \exp(tU)\mathbf 1)_j$ is the edge-length CDF.
For $\lambda_i > 0$, positive off-diagonal switching rates with zero row sums, and $u$ the
positive normalized leading left eigenvector of $S + \operatorname{diag}(\lambda)$, this is the
limiting joint CDF of the residual parental lifetime and the two daughter lifetimes (edge chosen
uniformly at depth $T/2$, daughters untruncated at depth $T$, $T \to \infty$); Dragomir, Allman
and Rhodes, Lemma 5.3. -/
noncomputable def nodeCDF {m : ℕ} (rates : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (t₀ t₁ t₂ : ℝ≥0) : ℝ :=
  let U := S - Matrix.diagonal rates
  let P := (NormedSpace.exp ((t₀ : ℝ) • U) - 1) * U⁻¹ * Matrix.diagonal rates
  ∑ i, ∑ j, u i * P i j * edgeLengthCDF U t₁ j * edgeLengthCDF U t₂ j

open Matrix

section Proof

variable {m : ℕ}

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem iteratedDeriv_linear_exp (W : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => L (NormedSpace.exp (t • W))) =
      fun t => L (W ^ n * NormedSpace.exp (t • W)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const' W t).const_mul (W ^ n))
    have h' : HasDerivAt (fun t => L (W ^ n * NormedSpace.exp (t • W)))
        (L (W ^ (n + 1) * NormedSpace.exp (t • W))) t := by
      convert h using 1
      all_goals first
        | (funext s; rfl)
        | (rw [pow_succ, mul_assoc]; rfl)
    exact h'.deriv

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem analyticAt_affine_exp (W : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ) (A x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => A + L (NormedSpace.exp (t • W))) x := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => t • W) x := analyticAt_id.smul analyticAt_const
  have h2 : AnalyticAt ℝ (NormedSpace.exp ∘ fun t : ℝ => t • W) x :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (x • W)).comp (f := fun t : ℝ => t • W) h1
  exact analyticAt_const.add ((LinearMap.toContinuousLinearMap L).analyticAt _ |>.comp h2)

private theorem coeff_eq_of_eqOn (W W' : Matrix (Fin m) (Fin m) ℝ)
    (L L' : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ) (A A' : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t →
      A + L (NormedSpace.exp (t • W)) = A' + L' (NormedSpace.exp (t • W')))
    {n : ℕ} (hn : 0 < n) : L (W ^ n) = L' (W' ^ n) := by
  have heq : Set.EqOn (fun t : ℝ => A + L (NormedSpace.exp (t • W)))
      (fun t : ℝ => A' + L' (NormedSpace.exp (t • W'))) (Set.Ici 0) := fun t ht => h t ht
  have key := iteratedDerivWithin_congr (n := n) heq (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (analyticAt_affine_exp W L A 0).contDiffAt (Set.mem_Ici.mpr le_rfl),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (analyticAt_affine_exp W' L' A' 0).contDiffAt (Set.mem_Ici.mpr le_rfl),
    iteratedDeriv_const_add hn, iteratedDeriv_const_add hn,
    iteratedDeriv_linear_exp, iteratedDeriv_linear_exp] at key
  simpa using key



/-- A rate matrix minus a positive diagonal is strictly diagonally dominant, hence invertible. -/
private theorem det_sub_diagonal_ne_zero (rates : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h_rates_pos : ∀ i, 0 < rates i) (hS_pos : ∀ i j, i ≠ j → 0 < S i j)
    (hS_rows : ∀ i, ∑ j, S i j = 0) : (S - diagonal rates).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro k
  have hoff : ∀ j ∈ Finset.univ.erase k, ‖(S - diagonal rates) k j‖ = S k j := by
    intro j hj
    have hjk : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [Matrix.sub_apply, diagonal_apply_ne _ hjk, sub_zero, Real.norm_eq_abs,
      abs_of_pos (hS_pos k j hjk)]
  rw [Finset.sum_congr rfl hoff]
  have hrow : S k k = -∑ j ∈ Finset.univ.erase k, S k j := by
    have h := hS_rows k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
    linarith
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, S k j :=
    Finset.sum_nonneg fun j hj => (hS_pos k j (Finset.ne_of_mem_erase hj).symm).le
  have hdiag : (S - diagonal rates) k k = -(∑ j ∈ Finset.univ.erase k, S k j + rates k) := by
    rw [Matrix.sub_apply, diagonal_apply_eq, hrow]
    ring
  rw [hdiag, norm_neg, Real.norm_eq_abs, abs_of_pos (by linarith [h_rates_pos k])]
  linarith [h_rates_pos k]

/-- The linear form `X ↦ ∑ᵢ ∑ⱼ uᵢ (X M)ᵢⱼ wⱼ`. -/
private noncomputable def stageOne (u : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ where
  toFun X := ∑ i, ∑ j, u i * (X * M) i j * w j
  map_add' X Y := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The linear form `X ↦ ∑ⱼ cⱼ wⱼ (X 1)ⱼ`. -/
private noncomputable def stageTwo (c w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ where
  toFun X := ∑ j, c j * w j * (X *ᵥ fun _ => 1) j
  map_add' X Y := by
    simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a X := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem nodeCDF_eq_stageOne (rates : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (t₀ t₁ t₂ : ℝ≥0) :
    nodeCDF rates S u t₀ t₁ t₂ =
      -(stageOne u ((S - diagonal rates)⁻¹ * diagonal rates)
          (fun j => edgeLengthCDF (S - diagonal rates) t₁ j *
            edgeLengthCDF (S - diagonal rates) t₂ j) 1) +
      stageOne u ((S - diagonal rates)⁻¹ * diagonal rates)
          (fun j => edgeLengthCDF (S - diagonal rates) t₁ j *
            edgeLengthCDF (S - diagonal rates) t₂ j)
        (NormedSpace.exp ((t₀ : ℝ) • (S - diagonal rates))) := by
  simp only [nodeCDF, stageOne, LinearMap.coe_mk, AddHom.coe_mk]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  ring

private theorem stageOne_apply (u : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    stageOne u M w X = ∑ j, (∑ i, u i * (X * M) i j) * w j := by
  simp only [stageOne, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  exact Finset.sum_comm

private theorem sum_cdf_eq (U : Matrix (Fin m) (Fin m) ℝ) (c w : Fin m → ℝ) (t : ℝ≥0) :
    ∑ j, c j * (edgeLengthCDF U t j * w j) =
      (∑ j, c j * w j) + (-stageTwo c w) (NormedSpace.exp ((t : ℝ) • U)) := by
  simp only [edgeLengthCDF, stageTwo, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem stageTwo_coeff (U U' : Matrix (Fin m) (Fin m) ℝ) (c w c' w' : Fin m → ℝ)
    (h : ∀ t : ℝ≥0, ∑ j, c j * (edgeLengthCDF U t j * w j) =
      ∑ j, c' j * (edgeLengthCDF U' t j * w' j)) {k : ℕ} (hk : 0 < k) :
    stageTwo c w (U ^ k) = stageTwo c' w' (U' ^ k) := by
  have := coeff_eq_of_eqOn U U' (-stageTwo c w) (-stageTwo c' w') (∑ j, c j * w j)
    (∑ j, c' j * w' j) (fun t ht => (sum_cdf_eq U c w ⟨t, ht⟩).symm.trans
      ((h ⟨t, ht⟩).trans (sum_cdf_eq U' c' w' ⟨t, ht⟩))) hk
  simpa using this

/-- Simultaneous diagonalization: the core uniqueness step. -/
private theorem exists_perm_of_quadratic_eq (lam : Fin m → ℝ) (hlam : Function.Injective lam)
    (ω : ℝ)
    (c c' d' : Fin m → ℝ) (v v' : ℕ → Fin m → ℝ) (hc : ∀ j, c j ≠ 0)
    (hV : (Matrix.of fun k j : Fin m => v (k.val + 1) j).det ≠ 0)
    (h1 : ∀ k l, 0 < k → 0 < l →
      ∑ j, c j * v k j * v l j = ∑ j, c' j * v' k j * v' l j)
    (h2 : ∀ k l, 0 < k → 0 < l →
      ∑ j, ((ω - 2 * lam j) * c j) * v k j * v l j = ∑ j, d' j * v' k j * v' l j) :
    ∃ (τ : Equiv.Perm (Fin m)) (n : Fin m → ℝ), (∀ j, n j ≠ 0) ∧
      ∀ k, 0 < k → ∀ j, v' k j = n j * v k (τ j) := by
  classical
  set V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j : Fin m => v (k.val + 1) j with hVdef
  set V' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j : Fin m => v' (k.val + 1) j with hV'def
  -- the two quadratic identities in matrix form
  have hq1 : V * diagonal c * Vᵀ = V' * diagonal c' * V'ᵀ := by
    ext k l
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hVdef, hV'def, Matrix.of_apply]
    have := h1 (k.val + 1) (l.val + 1) k.val.succ_pos l.val.succ_pos
    convert this using 2 <;> ring
  have hq2 : V * diagonal (fun j => (ω - 2 * lam j) * c j) * Vᵀ = V' * diagonal d' * V'ᵀ := by
    ext k l
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hVdef, hV'def, Matrix.of_apply]
    have := h2 (k.val + 1) (l.val + 1) k.val.succ_pos l.val.succ_pos
    convert this using 2 <;> ring
  -- determinants
  have hdetC : (diagonal c).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hc j
  have hdet1 : (V' * diagonal c' * V'ᵀ).det ≠ 0 := by
    rw [← hq1, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hV hdetC) hV
  have hV' : V'.det ≠ 0 := by
    intro h0; apply hdet1; rw [det_mul, det_mul, h0]; simp
  have hc' : ∀ j, c' j ≠ 0 := by
    intro j h0; apply hdet1
    rw [det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ j) h0]; simp
  have hVu : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hV)
  have hVtu : IsUnit Vᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hV)
  set N : Matrix (Fin m) (Fin m) ℝ := V⁻¹ * V' with hNdef
  have hVN : V * N = V' := by
    rw [hNdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV),
      Matrix.one_mul]
  have hN : N.det ≠ 0 := by
    rw [hNdef, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hV) hV'
  have hNtu : IsUnit Nᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hN)
  -- cancel V
  have cancelV : ∀ X Y : Matrix (Fin m) (Fin m) ℝ, V * X * Vᵀ = V * Y * Vᵀ → X = Y := by
    intro X Y h
    exact hVu.mul_left_cancel (hVtu.mul_right_cancel h)
  have hC1 : diagonal c = N * diagonal c' * Nᵀ := by
    apply cancelV
    rw [hq1, ← hVN, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hC2 : diagonal (fun j => (ω - 2 * lam j) * c j) = N * diagonal d' * Nᵀ := by
    apply cancelV
    rw [hq2, ← hVN, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  -- the commutation relation
  have hcomm : diagonal (fun i => ω - 2 * lam i) * N * diagonal c' = N * diagonal d' := by
    apply hNtu.mul_right_cancel
    rw [← hC2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc N, ← hC1,
      diagonal_mul_diagonal]
  have hentry : ∀ i j, (ω - 2 * lam i) * N i j * c' j = N i j * d' j := by
    intro i j
    have := congrFun (congrFun hcomm i) j
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using this
  have huniq : ∀ i i' j, N i j ≠ 0 → N i' j ≠ 0 → i = i' := by
    intro i i' j hi hi'
    have e1 := hentry i j
    have e2 := hentry i' j
    have k1 : (ω - 2 * lam i) * c' j = d' j := by
      apply mul_left_cancel₀ hi; linear_combination e1
    have k2 : (ω - 2 * lam i') * c' j = d' j := by
      apply mul_left_cancel₀ hi'; linear_combination e2
    have : lam i = lam i' := by
      have h3 : (lam i - lam i') * c' j = 0 := by linear_combination (-(1:ℝ)/2) * (k1 - k2)
      have := (mul_eq_zero.mp h3).resolve_right (hc' j)
      linarith
    exact hlam this
  have hcol : ∀ j, ∃ i, N i j ≠ 0 := by
    intro j
    by_contra hz
    simp only [not_exists, ne_eq, not_not] at hz
    exact hN (Matrix.det_eq_zero_of_column_eq_zero j hz)
  choose τ hτ using hcol
  have hsupp : ∀ i j, N i j ≠ 0 → i = τ j := fun i j h => huniq i (τ j) j h (hτ j)
  have hinj : Function.Injective τ := by
    intro j j' hjj
    by_contra hne
    have hinv := Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hN)
    have hsum : ∀ a b, (N⁻¹ * N) a b = N⁻¹ a (τ b) * N (τ b) b := by
      intro a b
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single (τ b) (fun l _ hl => ?_) (by simp)
      have : N l b = 0 := by
        by_contra h0; exact hl (hsupp l b h0)
      rw [this, mul_zero]
    have e1 := hsum j j
    have e2 := hsum j j'
    rw [hinv, Matrix.one_apply_eq] at e1
    rw [hinv, Matrix.one_apply_ne hne, ← hjj] at e2
    have : N⁻¹ j (τ j) = 0 :=
      (mul_eq_zero.mp e2.symm).resolve_right (by rw [hjj]; exact hτ j')
    rw [this, zero_mul] at e1
    exact one_ne_zero e1
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ j, σ j = τ j := fun j => rfl
  refine ⟨σ, fun j => N (τ j) j, fun j => hτ j, ?_⟩
  -- relation on the first m orders
  have hlow : ∀ (k : Fin m) j, v' (k.val + 1) j = N (τ j) j * v (k.val + 1) (τ j) := by
    intro k j
    have := congrFun (congrFun hVN k) j
    rw [Matrix.mul_apply] at this
    rw [Finset.sum_eq_single (τ j) (fun l _ hl => by
      have : N l j = 0 := by by_contra h0; exact hl (hsupp l j h0)
      rw [this, mul_zero]) (by simp)] at this
    simp only [hVdef, hV'def, Matrix.of_apply] at this
    rw [← this]; ring
  -- the diagonal relation
  have hdiag : ∀ j, c (τ j) = N (τ j) j * c' j * N (τ j) j := by
    intro j
    have := congrFun (congrFun hC1 (τ j)) (τ j)
    rw [diagonal_apply_eq, Matrix.mul_apply] at this
    rw [this, Finset.sum_eq_single j (fun l _ hl => by
      have : N (τ j) l = 0 := by
        by_contra h0; exact hl (hinj (hsupp _ l h0).symm)
      simp [Matrix.mul_diagonal, Matrix.transpose_apply, this]) (by simp)]
    simp [Matrix.mul_diagonal, Matrix.transpose_apply]
  -- all orders
  intro k hk j
  set y : Fin m → ℝ := fun i =>
    c i * v k i - c' (σ.symm i) * N (τ (σ.symm i)) (σ.symm i) * v' k (σ.symm i) with hy
  have hVy : V *ᵥ y = 0 := by
    funext l
    simp only [Matrix.mulVec, dotProduct, hVdef, Matrix.of_apply, hy, Pi.zero_apply]
    have e := h1 k (l.val + 1) hk l.val.succ_pos
    have r : ∑ i, v (l.val + 1) i * (c' (σ.symm i) * N (τ (σ.symm i)) (σ.symm i) *
        v' k (σ.symm i)) = ∑ j, c' j * v' k j * v' (l.val + 1) j := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Equiv.symm_apply_apply]
      simp only [hσ, hlow l j]
      ring
    simp only [mul_sub, Finset.sum_sub_distrib, r, ← e]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hy0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hV hVy) (σ j)
  simp only [hy, Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at hy0
  simp only [hσ] at hy0
  rw [hdiag j] at hy0
  have hn := hτ j
  have hcj := hc' j
  have : N (τ j) j * c' j * (N (τ j) j * v k (τ j) - v' k j) = 0 := by
    linear_combination hy0
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (mul_ne_zero hn hcj)
  · change v' k j = N (τ j) j * v k (τ j)
    linarith

private theorem mulVec_pow_succ (U : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (x : Fin m → ℝ) :
    (U ^ (k + 1)) *ᵥ x = U *ᵥ ((U ^ k) *ᵥ x) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

private theorem sub_diagonal_mulVec_one (rates : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (hS_rows : ∀ i, ∑ j, S i j = 0) : (S - diagonal rates) *ᵥ (fun _ => 1) = -rates := by
  funext i
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.neg_apply]
  simp only [Matrix.mulVec, dotProduct, mul_one, hS_rows]
  ring

private theorem perm_of_rel (rates rates' : Fin m → ℝ) (S S' : Matrix (Fin m) (Fin m) ℝ)
    (hS_rows : ∀ i, ∑ j, S i j = 0) (hS'_rows : ∀ i, ∑ j, S' i j = 0)
    (hV : (Matrix.of fun k j : Fin m =>
      ((S - diagonal rates) ^ (k.val + 1) *ᵥ fun _ => 1) j).det ≠ 0)
    (hU' : (S' - diagonal rates').det ≠ 0)
    (τ : Equiv.Perm (Fin m)) (n : Fin m → ℝ)
    (hrel : ∀ k, 0 < k → ∀ j, ((S' - diagonal rates') ^ k *ᵥ fun _ => 1) j =
      n j * ((S - diagonal rates) ^ k *ᵥ fun _ => 1) (τ j)) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, rates' i = rates (σ i)) ∧ ∀ i j, S' i j = S (σ i) (σ j) := by
  classical
  set U := S - diagonal rates with hUdef
  set U' := S' - diagonal rates' with hU'def
  set one : Fin m → ℝ := fun _ => 1 with hone
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i => if i = τ j then n j else 0 with hM
  have hMv : ∀ x : Fin m → ℝ, M *ᵥ x = fun j => n j * x (τ j) := by
    intro x
    funext j
    simp [hM, Matrix.mulVec, dotProduct, ite_mul]
  have hrelv : ∀ k, 0 < k → U' ^ k *ᵥ one = M *ᵥ (U ^ k *ᵥ one) := by
    intro k hk
    rw [hMv]
    funext j
    exact hrel k hk j
  have hcommute : U' * M = M * U := by
    have hX : (U' * M - M * U) *
        (Matrix.of fun k j : Fin m => (U ^ (k.val + 1) *ᵥ one) j)ᵀ = 0 := by
      ext i k
      have a1 : U' *ᵥ (M *ᵥ (U ^ (k.val + 1) *ᵥ one)) = U' ^ (k.val + 2) *ᵥ one := by
        rw [← hrelv (k.val + 1) (by omega), ← mulVec_pow_succ]
      have a2 : M *ᵥ (U *ᵥ (U ^ (k.val + 1) *ᵥ one)) = U' ^ (k.val + 2) *ᵥ one := by
        rw [← mulVec_pow_succ, ← hrelv (k.val + 2) (by omega)]
      have e : (U' * M - M * U) *ᵥ (U ^ (k.val + 1) *ᵥ one) = 0 := by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, a1, a2, sub_self]
      have := congrFun e i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
    have hVtu : IsUnit (Matrix.of fun k j : Fin m => (U ^ (k.val + 1) *ᵥ one) j)ᵀ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by
        rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hV)
    have : U' * M - M * U = 0 := hVtu.mul_right_cancel (by rw [hX, Matrix.zero_mul])
    exact sub_eq_zero.mp this
  have hv1 : U *ᵥ one = -rates := sub_diagonal_mulVec_one rates S hS_rows
  have hv1' : U' *ᵥ one = -rates' := sub_diagonal_mulVec_one rates' S' hS'_rows
  have hrates : ∀ j, rates' j = n j * rates (τ j) := by
    intro j
    have := hrel 1 one_pos j
    rw [pow_one, pow_one] at this
    have e1 := congrFun hv1' j
    have e2 := congrFun hv1 (τ j)
    simp only [Pi.neg_apply] at e1 e2
    rw [e1, e2] at this
    linarith
  have hn1 : ∀ j, n j = 1 := by
    have h1v : M *ᵥ (U *ᵥ one) = U' *ᵥ one := by
      have := hrelv 1 one_pos
      rw [pow_one, pow_one] at this
      exact this.symm
    have e : U' *ᵥ (M *ᵥ one - one) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hcommute, ← Matrix.mulVec_mulVec, h1v,
        sub_self]
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hU' e
    intro j
    have hj := congrFun h0 j
    rw [Pi.sub_apply, hMv] at hj
    simpa [hone, sub_eq_zero] using hj
  refine ⟨τ, fun i => by rw [hrates i, hn1 i, one_mul], fun i j => ?_⟩
  have hentry := congrFun (congrFun hcommute i) (τ j)
  rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
  simp only [hM, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul, τ.injective.eq_iff,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hn1, mul_one,
    one_mul] at hentry
  have eS' : S' i j = U' i j + diagonal rates' i j := by
    rw [hU'def, Matrix.sub_apply]; ring
  have eS : S (τ i) (τ j) = U (τ i) (τ j) + diagonal rates (τ i) (τ j) := by
    rw [hUdef, Matrix.sub_apply]; ring
  rw [eS', eS, hentry]
  simp only [diagonal_apply, τ.injective.eq_iff, hrates i, hn1 i, one_mul]

end Proof

/-- **Identifiability of the multitype pure-birth model from the three-edge CDF.** Fix a finite
set of `m` types. Suppose all speciation rates are positive and pairwise distinct, all
off-diagonal switching rates are positive, the switching generator has zero row sums, the matrix
with columns `1, U 1, …, U^(m - 1) 1`, for `U = S - diag(λ)`, is nonsingular, and the positive
vector `u` is a left eigenvector of `A = S + diag(λ)`. Let `λ'` and `S'` be speciation rates and
a switching generator for the same type count, with positive speciation rates, positive
off-diagonal switching rates and zero row sums, and let `u'` be any vector. If `nodeCDF λ S u`
and `nodeCDF λ' S' u'` agree at all nonnegative times, then `λ` and `S` agree with `λ'` and `S'`
under one permutation of type labels.

Source: introduced here, as `identifiable_of_generic` without the normalization of `u`, the
positivity of `m` and the conditions on `u'`, for the identifiability theorem of D. Dragomir,
E. S. Allman and J. A. Rhodes, "Parameter Identifiability of a Multitype Pure-Birth Model of
Speciation", Journal of Computational Biology 30 (2023), 277–292,
https://doi.org/10.1089/cmb.2022.0330; arXiv:2206.09057, Theorem 5.6. -/
public theorem identifiable_of_nodeCDF_eq {m : ℕ}
    (rates rates' : Fin m → ℝ) (S S' : Matrix (Fin m) (Fin m) ℝ)
    (u u' : Fin m → ℝ)
    (h_rates_pos : ∀ i, 0 < rates i) (hS_pos : ∀ i j, i ≠ j → 0 < S i j)
    (hS_rows : ∀ i, ∑ j, S i j = 0)
    (h_rates_distinct : Function.Injective rates)
    (hK : (krylovMatrix (S - Matrix.diagonal rates)).det ≠ 0)
    (hu_pos : ∀ i, 0 < u i)
    (hu_eigen : ∃ ω : ℝ, Matrix.vecMul u (S + Matrix.diagonal rates) = ω • u)
    (h_rates'_pos : ∀ i, 0 < rates' i) (hS'_pos : ∀ i j, i ≠ j → 0 < S' i j)
    (hS'_rows : ∀ i, ∑ j, S' i j = 0)
    (hG : ∀ t₀ t₁ t₂ : ℝ≥0, nodeCDF rates S u t₀ t₁ t₂ = nodeCDF rates' S' u' t₀ t₁ t₂) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i, rates' i = rates (σ i)) ∧ (∀ i j, S' i j = S (σ i) (σ j)) := by
  classical
  obtain ⟨ω, hω⟩ := hu_eigen
  have hUdet := det_sub_diagonal_ne_zero rates S h_rates_pos hS_pos hS_rows
  have hU'det := det_sub_diagonal_ne_zero rates' S' h_rates'_pos hS'_pos hS'_rows
  set U := S - diagonal rates with hUdef
  set U' := S' - diagonal rates' with hU'def
  set M := U⁻¹ * diagonal rates with hMdef
  set M' := U'⁻¹ * diagonal rates' with hM'def
  set c : ℕ → Fin m → ℝ := fun n j => ∑ i, u i * (U ^ n * M) i j with hcdef
  set c' : ℕ → Fin m → ℝ := fun n j => ∑ i, u' i * (U' ^ n * M') i j with hc'def
  set v : ℕ → Fin m → ℝ := fun k => U ^ k *ᵥ fun _ => 1 with hvdef
  set v' : ℕ → Fin m → ℝ := fun k => U' ^ k *ᵥ fun _ => 1 with hv'def
  -- the first variable
  have s1 : ∀ n, 0 < n → ∀ t₁ t₂ : ℝ≥0,
      ∑ j, c n j * (edgeLengthCDF U t₁ j * edgeLengthCDF U t₂ j) =
        ∑ j, c' n j * (edgeLengthCDF U' t₁ j * edgeLengthCDF U' t₂ j) := by
    intro n hn t₁ t₂
    have := coeff_eq_of_eqOn U U'
      (stageOne u M fun j => edgeLengthCDF U t₁ j * edgeLengthCDF U t₂ j)
      (stageOne u' M' fun j => edgeLengthCDF U' t₁ j * edgeLengthCDF U' t₂ j) _ _
      (fun t ht => (nodeCDF_eq_stageOne rates S u ⟨t, ht⟩ t₁ t₂).symm.trans
        ((hG ⟨t, ht⟩ t₁ t₂).trans (nodeCDF_eq_stageOne rates' S' u' ⟨t, ht⟩ t₁ t₂))) hn
    rw [stageOne_apply, stageOne_apply] at this
    exact this
  -- the second variable
  have s2 : ∀ n, 0 < n → ∀ (t₂ : ℝ≥0) k, 0 < k →
      ∑ j, c n j * (edgeLengthCDF U t₂ j * v k j) =
        ∑ j, c' n j * (edgeLengthCDF U' t₂ j * v' k j) := by
    intro n hn t₂ k hk
    have := stageTwo_coeff U U' (c n) (fun j => edgeLengthCDF U t₂ j) (c' n)
      (fun j => edgeLengthCDF U' t₂ j) (fun t₁ => s1 n hn t₁ t₂) hk
    simp only [stageTwo, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp only [hvdef, hv'def, ← mul_assoc]
    exact this
  -- the third variable
  have R : ∀ n, 0 < n → ∀ k l, 0 < k → 0 < l →
      ∑ j, c n j * v k j * v l j = ∑ j, c' n j * v' k j * v' l j := by
    intro n hn k l hk hl
    have := stageTwo_coeff U U' (c n) (v k) (c' n) (v' k) (fun t₂ => s2 n hn t₂ k hk) hl
    simpa only [stageTwo, LinearMap.coe_mk, AddHom.coe_mk] using this
  -- the coefficients of the model
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hUdet)
  have hc1 : ∀ j, c 1 j = u j * rates j := by
    intro j
    simp only [hcdef, pow_one, hMdef, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hvm : ∀ j, ∑ i, u i * U i j = ω * u j - 2 * (u j * rates j) := by
    intro j
    have e1 : ∑ i, u i * U i j =
        (u ᵥ* (S + diagonal rates)) j - 2 * (u ᵥ* diagonal rates) j := by
      simp only [hUdef, Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.add_apply, mul_sub,
        mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [e1, hω]
    simp [Matrix.vecMul_diagonal]
  have hc2 : ∀ j, c 2 j = (ω - 2 * rates j) * c 1 j := by
    intro j
    rw [hc1]
    have e : U ^ 2 * M = U * diagonal rates := by
      rw [hMdef, pow_two, Matrix.mul_assoc U U, ← Matrix.mul_assoc U U⁻¹, hUU, Matrix.one_mul]
    simp only [hcdef, e, Matrix.mul_diagonal, ← mul_assoc, ← Finset.sum_mul, hvm]
    ring
  have hV : (Matrix.of fun k j : Fin m => v (k.val + 1) j).det ≠ 0 := by
    have e : (Matrix.of fun k j : Fin m => v (k.val + 1) j) = (U * krylovMatrix U)ᵀ := by
      ext k j
      simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.mul_apply, krylovMatrix,
        Matrix.allOnesKrylov, hvdef,
        mulVec_pow_succ]
      simp [Matrix.mulVec, dotProduct]
    rw [e, det_transpose, det_mul]
    exact mul_ne_zero hUdet hK
  obtain ⟨τ, n, -, hrel⟩ := exists_perm_of_quadratic_eq rates h_rates_distinct ω (c 1) (c' 1)
    (c' 2) v v' (fun j => by rw [hc1]; exact mul_ne_zero (hu_pos j).ne' (h_rates_pos j).ne')
    hV (R 1 one_pos) (fun k l hk hl => by
      have := R 2 two_pos k l hk hl
      simpa only [hc2] using this)
  exact perm_of_rel rates rates' S S' hS_rows hS'_rows hV hU'det τ n hrel

/-- **Generic identifiability of the multitype pure-birth tree model.** Fix a finite nonempty
set of `m` types. Suppose all speciation rates are positive and pairwise distinct, all
off-diagonal switching rates are positive, the switching generator has zero row sums,
and the matrix with columns `1, U 1, …, U^(m - 1) 1`, for `U = S - diag(λ)`, is nonsingular.
Then equality of the limiting three-edge CDFs implies that both `λ` and `S` agree under
one permutation of type labels. The comparison model has the same type count and positive
speciation and off-diagonal switching rates; no distinctness or Krylov nonsingularity is
assumed for it.

The frequency vectors are positive, sum to one, and are left eigenvectors of
`A = S + diag(λ)` (respectively of the comparison matrix). Positivity selects the leading
eigenvector uniquely under the switching assumptions, as in Lemma 4.4 of the source.
The root-type distribution does not enter the limiting CDF and is not identified.
Nonnegative real times specify the full CDF on its support.

The proof uses neither `0 < m`, nor the normalization of `u`, nor the conditions on `u'`; they
are kept as the source states them, and `identifiable_of_nodeCDF_eq` is the result without
them.

Source: D. Dragomir, E. S. Allman and J. A. Rhodes, "Parameter Identifiability of a Multitype
Pure-Birth Model of Speciation", Journal of Computational Biology 30 (2023), 277–292,
https://doi.org/10.1089/cmb.2022.0330; arXiv:2206.09057, Theorem 5.6, with Propositions
3.3–3.4, Lemma 4.4 and Lemma 5.3. -/
public theorem identifiable_of_generic {m : ℕ} (_hm : 0 < m)
    (rates rates' : Fin m → ℝ) (S S' : Matrix (Fin m) (Fin m) ℝ)
    (u u' : Fin m → ℝ)
    (h_rates_pos : ∀ i, 0 < rates i) (hS_pos : ∀ i j, i ≠ j → 0 < S i j)
    (hS_rows : ∀ i, ∑ j, S i j = 0)
    (h_rates_distinct : Function.Injective rates)
    (hK : (krylovMatrix (S - Matrix.diagonal rates)).det ≠ 0)
    (hu_pos : ∀ i, 0 < u i) (_hu_sum : ∑ i, u i = 1)
    (hu_eigen : ∃ ω : ℝ, Matrix.vecMul u (S + Matrix.diagonal rates) = ω • u)
    (h_rates'_pos : ∀ i, 0 < rates' i) (hS'_pos : ∀ i j, i ≠ j → 0 < S' i j)
    (hS'_rows : ∀ i, ∑ j, S' i j = 0)
    (_hu'_pos : ∀ i, 0 < u' i) (_hu'_sum : ∑ i, u' i = 1)
    (_hu'_eigen : ∃ ω' : ℝ, Matrix.vecMul u' (S' + Matrix.diagonal rates') = ω' • u')
    (hG : ∀ t₀ t₁ t₂ : ℝ≥0, nodeCDF rates S u t₀ t₁ t₂ = nodeCDF rates' S' u' t₀ t₁ t₂) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i, rates' i = rates (σ i)) ∧ (∀ i j, S' i j = S (σ i) (σ j)) :=
  identifiable_of_nodeCDF_eq rates rates' S S' u u' h_rates_pos hS_pos hS_rows h_rates_distinct hK
    hu_pos hu_eigen h_rates'_pos hS'_pos hS'_rows hG

end WantedExt.Biology.MultitypePureBirthIdentifiabilityWanted
