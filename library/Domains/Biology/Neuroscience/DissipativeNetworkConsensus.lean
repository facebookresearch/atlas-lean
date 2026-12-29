/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.CoupledLimitCycleSynchronization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix

/-!
# Consensus and the characterization of dissipative networks

For $N + 1$ coupled oscillators, the network matrix $\mathbf{D}$ is dissipative when the
first-difference matrix $\mathbf{S}$ conjugates it to a matrix $\hat{\mathbf{D}}$ with
$\mathbf{S}\mathbf{D} = \hat{\mathbf{D}}\mathbf{S}$ and $y^T \hat{\mathbf{D}} y < 0$ for all
$y \ne 0$. The synchronization theorem for coupled limit cycles under such a network is proved
in `Domains.Biology.Neuroscience.CoupledLimitCycleSynchronization`. This file proves two related
results: a dissipative network synchronizes the linear system $\dot x = \mathbf{D} x$ from every
initial condition, and, when the kernel of $\mathbf{D}$ is spanned by the vector of ones,
$\mathbf{D}$ is dissipative exactly when $\mathbf{D} = \mathbf{Q}\mathbf{S}^T\mathbf{S}$ for a
matrix $\mathbf{Q}$ with negative definite symmetric part. The example of the radially symmetric
oscillator coupled through a positive semidefinite matrix is not formalized.

## Main results

* `tendsto_sub_of_dissipative`: a dissipative network synchronizes the linear system.
* `dissipative_iff_eq_mul_transpose_mul`: the factorization criterion for dissipativity.

## Conventions

* $\mathbf{S}$ is `firstDifference N`; the symmetric part of $\mathbf{Q}$ is `symmetricPart Q`.
* A matrix `M` is negative definite when `y ⬝ᵥ (M *ᵥ y) < 0` for `y ≠ 0`.
* A solution of $\dot x = \mathbf{D} x$ is `x` with `HasDerivAt x (D *ᵥ x t) t` for `t ≥ 0`.
* The kernel of $\mathbf{D}$ is `LinearMap.ker (Matrix.toLin' D)`.

## References

* [Georgi S. Medvedev, *Synchronization of Coupled Limit Cycles* (Lemma 2.1, Assumption 2.2,
  Lemma 2.3, Definitions 2.4, 2.5 and 2.7, Assumption 2.9, Theorem 2.10, Corollary 3.1, and
  Theorems 3.3 and 3.4 (Section 3, discussion and examples); proof in
  Section 4)][medvedev2011synchronization] (not read; unverified)
-/

public section

namespace Domains.Biology.Neuroscience.DissipativeNetworkConsensus

open Matrix Filter Topology Set
open WantedExt.Biology.CoupledLimitCycleSynchronizationWanted (firstDifference symmetricPart)

/-- A negative definite quadratic form is bounded above by a negative multiple of the sum of
squares. -/
private theorem exists_quadratic_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (M *ᵥ y) < 0) :
    ∃ κ > 0, ∀ y : Fin N → ℝ, y ⬝ᵥ (M *ᵥ y) ≤ -κ * (y ⬝ᵥ y) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, one_pos, fun y => by simp [dotProduct]⟩
  have hcont : Continuous fun y : Fin N → ℝ => y ⬝ᵥ (M *ᵥ y) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hne : (Metric.sphere (0 : Fin N → ℝ) 1).Nonempty :=
    ⟨Pi.single ⟨0, hN⟩ 1, by rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : Fin N → ℝ) 1).exists_isMaxOn hne
    hcont.continuousOn
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  set m := z ⬝ᵥ (M *ᵥ z) with hm
  have hmneg : m < 0 := hM z hz0
  refine ⟨-m / N, div_pos (neg_pos.2 hmneg) (by exact_mod_cast hN), fun y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  set w := ‖y‖⁻¹ • y with hw
  have hwS : w ∈ Metric.sphere (0 : Fin N → ℝ) 1 := by
    simp [hw, norm_smul, hny.ne']
  have hqw : w ⬝ᵥ (M *ᵥ w) ≤ m := hmax hwS
  have hqy : y ⬝ᵥ (M *ᵥ y) = ‖y‖ ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    simp only [hw, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hyy : y ⬝ᵥ y ≤ N * ‖y‖ ^ 2 := by
    calc y ⬝ᵥ y = ∑ i, y i ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _i : Fin N, ‖y‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := norm_le_pi_norm y i
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_nonneg (y i), sq_abs (y i)]
      _ = N * ‖y‖ ^ 2 := by simp
  rw [hqy]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc ‖y‖ ^ 2 * (w ⬝ᵥ (M *ᵥ w)) ≤ ‖y‖ ^ 2 * m :=
        mul_le_mul_of_nonneg_left hqw (by positivity)
    _ ≤ -(-m / N) * (y ⬝ᵥ y) := by
        rw [neg_div, neg_neg, div_mul_eq_mul_div, le_div_iff₀ hNpos]
        nlinarith

/-- The first-difference matrix takes the differences of consecutive coordinates. -/
private theorem firstDifference_mulVec {N : ℕ} (x : Fin (N + 1) → ℝ) (k : Fin N) :
    (firstDifference N *ᵥ x) k = x k.succ - x k.castSucc := by
  have h : ∀ j, firstDifference N k j =
      (if j = k.succ then 1 else 0) - (if j = k.castSucc then 1 else 0) := by
    intro j
    have hne : k.succ ≠ k.castSucc := (Fin.castSucc_lt_succ (i := k)).ne'
    simp only [firstDifference]
    split_ifs with h1 h2 h2 <;> simp_all
  simp only [mulVec, dotProduct, h, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Consensus in a dissipative network.** Let $\mathbf{D}$ be a real
$(N + 1) \times (N + 1)$ matrix whose kernel is spanned by the vector of ones, and let
$\mathbf{S}$ be the first-difference matrix, $(\mathbf{S} x)_i = x_{i+1} - x_i$. Suppose
that $\mathbf{D}$ is dissipative: there is a real $N \times N$ matrix $\hat{\mathbf{D}}$
with $\mathbf{S}\mathbf{D} = \hat{\mathbf{D}}\mathbf{S}$ and $y^T \hat{\mathbf{D}} y < 0$ for
all $y \ne 0$. Then the linear system $\dot x = \mathbf{D} x$ synchronizes from every initial
condition: for every map $x \colon \mathbb{R} \to \mathbb{R}^{N+1}$ with derivative
$\mathbf{D} x(t)$ at each $t \ge 0$ and all indices $i$ and $j$, $x_i(t) - x_j(t) \to 0$ as
$t \to \infty$. The proof does not use the kernel assumption; it is kept because the page states
both results under it.

Source: as stated on the repository page *Synchronization of coupled limit cycles under separable
dissipative coupling*
(`synchronization-of-coupled-limit-cycles-under-separable-dissipative-coupling.md` under
`graph/roadmap/Biology/mathematical-neuroscience/coupled-oscillators`), which credits
[Georgi S. Medvedev, *Synchronization of Coupled Limit Cycles* (Lemma 2.1, Assumption 2.2,
Lemma 2.3, Definitions 2.4, 2.5 and 2.7, Assumption 2.9, Theorem 2.10, Corollary 3.1, and
Theorems 3.3 and 3.4 (Section 3, discussion and examples); proof in
Section 4)][medvedev2011synchronization] (not read; unverified). -/
theorem tendsto_sub_of_dissipative {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (_hKernel : LinearMap.ker (Matrix.toLin' D) =
      Submodule.span ℝ {fun _ : Fin (N + 1) => (1 : ℝ)})
    (Dhat : Matrix (Fin N) (Fin N) ℝ)
    (hReduction : firstDifference N * D = Dhat * firstDifference N)
    (hDissipative : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (Dhat *ᵥ y) < 0)
    (x : ℝ → Fin (N + 1) → ℝ) (hx : ∀ t, 0 ≤ t → HasDerivAt x (D *ᵥ x t) t)
    (i j : Fin (N + 1)) :
    Tendsto (fun t => x t i - x t j) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hq⟩ := exists_quadratic_le hDissipative
  set y : ℝ → Fin N → ℝ := fun t => firstDifference N *ᵥ x t with hydef
  -- The differences solve the reduced system `y' = D̂ y`.
  have hy : ∀ t, 0 ≤ t → HasDerivAt y (Dhat *ᵥ y t) t := by
    intro t ht
    have h2 : firstDifference N *ᵥ (D *ᵥ x t) = Dhat *ᵥ y t := by
      simp only [hydef, mulVec_mulVec, hReduction]
    rw [← h2]
    refine hasDerivAt_pi.2 fun k => ?_
    have h := HasDerivAt.sum (u := Finset.univ) fun l _ =>
      (hasDerivAt_pi.1 (hx t ht) l).const_mul (firstDifference N k l)
    convert h using 1
    · ext s
      simp [hydef, mulVec, dotProduct]
    · simp [mulVec, dotProduct]
  -- Their energy `E = y ⬝ᵥ y` decays exponentially.
  set E : ℝ → ℝ := fun t => y t ⬝ᵥ y t with hEdef
  have hE : ∀ t, 0 ≤ t → HasDerivAt E (2 * (y t ⬝ᵥ (Dhat *ᵥ y t))) t := by
    intro t ht
    have hk := fun k => hasDerivAt_pi.1 (hy t ht) k
    have h := HasDerivAt.sum (u := Finset.univ) fun k _ => (hk k).mul (hk k)
    convert h using 1
    · ext s
      simp [hEdef, dotProduct]
    · simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have hbound : ∀ T, 0 ≤ T → E T ≤ E 0 * Real.exp (-(2 * κ) * T) := by
    intro T hT
    have hcont : ContinuousOn E (Icc 0 T) := fun t ht =>
      (hE t ht.1).continuousAt.continuousWithinAt
    have h := le_gronwallBound_of_liminf_deriv_right_le (f := E)
      (f' := fun t => 2 * (y t ⬝ᵥ (Dhat *ᵥ y t))) (δ := E 0) (K := -(2 * κ)) (ε := 0)
      hcont (fun t ht r hr => by
        have := (hE t ht.1).hasDerivWithinAt.liminf_right_slope_le hr
        simpa [slope_def_field, div_eq_inv_mul] using this)
      le_rfl (fun t ht => by
        have := hq (y t)
        simp only [hEdef]
        nlinarith) T ⟨hT, le_rfl⟩
    simpa [gronwallBound_ε0] using h
  have hE0 : Tendsto (fun t => E 0 * Real.exp (-(2 * κ) * t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * κ by positivity))
    have h' := h.const_mul (E 0)
    simp only [mul_zero] at h'
    refine h'.congr fun t => ?_
    simp [Function.comp, neg_mul]
  -- Each difference tends to zero.
  have hyk : ∀ k, Tendsto (fun t => y t k) atTop (𝓝 0) := by
    intro k
    have hsq : Tendsto (fun t => y t k ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE0
        (Eventually.of_forall fun t => sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      refine le_trans ?_ (hbound t ht)
      have : y t k ^ 2 ≤ ∑ l, y t l ^ 2 :=
        Finset.single_le_sum (f := fun l => y t l ^ 2) (fun l _ => sq_nonneg _)
          (Finset.mem_univ k)
      simpa [hEdef, dotProduct, sq] using this
    have habs := hsq.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at habs
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  -- Telescoping the consecutive differences.
  have h0 : ∀ i : Fin (N + 1), Tendsto (fun t => x t i - x t 0) atTop (𝓝 0) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ k ih =>
      have h := (hyk k).add ih
      rw [zero_add] at h
      refine h.congr fun t => ?_
      simp only [hydef, firstDifference_mulVec]
      ring
  have h := (h0 i).sub (h0 j)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  ring

/-- The first difference of a constant vector vanishes. -/
private theorem firstDifference_mulVec_const {N : ℕ} (c : ℝ) :
    firstDifference N *ᵥ (fun _ => c) = 0 := by
  ext k
  simp [firstDifference_mulVec]

/-- The transpose of the first-difference matrix is injective: the first-difference matrix sends
the step vectors to the unit vectors. -/
private theorem transpose_firstDifference_injective {N : ℕ} {y : Fin N → ℝ}
    (hy : (firstDifference N)ᵀ *ᵥ y = 0) : y = 0 := by
  ext i
  set e : Fin (N + 1) → ℝ := fun j => if i.val < j.val then 1 else 0 with he
  have hSe : firstDifference N *ᵥ e = Pi.single i 1 := by
    ext k
    rw [firstDifference_mulVec]
    simp only [he, Fin.val_succ, Fin.val_castSucc]
    rcases lt_trichotomy k.val i.val with h | h | h
    · have hk : k ≠ i := fun hk => by simp [hk] at h
      rw [Pi.single_eq_of_ne hk]
      split_ifs <;> first | omega | simp
    · have hk : k = i := Fin.ext h
      subst hk
      simp
    · have hk : k ≠ i := fun hk => by simp [hk] at h
      rw [Pi.single_eq_of_ne hk]
      split_ifs <;> first | omega | simp
  have h1 : y ⬝ᵥ (firstDifference N *ᵥ e) = y i := by
    rw [hSe]
    simp
  rw [dotProduct_mulVec, ← mulVec_transpose, hy, zero_dotProduct] at h1
  simp [← h1]

/-- The quadratic form of the symmetric part is the quadratic form of the matrix. -/
private theorem dotProduct_symmetricPart_mulVec {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : w ⬝ᵥ (symmetricPart Q *ᵥ w) = w ⬝ᵥ (Q *ᵥ w) := by
  have h : w ⬝ᵥ (Qᵀ *ᵥ w) = w ⬝ᵥ (Q *ᵥ w) := by
    rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  simp only [symmetricPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h,
    smul_eq_mul]
  ring

/-- The partial-sum matrix, `(R y)_j = ∑_{k < j} y_k`. -/
private def partialSums (N : ℕ) : Matrix (Fin (N + 1)) (Fin N) ℝ :=
  Matrix.of fun j k => if k.val < j.val then 1 else 0

/-- The partial-sum matrix is a right inverse of the first-difference matrix. -/
private theorem firstDifference_mul_partialSums (N : ℕ) :
    firstDifference N * partialSums N = 1 := by
  ext i k
  have h : (firstDifference N * partialSums N) i k =
      (firstDifference N *ᵥ fun j => partialSums N j k) i := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [h, firstDifference_mulVec]
  simp only [partialSums, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
  rcases lt_trichotomy k.val i.val with hk | hk | hk
  · have hik : i ≠ k := fun h => by rw [h] at hk; exact lt_irrefl _ hk
    rw [Matrix.one_apply_ne hik]
    split_ifs <;> first | omega | simp
  · have hik : i = k := (Fin.ext hk).symm
    subst hik
    rw [Matrix.one_apply_eq]
    split_ifs <;> first | omega | simp
  · have hik : i ≠ k := fun h => by rw [h] at hk; exact lt_irrefl _ hk
    rw [Matrix.one_apply_ne hik]
    split_ifs <;> first | omega | simp

private theorem partialSums_mulVec_succ {N : ℕ} (z : Fin N → ℝ) (k : Fin N) :
    (partialSums N *ᵥ z) k.succ = (partialSums N *ᵥ z) k.castSucc + z k := by
  simp only [mulVec, dotProduct, partialSums, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
  have h : ∀ l : Fin N, (if l.val < k.val + 1 then (1 : ℝ) else 0) * z l =
      (if l.val < k.val then 1 else 0) * z l + (if l = k then z l else 0) := by
    intro l
    rcases lt_trichotomy l.val k.val with hl | hl | hl
    · have : l ≠ k := fun h => by simp [h] at hl
      simp [hl, this, Nat.lt_succ_of_lt hl]
    · have : l = k := Fin.ext hl
      subst this
      simp
    · have : l ≠ k := fun h => by simp [h] at hl
      simp [this, show ¬ l.val < k.val + 1 by omega, show ¬ l.val < k.val by omega]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem partialSums_mulVec_firstDifference {N : ℕ} (x : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) : (partialSums N *ᵥ (firstDifference N *ᵥ x)) j = x j - x 0 := by
  induction j using Fin.induction with
  | zero => simp [mulVec, dotProduct, partialSums]
  | succ k ih =>
    rw [partialSums_mulVec_succ, ih, firstDifference_mulVec]
    ring

/-- Partial sums of differences recover a vector up to its first coordinate. -/
private theorem partialSums_mul_firstDifference (N : ℕ) :
    partialSums N * firstDifference N = 1 - vecMulVec (fun _ => 1) (Pi.single 0 1) := by
  ext j l
  have h := partialSums_mulVec_firstDifference (N := N) (Pi.single l 1) j
  rw [mulVec_mulVec] at h
  have h2 : (partialSums N * firstDifference N) j l =
      ((partialSums N * firstDifference N) *ᵥ Pi.single l 1) j := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [h2, h]
  simp only [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, one_mul]
  by_cases hjl : j = l
  · subst hjl
    by_cases h0 : j = 0 <;> simp [h0]
  · by_cases h0 : l = 0
    · subst h0
      simp [hjl]
    · simp [hjl, h0, Ne.symm h0]

/-- **Characterization of dissipative networks.** Let $\mathbf{D}$ be a real
$(N + 1) \times (N + 1)$ matrix whose kernel is spanned by the vector of ones, and let
$\mathbf{S}$ be the first-difference matrix, $(\mathbf{S} x)_i = x_{i+1} - x_i$. Call
$\mathbf{D}$ dissipative when there is a real $N \times N$ matrix $\hat{\mathbf{D}}$ with
$\mathbf{S}\mathbf{D} = \hat{\mathbf{D}}\mathbf{S}$ and $y^T \hat{\mathbf{D}} y < 0$ for all
$y \ne 0$. Then $\mathbf{D}$ is dissipative if and only if
$\mathbf{D} = \mathbf{Q}\mathbf{S}^T\mathbf{S}$ for some real $(N + 1) \times (N + 1)$ matrix
$\mathbf{Q}$ whose symmetric part $\tfrac12(\mathbf{Q} + \mathbf{Q}^T)$ is negative definite.

Source: as stated on the repository page *Synchronization of coupled limit cycles under separable
dissipative coupling*
(`synchronization-of-coupled-limit-cycles-under-separable-dissipative-coupling.md` under
`graph/roadmap/Biology/mathematical-neuroscience/coupled-oscillators`), which credits
[Georgi S. Medvedev, *Synchronization of Coupled Limit Cycles* (Lemma 2.1, Assumption 2.2,
Lemma 2.3, Definitions 2.4, 2.5 and 2.7, Assumption 2.9, Theorem 2.10, Corollary 3.1, and
Theorems 3.3 and 3.4 (Section 3, discussion and examples); proof in
Section 4)][medvedev2011synchronization] (not read; unverified). -/
theorem dissipative_iff_eq_mul_transpose_mul {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hKernel : LinearMap.ker (Matrix.toLin' D) =
      Submodule.span ℝ {fun _ : Fin (N + 1) => (1 : ℝ)}) :
    (∃ Dhat : Matrix (Fin N) (Fin N) ℝ, firstDifference N * D = Dhat * firstDifference N ∧
        ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (Dhat *ᵥ y) < 0) ↔
      ∃ Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
        D = Q * (firstDifference N)ᵀ * firstDifference N ∧
          ∀ w : Fin (N + 1) → ℝ, w ≠ 0 → w ⬝ᵥ (symmetricPart Q *ᵥ w) < 0 := by
  set S := firstDifference N with hS
  refine ⟨fun ⟨Dhat, hReduction, hDissipative⟩ => ?_, fun ⟨Q, hQ, hneg⟩ => ?_⟩
  · -- `Q = D R Rᵀ - α J` for the partial-sum matrix `R` and a large `α`.
    set R := partialSums N with hR
    set one : Fin (N + 1) → ℝ := fun _ => 1 with hone
    set e₀ : Fin (N + 1) → ℝ := Pi.single 0 1 with he₀
    have hD1 : D *ᵥ one = 0 := by
      have h : one ∈ LinearMap.ker (Matrix.toLin' D) := by
        rw [hKernel]
        exact Submodule.mem_span_singleton_self _
      simpa [Matrix.toLin'_apply] using h
    have hSR : S * R = 1 := firstDifference_mul_partialSums N
    have hRS : R * S = 1 - vecMulVec one e₀ := partialSums_mul_firstDifference N
    have hS1 : S *ᵥ one = 0 := firstDifference_mulVec_const 1
    obtain ⟨κ, hκ, hq⟩ := exists_quadratic_le hDissipative
    set Q₀ := D * R * Rᵀ with hQ₀
    set c : Fin N → ℝ := (e₀ ᵥ* Q₀) ᵥ* Sᵀ + S *ᵥ (Q₀ *ᵥ e₀) with hc
    set q₀₀ := e₀ ⬝ᵥ (Q₀ *ᵥ e₀) with hq₀₀
    set α := c ⬝ᵥ c / (2 * κ) + q₀₀ + 1 with hα
    set J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := vecMulVec one one with hJ
    refine ⟨Q₀ - α • J, ?_, fun w hw => ?_⟩
    · have hJS : J * Sᵀ = 0 := by
        ext a k
        simp only [hJ, Matrix.mul_apply, vecMulVec_apply, transpose_apply, Matrix.zero_apply]
        have := congrFun hS1 k
        simp only [mulVec, dotProduct, Pi.zero_apply] at this
        simpa [one_mul, hone] using this
      have hDRS : D * R * S = D := by
        rw [Matrix.mul_assoc, hRS, Matrix.mul_sub, Matrix.mul_one]
        have : D * vecMulVec one e₀ = 0 := by
          ext a l
          simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
          have := congrFun hD1 a
          simp only [mulVec, dotProduct, Pi.zero_apply] at this
          rw [show (∑ j, D a j * (one j * e₀ l)) = (∑ j, D a j * one j) * e₀ l by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring, this, zero_mul]
        rw [this, sub_zero]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hJS, Matrix.zero_mul,
        smul_zero, sub_zero, hQ₀, Matrix.mul_assoc (D * R), ← transpose_mul, hSR, transpose_one,
        Matrix.mul_one, hDRS]
    · rw [dotProduct_symmetricPart_mulVec]
      set y : Fin N → ℝ := Rᵀ *ᵥ w with hy
      set b : ℝ := one ⬝ᵥ w with hb
      -- `w = Sᵀ y + b e₀`
      have hdec : w = Sᵀ *ᵥ y + b • e₀ := by
        have h1 : Sᵀ *ᵥ y = w - b • e₀ := by
          rw [hy, mulVec_mulVec, ← transpose_mul, hRS, transpose_sub, transpose_one,
            transpose_vecMulVec, sub_mulVec, one_mulVec]
          congr 1
          ext a
          simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, hb,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [h1, sub_add_cancel]
      have hSQS : S * Q₀ * Sᵀ = Dhat := by
        calc S * Q₀ * Sᵀ = S * D * R * Rᵀ * Sᵀ := by simp only [hQ₀, Matrix.mul_assoc]
          _ = Dhat * (S * R) * (S * R)ᵀ := by
              rw [hReduction, transpose_mul]
              simp only [Matrix.mul_assoc]
          _ = Dhat := by rw [hSR, transpose_one, Matrix.mul_one, Matrix.mul_one]
      have hT : ∀ (u : Fin N → ℝ) (v : Fin (N + 1) → ℝ), (Sᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (S *ᵥ v) :=
        fun u v => by rw [mulVec_transpose, ← dotProduct_mulVec]
      have hJw : w ⬝ᵥ (J *ᵥ w) = b ^ 2 := by
        have : J *ᵥ w = b • one := by
          ext a
          simp [hJ, mulVec, dotProduct, vecMulVec_apply, hb, hone]
        rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm, ← hb, sq]
      have hQ0w : w ⬝ᵥ (Q₀ *ᵥ w) = y ⬝ᵥ (Dhat *ᵥ y) + b * (y ⬝ᵥ c) + b ^ 2 * q₀₀ := by
        have h1 : (Sᵀ *ᵥ y) ⬝ᵥ (Q₀ *ᵥ (Sᵀ *ᵥ y)) = y ⬝ᵥ (Dhat *ᵥ y) := by
          rw [hT, mulVec_mulVec, mulVec_mulVec, hSQS]
        have h2 : (Sᵀ *ᵥ y) ⬝ᵥ (Q₀ *ᵥ e₀) = y ⬝ᵥ (S *ᵥ (Q₀ *ᵥ e₀)) := hT _ _
        have h3 : e₀ ⬝ᵥ (Q₀ *ᵥ (Sᵀ *ᵥ y)) = y ⬝ᵥ ((e₀ ᵥ* Q₀) ᵥ* Sᵀ) := by
          rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_comm]
        rw [hdec]
        simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, h1, h2, h3, hc, ← hq₀₀]
        ring
      have hamgm : b * (y ⬝ᵥ c) ≤ κ / 2 * (y ⬝ᵥ y) + b ^ 2 * (c ⬝ᵥ c) / (2 * κ) := by
        have hk : ∀ k, b * (y k * c k) ≤
            κ / 2 * (y k * y k) + b ^ 2 * (c k * c k) / (2 * κ) := by
          intro k
          have key : κ / 2 * (y k * y k) + b ^ 2 * (c k * c k) / (2 * κ) - b * (y k * c k) =
              (κ * y k - b * c k) ^ 2 / (2 * κ) := by
            field_simp
            ring
          have : 0 ≤ (κ * y k - b * c k) ^ 2 / (2 * κ) := by positivity
          linarith
        calc b * (y ⬝ᵥ c) = ∑ k, b * (y k * c k) := by simp [dotProduct, Finset.mul_sum]
          _ ≤ ∑ k, (κ / 2 * (y k * y k) + b ^ 2 * (c k * c k) / (2 * κ)) :=
              Finset.sum_le_sum fun k _ => hk k
          _ = κ / 2 * (y ⬝ᵥ y) + b ^ 2 * (c ⬝ᵥ c) / (2 * κ) := by
              simp [dotProduct, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
      have hyy : 0 ≤ y ⬝ᵥ y := by
        simp only [dotProduct]
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have hqy := hq y
      have hcc : 0 ≤ c ⬝ᵥ c := by
        simp only [dotProduct]
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have hval : w ⬝ᵥ ((Q₀ - α • J) *ᵥ w) ≤ -(κ / 2) * (y ⬝ᵥ y) - b ^ 2 := by
        rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, hJw, hQ0w,
          hα]
        have : b ^ 2 * (c ⬝ᵥ c) / (2 * κ) = c ⬝ᵥ c / (2 * κ) * b ^ 2 := by ring
        nlinarith
      by_contra hcon
      have hcon := not_lt.mp hcon
      have hy0 : y ⬝ᵥ y = 0 := by nlinarith [sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      have hy00 : y = 0 := dotProduct_self_eq_zero.1 hy0
      apply hw
      rw [hdec, hy00, hb0, mulVec_zero, zero_smul, add_zero]
  · -- `D̂ = S Q Sᵀ`
    refine ⟨S * Q * Sᵀ, ?_, fun y hy => ?_⟩
    · rw [hQ]
      simp only [Matrix.mul_assoc]
    · have hw : Sᵀ *ᵥ y ≠ 0 := fun h => hy (transpose_firstDifference_injective h)
      have h := hneg _ hw
      rw [dotProduct_symmetricPart_mulVec] at h
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      exact h

end Domains.Biology.Neuroscience.DissipativeNetworkConsensus
