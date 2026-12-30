/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: the flatness alternative for a reduced basis
-/
module

public import CSLibExt.Algorithms.NumericalLinearAlgebra.BabaiNearestPlane
import MathlibExt.Analysis.InnerProductSpace.GramSchmidtSizeReduction
import MathlibExt.LinearAlgebra.Matrix.QR

/-!
# Integer linear programming in fixed dimension: the flatness alternative for a reduced basis

Let `b₀, …, b_N` be a basis of a real inner product space of dimension `N + 1` whose Gram–Schmidt
norms satisfy `‖b*_j‖² ≤ 2 ‖b*_{j+1}‖²`. For every point `t` and radius `ρ ≥ 0`, either Babai's
nearest-plane point of `t` lies within `ρ` of `t`, or the dual vector `w = b*_N / ‖b*_N‖²` of the
last Gram–Schmidt vector (`flatDual`), whose inner products with the `b_j` are `0` or `1`
(`inner_flatDual_basis`), satisfies `‖w‖² ρ² < (N + 1) 2^N / 4` (`flatness`). If a set `K` contains
the closed ball of radius `ρ > 0` around `t` and lies in the closed ball of radius `R` around `t`,
then either Babai's nearest-plane point of `t` lies in `K`, or
`|⟪w, u - u'⟫| ≤ 2 R √((N + 1) 2^N) / (2 ρ)` for all `u` and `u'` in `K` (`flatness_ball`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

-- Under the ratio condition, every squared Gram–Schmidt norm is at most `2^N` times the last one.
private theorem norm_sq_gramSchmidt_le_last {N : ℕ} (b : Fin (N + 1) → E)
    (hred : ∀ j : Fin N, ‖gramSchmidt ℝ b j.castSucc‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b j.succ‖ ^ 2)
    (j : Fin (N + 1)) :
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 ^ N * ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2 := by
  have key : ∀ k : ℕ, ∀ j : Fin (N + 1), j.val + k = N →
      ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 ^ k * ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have : j = Fin.last N := Fin.ext (by simp; omega)
      simp [this]
    | succ k ih =>
      intro j hj
      have hjN : j.val < N := by omega
      have h1 := hred ⟨j.val, hjN⟩
      have h2 := ih (⟨j.val, hjN⟩ : Fin N).succ (by simp; omega)
      have hc : (⟨j.val, hjN⟩ : Fin N).castSucc = j := Fin.ext rfl
      rw [hc] at h1
      calc ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b (⟨j.val, hjN⟩ : Fin N).succ‖ ^ 2 := h1
        _ ≤ 2 * (2 ^ k * ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2) := by linarith
        _ = 2 ^ (k + 1) * ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2 := by ring
  calc ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 ^ (N - j.val) * ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2 :=
        key _ j (by omega)
    _ ≤ 2 ^ N * ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2 := by
        gcongr
        · norm_num
        · omega

/-- **Dual vector of the last Gram–Schmidt vector.** For vectors $b_0, \dots, b_N$ of a real inner
product space whose last Gram–Schmidt vector is $v$, the vector $v / \|v\|^2$, which is $0$ when
$v = 0$. -/
noncomputable def flatDual {N : ℕ} (b : Fin (N + 1) → E) : E :=
  (‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2)⁻¹ • gramSchmidt ℝ b (Fin.last N)

/-- **The dual vector reads the last coordinate.** For linearly independent vectors
$b_0, \dots, b_N$ of a real inner product space with last Gram–Schmidt vector $v$, the vector
$w = v / \|v\|^2$ satisfies $\langle w, b_N \rangle = 1$ and $\langle w, b_j \rangle = 0$ for every
$j < N$. -/
theorem inner_flatDual_basis {N : ℕ} (b : Fin (N + 1) → E) (hb : LinearIndependent ℝ b)
    (j : Fin (N + 1)) : ⟪flatDual b, b j⟫ = if j = Fin.last N then 1 else 0 := by
  have hne : gramSchmidt ℝ b (Fin.last N) ≠ 0 := gramSchmidt_ne_zero _ hb
  have hn : ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  rw [flatDual, real_inner_smul_left]
  split_ifs with h
  · subst h
    rw [MathlibExt.LinearAlgebra.Matrix.QR.inner_gramSchmidt_eq_norm_sq, inv_mul_cancel₀ hn]
  · have hlt : j < Fin.last N := lt_of_le_of_ne (Fin.le_last j) h
    rw [gramSchmidt_inv_triangular ℝ b hlt, mul_zero]

private theorem norm_sq_flatDual {N : ℕ} (b : Fin (N + 1) → E) (hb : LinearIndependent ℝ b) :
    ‖flatDual b‖ ^ 2 = (‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2)⁻¹ := by
  have hne : gramSchmidt ℝ b (Fin.last N) ≠ 0 := gramSchmidt_ne_zero _ hb
  have hn : ‖gramSchmidt ℝ b (Fin.last N)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [flatDual, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

/-- **Flatness alternative for a reduced basis.** Let $b_0, \dots, b_N$ be a basis of a real inner
product space of dimension $N + 1$ whose Gram–Schmidt vectors $b^*_0, \dots, b^*_N$ satisfy
$\|b^*_j\|^2 \le 2 \|b^*_{j+1}\|^2$ for every $j < N$. Then for every point $t$ and every real
$\rho$, either Babai's nearest-plane point $y$ of $t$ for the basis satisfies
$\|t - y\|^2 \le \rho^2$, or the vector $w = b^*_N / \|b^*_N\|^2$ satisfies
$\|w\|^2 \rho^2 < (N + 1) 2^N / 4$. -/
theorem flatness [FiniteDimensional ℝ E] {N : ℕ} (b : Fin (N + 1) → E)
    (hb : LinearIndependent ℝ b) (hdim : Module.finrank ℝ E = N + 1)
    (hred : ∀ j : Fin N, ‖gramSchmidt ℝ b j.castSucc‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b j.succ‖ ^ 2)
    (t : E) (ρ : ℝ) :
    ‖t - Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane b t‖ ^ 2 ≤ ρ ^ 2 ∨
      ‖flatDual b‖ ^ 2 * ρ ^ 2 < (N + 1) * 2 ^ N / 4 := by
  obtain ⟨-, hbd⟩ := Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane_spec b hb t
  set y := Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane b t
  set V := ‖gramSchmidt ℝ b (Fin.last N)‖ ^ 2 with hV
  have hne : gramSchmidt ℝ b (Fin.last N) ≠ 0 := gramSchmidt_ne_zero _ hb
  have hVpos : 0 < V := by positivity
  have h1 : ‖t - y‖ ^ 2 ≤ ∑ j, ‖gramSchmidt ℝ b j‖ ^ 2 / 4 := by
    rw [norm_sq_eq_sum_gramSchmidt b hb (by simpa using hdim) (t - y)]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : 0 < ‖gramSchmidt ℝ b j‖ ^ 2 := by
      have := gramSchmidt_ne_zero j hb
      positivity
    have hsq : ⟪gramSchmidt ℝ b j, t - y⟫ ^ 2 ≤ (‖gramSchmidt ℝ b j‖ ^ 2 / 2) ^ 2 := by
      have := hbd j
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [div_le_iff₀ hj]
    nlinarith
  have h2 : ∑ j, ‖gramSchmidt ℝ b j‖ ^ 2 / 4 ≤ (N + 1) * 2 ^ N * V / 4 := by
    calc ∑ j, ‖gramSchmidt ℝ b j‖ ^ 2 / 4 ≤ ∑ _j : Fin (N + 1), 2 ^ N * V / 4 :=
          Finset.sum_le_sum fun j _ => by
            have := norm_sq_gramSchmidt_le_last b hred j
            linarith
      _ = (N + 1) * 2 ^ N * V / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  by_cases h : (N + 1) * 2 ^ N * V / 4 ≤ ρ ^ 2
  · exact Or.inl (by linarith)
  · right
    rw [norm_sq_flatDual b hb, ← hV]
    rw [not_le] at h
    rw [inv_mul_lt_iff₀ hVpos]
    linarith

/-- **Flatness alternative for a body between two balls.** Let $b_0, \dots, b_N$ be a basis of a
real inner product space of dimension $N + 1$ whose Gram–Schmidt vectors $b^*_0, \dots, b^*_N$
satisfy $\|b^*_j\|^2 \le 2 \|b^*_{j+1}\|^2$ for every $j < N$, let $t$ be a point, $\rho > 0$ and
$R$ real numbers, and $K$ a set with $B(t, \rho) \subseteq K \subseteq B(t, R)$ (closed balls). Then
either Babai's nearest-plane point of $t$ for the basis lies in $K$, or the vector
$w = b^*_N / \|b^*_N\|^2$ satisfies
$|\langle w, u - u' \rangle| \le 2 R \sqrt{(N + 1) 2^N} / (2 \rho)$ for all $u, u' \in K$. -/
theorem flatness_ball [FiniteDimensional ℝ E] {N : ℕ} (b : Fin (N + 1) → E)
    (hb : LinearIndependent ℝ b) (hdim : Module.finrank ℝ E = N + 1)
    (hred : ∀ j : Fin N, ‖gramSchmidt ℝ b j.castSucc‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b j.succ‖ ^ 2)
    {t : E} {ρ R : ℝ} (hρ : 0 < ρ) {K : Set E} (hin : Metric.closedBall t ρ ⊆ K)
    (hout : K ⊆ Metric.closedBall t R) :
    Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane b t ∈ K ∨
      ∀ u ∈ K, ∀ u' ∈ K,
        |⟪flatDual b, u - u'⟫| ≤ 2 * R * Real.sqrt ((N + 1) * 2 ^ N) / (2 * ρ) := by
  have hR : 0 ≤ R := by
    have ht := hout (hin (Metric.mem_closedBall_self hρ.le))
    rw [Metric.mem_closedBall, dist_self] at ht
    exact ht
  rcases flatness b hb hdim hred t ρ with h | h
  · left
    refine hin ?_
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) hρ.le).mp h
  · right
    intro u hu u' hu'
    set C : ℝ := (N + 1) * 2 ^ N with hC
    have hCnn : 0 ≤ C := by positivity
    have hw : ‖flatDual b‖ * ρ ≤ Real.sqrt C / 2 := by
      have h4 : (‖flatDual b‖ * ρ) ^ 2 ≤ (Real.sqrt C / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hCnn, mul_pow]
        linarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp h4
    have hd : ‖u - u'‖ ≤ 2 * R := by
      have h1 := hout hu
      have h2 := hout hu'
      rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
      calc ‖u - u'‖ = ‖(u - t) - (u' - t)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖u - t‖ + ‖u' - t‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    calc |⟪flatDual b, u - u'⟫| ≤ ‖flatDual b‖ * ‖u - u'‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖flatDual b‖ * (2 * R) := by gcongr
      _ = 2 * R * (‖flatDual b‖ * ρ) / ρ := by field_simp
      _ ≤ 2 * R * (Real.sqrt C / 2) / ρ := by gcongr
      _ = 2 * R * Real.sqrt C / (2 * ρ) := by field_simp

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
