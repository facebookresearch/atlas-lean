/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: a lattice point or a flat direction
-/
module

public import CSLibExt.Algorithms.NumericalLinearAlgebra.BabaiNearestPlane
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.Flatness

/-!
# Integer linear programming in fixed dimension: a lattice point or a flat direction

Let `T` be an invertible real matrix of size `N = n + 1` (the edge matrix of a simplex), `U` an
integer matrix with an integer inverse `Ui`, and `B` the basis `T⁻¹ U` of the lattice `T⁻¹ ℤᴺ`,
reduced in the sense of `flatness`. Let a set `H` contain `v₀ + T u` for every `u ≥ 0` with
`∑ u_k ≤ 1` and lie in `v₀ + T [-1, 1]ᴺ`, and let `κ` be the integer coefficients in `B` of Babai's
nearest-plane point of `T⁻¹ v₀ + (1/(N + 1), …, 1/(N + 1))`. Then either the integer point `U κ`
lies in `H`, or the integer linear form given by the last row of `Ui` varies by at most
`stepWidth n` on `H` (`lattice_step`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open Matrix InnerProductSpace

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- **Width bound of the lattice step.** For a natural number $n$, the real number
$2 \cdot 2 \sqrt{n + 1} \cdot \sqrt{(n + 1) 2^n} / (2 / (n + 2)^2)$, that is,
$2 (n + 1) (n + 2)^2 \sqrt{2^n}$. -/
noncomputable def stepWidth (n : ℕ) : ℝ :=
  2 * (2 * Real.sqrt (n + 1)) * Real.sqrt ((n + 1) * 2 ^ n) / (2 * (1 / ((n : ℝ) + 2) ^ 2))

/-- **A lattice point or a flat direction.** Let $T$ be a real matrix of size $N = n + 1$ with
$\det T \ne 0$, let $U$ and $U'$ be integer matrices of size $N$ with $U U' = 1$, and let the
vectors $b_j = T^{-1} U e_j$, $0 \le j \le n$, be linearly independent with Gram–Schmidt vectors
satisfying $\|b^*_j\|^2 \le 2 \|b^*_{j+1}\|^2$ for every $j < n$. Let $v_0 \in \mathbb{R}^N$ and let
$H \subseteq \mathbb{R}^N$ contain $v_0 + T u$ for every $u \in \mathbb{R}^N$ with $u_k \ge 0$ for
every $k$ and $\sum_k u_k \le 1$, and let every point of $H$ be $v_0 + T u$ for some $u$ with
$|u_k| \le 1$ for every $k$. Let $\kappa \in \mathbb{Z}^N$ be such that $\sum_j \kappa_j b_j$ is
Babai's nearest-plane point of $T^{-1} v_0 + (1/(n+2), \dots, 1/(n+2))$ for the basis
$b_0, \dots, b_n$. Then $U \kappa \in H$, or $|c \cdot (x - x')| \le 2 (n + 1) (n + 2)^2 \sqrt{2^n}$
for all $x, x' \in H$, where $c$ is the last row of $U'$. -/
theorem lattice_step {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hT : T.det ≠ 0)
    (U Ui : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hUUi : U * Ui = 1)
    (B : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (hB : ∀ j, B j = WithLp.toLp 2 (T⁻¹ *ᵥ fun r => (U r j : ℝ)))
    (hli : LinearIndependent ℝ B)
    (hred : ∀ j : Fin n, ‖gramSchmidt ℝ B j.castSucc‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ B j.succ‖ ^ 2)
    (H : Set (Fin (n + 1) → ℝ)) (v₀ : Fin (n + 1) → ℝ)
    (hin : ∀ u : Fin (n + 1) → ℝ, (∀ k, 0 ≤ u k) → ∑ k, u k ≤ 1 → v₀ + T *ᵥ u ∈ H)
    (hout : ∀ x ∈ H, ∃ u : Fin (n + 1) → ℝ, x = v₀ + T *ᵥ u ∧ ∀ k, |u k| ≤ 1)
    (κ : Fin (n + 1) → ℤ)
    (hκ : Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane B
        (WithLp.toLp 2 (T⁻¹ *ᵥ v₀ + fun _ => 1 / ((n : ℝ) + 2))) = ∑ j, (κ j : ℝ) • B j) :
    (fun r => ((U *ᵥ κ) r : ℝ)) ∈ H ∨
      ∀ x ∈ H, ∀ x' ∈ H,
        |∑ j, (Ui (Fin.last n) j : ℝ) * (x j - x' j)| ≤ stepWidth n := by
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr hT
  let φ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x => WithLp.toLp 2 (T⁻¹ *ᵥ x)
  have hφinj : ∀ x y, φ x = φ y → x = y := by
    intro x y h
    have h' : T⁻¹ *ᵥ x = T⁻¹ *ᵥ y := WithLp.toLp_injective 2 h
    have := congrArg (T *ᵥ ·) h'
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hTu] using this
  let Ur : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := U.map (Int.castRingHom ℝ)
  let Uir : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Ui.map (Int.castRingHom ℝ)
  have hUr : Ur * Uir = 1 := by
    simp only [Ur, Uir, ← Matrix.map_mul, hUUi, Matrix.map_one _ (map_zero _) (map_one _)]
  -- every point, in the coordinates of the basis
  have hA : ∀ y : Fin (n + 1) → ℝ, φ y = ∑ j, (Uir *ᵥ y) j • B j := by
    intro y
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum]
    simp only [WithLp.ofLp_smul, hB, φ]
    funext i
    have hy : y = Ur *ᵥ (Uir *ᵥ y) := by rw [Matrix.mulVec_mulVec, hUr, Matrix.one_mulVec]
    conv_lhs => rw [hy]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Ur, Matrix.map_apply, Int.coe_castRingHom]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- the dual vector reads the last coordinate
  have hw : ∀ y : Fin (n + 1) → ℝ, ⟪flatDual B, φ y⟫ = ∑ j, (Ui (Fin.last n) j : ℝ) * y j := by
    intro y
    rw [hA, inner_sum]
    simp only [real_inner_smul_right, inner_flatDual_basis B hli, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [Uir, Matrix.mulVec, dotProduct]
  have hφ : ∀ u : Fin (n + 1) → ℝ, φ (v₀ + T *ᵥ u) = WithLp.toLp 2 (T⁻¹ *ᵥ v₀ + u) := by
    intro u
    simp only [φ, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hTu,
      Matrix.one_mulVec]
  set c : ℝ := 1 / ((n : ℝ) + 2) with hc
  set t : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (T⁻¹ *ᵥ v₀ + fun _ => c) with ht
  set ρ : ℝ := 1 / ((n : ℝ) + 2) ^ 2 with hρ
  set R : ℝ := 2 * Real.sqrt (n + 1) with hR
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hρpos : 0 < ρ := by positivity
  have hcoord : ∀ p : EuclideanSpace ℝ (Fin (n + 1)), ∀ k,
      |WithLp.ofLp p k - (T⁻¹ *ᵥ v₀) k - c| ≤ ‖p - t‖ := by
    intro p k
    have := PiLp.norm_apply_le (p - t) k
    simpa [ht, Real.norm_eq_abs, sub_sub] using this
  have hin' : Metric.closedBall t ρ ⊆ φ '' H := by
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    let u : Fin (n + 1) → ℝ := WithLp.ofLp p - T⁻¹ *ᵥ v₀
    have hu : ∀ k, |u k - c| ≤ ρ := fun k => (hcoord p k).trans hp
    have hcρ : ρ ≤ c := by
      rw [hρ, hc, div_le_div_iff₀ (by positivity) hn2]
      nlinarith
    have hu0 : ∀ k, 0 ≤ u k := fun k => by
      have := (abs_le.1 (hu k)).1
      linarith
    have hsum : ∑ k, u k ≤ 1 := by
      have h1 : ∑ k, u k ≤ ∑ _k : Fin (n + 1), (c + ρ) :=
        Finset.sum_le_sum fun k _ => by linarith [(abs_le.1 (hu k)).2]
      have h2 : ∑ _k : Fin (n + 1), (c + ρ) ≤ 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc, hρ]
        rw [show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) ^ 2) =
          ((n : ℝ) + 1) * ((n : ℝ) + 3) / ((n : ℝ) + 2) ^ 2 by push_cast; field_simp; ring]
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
    refine ⟨v₀ + T *ᵥ u, hin u hu0 hsum, ?_⟩
    rw [hφ]
    apply WithLp.ofLp_injective 2
    simp [u]
  have hout' : φ '' H ⊆ Metric.closedBall t R := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, rfl, hu⟩ := hout x hx
    rw [hφ, Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    have hle : ∑ i, ‖(WithLp.toLp 2 (T⁻¹ *ᵥ v₀ + u) - t) i‖ ^ 2 ≤
        ∑ _i : Fin (n + 1), (2 : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hci : 0 ≤ c := by positivity
      have hc1 : c ≤ 1 := by
        rw [hc, div_le_one hn2]
        linarith
      have : (WithLp.toLp 2 (T⁻¹ *ᵥ v₀ + u) - t) i = u i - c := by simp [ht]
      rw [this, Real.norm_eq_abs, sq_abs]
      have := abs_le.1 (hu i)
      nlinarith
    calc Real.sqrt (∑ i, ‖(WithLp.toLp 2 (T⁻¹ *ᵥ v₀ + u) - t) i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin (n + 1), (2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR]
        rw [show ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 2 = 2 ^ 2 * ((n : ℝ) + 1) by push_cast; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  rcases flatness_ball B hli hdim hred hρpos hin' hout' with h1 | h2
  · left
    obtain ⟨x, hx, hxe⟩ := h1
    have hUiU : Uir * Ur = 1 := mul_eq_one_comm.mp hUr
    have hκ' : Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane B t =
        φ (Ur *ᵥ fun j => (κ j : ℝ)) := by
      rw [hκ, hA, Matrix.mulVec_mulVec, hUiU, Matrix.one_mulVec]
    have := hφinj _ _ (hxe.trans hκ')
    have hcast : (fun r => ((U *ᵥ κ) r : ℝ)) = Ur *ᵥ fun j => (κ j : ℝ) := by
      funext r
      simp [Ur, Matrix.mulVec, dotProduct]
    rw [hcast, ← this]
    exact hx
  · right
    intro x hx x' hx'
    have h := h2 (φ x) ⟨x, hx, rfl⟩ (φ x') ⟨x', hx', rfl⟩
    rw [inner_sub_right, hw, hw, ← Finset.sum_sub_distrib] at h
    have e : ∑ j, ((Ui (Fin.last n) j : ℝ) * x j - (Ui (Fin.last n) j : ℝ) * x' j) =
        ∑ j, (Ui (Fin.last n) j : ℝ) * (x j - x' j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e] at h
    simpa [stepWidth, hR, hρ] using h

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
