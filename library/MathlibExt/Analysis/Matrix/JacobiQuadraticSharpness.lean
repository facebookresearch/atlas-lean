/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Sharpness of the quadratic Jacobi bound

Two rank-one perturbations of scalar matrices have incompatible scales after normalization of
the diagonal. We compute their Jacobi condition number, exhibit a better blockwise scaling,
and certify its optimality even against diagonal scalings that are not constant on the blocks.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix.JacobiSharpness

private abbrev I (d : ℕ) := Fin d

private abbrev M (d : ℕ) := Matrix (I d) (I d) ℝ

private abbrev N (d : ℕ) := Matrix (I d ⊕ I d) (I d ⊕ I d) ℝ

-- The orthogonal projection onto constant vectors in one block.
private noncomputable def P (d : ℕ) : M d := of fun _ _ => (d : ℝ)⁻¹

-- F acts by x on constants and by y on the orthogonal complement.
private noncomputable def F (d : ℕ) (x y : ℝ) : M d := y • 1 + (x - y) • P d

-- Independent spectral coordinates for two blocks of equal size.
private noncomputable def G (d : ℕ) (x y z w : ℝ) : N d := fromBlocks (F d x y) 0 0 (F d z w)

private lemma PP {d : ℕ} (hd : 0 < d) : P d * P d = P d := by
  ext i j; simp [P, Matrix.mul_apply, nsmul_eq_mul, show (d : ℝ) ≠ 0 by positivity, I]

private lemma Fmul {d : ℕ} (hd : 0 < d) (x y X Y : ℝ) : F d x y * F d X Y =
  F d (x * X) (y * Y) := by
  simp only [F, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, PP hd, smul_smul]; module

private lemma Gmul {d : ℕ} (hd : 0 < d) (x y z w X Y Z W : ℝ) :
    G d x y z w * G d X Y Z W = G d (x * X) (y * Y) (z * Z) (w * W) := by
  simp [G, fromBlocks_multiply, Fmul hd]

private lemma Gc (d : ℕ) (r : ℝ) : G d r r r r = r • 1 := by
  rw [← fromBlocks_one (l := I d) (m := I d) (α := ℝ), fromBlocks_smul]; simp [G, F]

private lemma Gh (d : ℕ) (x y z w : ℝ) : (G d x y z w).IsHermitian := by
  have hp : (P d).IsHermitian := by ext; rfl
  have h (a b : ℝ) : (F d a b).IsHermitian := by
    change (_ + _)ᴴ = _
    simp only [conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one, hp.eq, F]
  change (fromBlocks _ _ _ _)ᴴ = _
  rw [fromBlocks_conjTranspose, (h x y).eq, (h z w).eq, conjTranspose_zero]; rfl

private lemma Gsum (d : ℕ) (x y z w X Y Z W : ℝ) :
    G d x y z w + G d X Y Z W = G d (x + X) (y + Y) (z + Z) (w + W) := by
  have f (a b c e : ℝ) : F d a b + F d c e = F d (a + c) (b + e) := by dsimp [F]; module
  simp [G, fromBlocks_add, f]

private lemma Gsmul (d : ℕ) (r x y z w : ℝ) :
    r • G d x y z w = G d (r * x) (r * y) (r * z) (r * w) := by
  have f (a b : ℝ) : r • F d a b = F d (r * a) (r * b) := by dsimp [F]; module
  simp [G, fromBlocks_smul, f]

private lemma Gpsd {d : ℕ} (hd : 0 < d) {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) : (G d x y z w).PosSemidef := by
  let H := G d (Real.sqrt x) (Real.sqrt y) (Real.sqrt z) (Real.sqrt w)
  have hh := Matrix.posSemidef_conjTranspose_mul_self H
  rw [(Gh ..).eq, Gmul hd] at hh; simpa [← sq, Real.sq_sqrt, hx, hy, hz, hw] using hh

private lemma Gunit {d : ℕ} (hd : 0 < d) {x y z w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hw : w ≠ 0) : G d x y z w * G d x⁻¹ y⁻¹ z⁻¹ w⁻¹ = 1 := by simp [Gmul hd, hx, hy, hz, hw, Gc]

private lemma Gpd {d : ℕ} (hd : 0 < d) {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) : (G d x y z w).PosDef := by
  apply (Gpsd hd hx.le hy.le hz.le hw.le).posDef_iff_isUnit.mpr
  exact (isUnit_iff_isUnit_det _).mpr <| isUnit_det_of_right_inverse
    (Gunit hd hx.ne' hy.ne' hz.ne' hw.ne')

-- Bound the Euclidean operator norm by testing the positive Gram difference on vectors.
private lemma op_bound {d : ℕ} (hd : 0 < d) {x y z w r : ℝ} (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) (hw : |w| ≤ r) : ‖G d x y z w‖ ≤ r := by
  let A := G d x y z w
  have hs {a : ℝ} (ha : |a| ≤ r) : 0 ≤ r ^ 2 - a * a := by
    nlinarith [sq_le_sq₀ (abs_nonneg a) hr |>.mpr ha, sq_abs a]
  have hp := Gpsd hd (hs hx) (hs hy) (hs hz) (hs hw)
  have hD : (r ^ 2 • (1 : N d) - Aᴴ * A).PosSemidef := by
    rw [sub_eq_iff_eq_add.mpr (show (r ^ 2 : ℝ) • (1 : N d) =
      G d (r ^ 2 - x * x) (r ^ 2 - y * y) (r ^ 2 - z * z) (r ^ 2 - w * w) + Aᴴ * A by
        rw [(Gh ..).eq, Gmul hd, Gsum]; simp [Gc])]; exact hp
  rw [Matrix.l2_opNorm_def]; apply ContinuousLinearMap.opNorm_le_bound _ hr; intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  have h := hD.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  have hg : v.ofLp ⬝ᵥ ((Aᴴ * A) *ᵥ v.ofLp) = (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose]; rfl
  change ‖A.toEuclideanLin v‖ ^ 2 ≤ (r * ‖v‖) ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  rw [hg, sub_nonneg] at h
  change (∑ i, ((A *ᵥ v.ofLp) i) ^ 2) ≤ _
  simpa only [dotProduct, ← sq] using h

-- The constant vectors in the two blocks witness the two outer spectral coordinates.
private lemma extremes {d : ℕ} (hd : 0 < d) (x y z w : ℝ) :
    |x| ≤ ‖G d x y z w‖ ∧ |z| ≤ ‖G d x y z w‖ := by
  let i : Fin d := ⟨0, hd⟩
  have hinv : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hd.ne')
  have nz₁ : G d 1 0 0 0 ≠ 0 := by
    intro h; have hh := congrArg (fun A : N d => A (.inl i) (.inl i)) h
    simp [G, F, P, hinv] at hh
  have nz₂ : G d 0 0 1 0 ≠ 0 := by
    intro h; have hh := congrArg (fun A : N d => A (.inr i) (.inr i)) h
    simp [G, F, P, hinv] at hh
  have low (q : ℝ) (H : N d) (hH : H ≠ 0) (h : G d x y z w * H = q • H) :
      |q| ≤ ‖G d x y z w‖ := by
    have hmul := Matrix.l2_opNorm_mul (G d x y z w) H
    rw [h, norm_smul, Real.norm_eq_abs] at hmul
    exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hH)
  exact ⟨low x _ nz₁ (by simp [Gmul hd, Gsmul]), low z _ nz₂ (by simp [Gmul hd, Gsmul])⟩

private lemma cond {d : ℕ} (hd : 0 < d) {x y z w : ℝ} (hz : 0 < z)
    (hzy : z ≤ y) (hyx : y ≤ x) (hzw : z ≤ w) (hwx : w ≤ x) :
    ‖G d x y z w‖ * ‖(G d x y z w)⁻¹‖ = x / z := by
  have hx := hz.trans_le (hzy.trans hyx); have hy := hz.trans_le hzy; have hw := hz.trans_le hzw
  have hnorm := op_bound hd hx.le (abs_of_pos hx).le ((abs_of_pos hy).trans_le hyx)
    ((abs_of_pos hz).trans_le (hzy.trans hyx)) ((abs_of_pos hw).trans_le hwx)
  have hi : (G d x y z w)⁻¹ = G d x⁻¹ y⁻¹ z⁻¹ w⁻¹ :=
    inv_eq_right_inv (Gunit hd hx.ne' hy.ne' hz.ne' hw.ne')
  have hnormi := op_bound hd (inv_pos.mpr hz).le
    ((abs_of_pos (inv_pos.mpr hx)).trans_le (inv_anti₀ hz (hzy.trans hyx)))
    ((abs_of_pos (inv_pos.mpr hy)).trans_le (inv_anti₀ hz hzy))
    ((abs_of_pos (inv_pos.mpr hz)).le)
    ((abs_of_pos (inv_pos.mpr hw)).trans_le (inv_anti₀ hz hzw))
  rw [hi, le_antisymm hnorm (by simpa [abs_of_pos hx] using (extremes hd x y z w).1),
    le_antisymm hnormi (by
      simpa [abs_of_pos (inv_pos.mpr hz)] using (extremes hd x⁻¹ y⁻¹ z⁻¹ w⁻¹).2), div_eq_mul_inv]

private lemma Gscale (d : ℕ) (a b : ℝ) :
    diagonal (Sum.elim (fun _ : Fin d => a) (fun _ : Fin d => b)) = G d a a b b := by
  rw [← fromBlocks_diagonal]
  simp only [G, F, sub_self, zero_smul, add_zero]
  congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [h]

private lemma sandwich {d : ℕ} (hd : 0 < d) (x y z w a b : ℝ) :
    let D := diagonal (Sum.elim (fun _ : Fin d => a) (fun _ : Fin d => b))
    D * G d x y z w * D = G d (a ^ 2 * x) (a ^ 2 * y) (b ^ 2 * z) (b ^ 2 * w) := by
  intro D; rw [show D = G d a a b b from Gscale d a b, Gmul hd, Gmul hd]; congr 1 <;> ring

private def energy {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) := ∑ i, ∑ j, (X i j) ^ 2

private lemma energy_smul {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (c : ℝ) :
    energy (c • X) = c ^ 2 * energy X := by
  simp only [energy, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma energy_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A X : Matrix ι ι ℝ) :
    energy (A * X) ≤ ‖A‖ ^ 2 * energy X := by
  unfold energy; rw [sum_comm, sum_comm (f := fun i j => X i j ^ 2), Finset.mul_sum]
  apply sum_le_sum; intro j _
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (X.col j)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hh
  exact hh

private lemma proj_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hh : H.IsHermitian) (hH : H * H = H) (l : ι → ℝ) : energy (diagonal l * H) = ∑ i,
      l i ^ 2 * H i i := by
  apply sum_congr rfl; intro i _
  simp only [diagonal_mul, mul_pow, ← Finset.mul_sum]
  congr 1
  have h := congrArg (fun X : Matrix ι ι ℝ => X i i) hH
  calc ∑ j, H i j ^ 2 = ∑ j, H i j * H j i := sum_congr rfl fun j _ => by rw [show H j i =
    H i j from hh.apply i j, sq]
       _ = _ := h

-- In the first block, the projection onto the orthogonal complement has diagonal d−1 times
-- that of the constant projection. This ratio survives every row scaling in Frobenius energy.
-- Comparing multiplication by the scaled matrix and by its inverse gives the lower bound
-- for *every* positive diagonal competitor, not just for block-constant scalings.
private lemma optimal {d : ℕ} (hd : 2 ≤ d) {q t z w : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hz : 0 < z) (hw : 0 < w) (l : I d ⊕ I d → ℝ) (hl : ∀ i, 0 < l i) :
    let K := G d q t z w
    let D := diagonal l
    q / t ≤ ‖D * K * D‖ * ‖(D * K * D)⁻¹‖ := by
  intro K D
  have hd0 : 0 < d := by omega
  have hd1 : 0 < (d : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let H := G d 1 0 0 0
  let Q := G d 0 1 0 0
  have hH : H * H = H := by simp [H, Gmul hd0]
  have hQ : Q * Q = Q := by simp [Q, Gmul hd0]
  have hdQ (i : I d ⊕ I d) : Q i i = ((d : ℝ) - 1) * H i i := by
    cases i <;> simp [Q, H, G, F, P]; field_simp; ring
  have ratio (p : I d ⊕ I d → ℝ) : energy (diagonal p * Q) =
    ((d : ℝ) - 1) * energy (diagonal p * H) := by
    rw [proj_energy Q (Gh ..) hQ, proj_energy H (Gh ..) hH, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hdQ]
    ring
  let Z := diagonal (fun i => (l i)⁻¹)
  have hDZ : D * Z = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases h : i = j
    · subst j; simp [(hl i).ne']
    · simp [h]
  have hZD : Z * D = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases h : i = j
    · subst j; simp [(hl i).ne']
    · simp [h]
  let B := D * K * D
  have eigH : K * H = q • H := by simp [H, K, Gmul hd0, Gsmul]
  have eigQ : K⁻¹ * Q = t⁻¹ • Q := by
    rw [show K⁻¹ = _ from inv_eq_right_inv (Gunit hd0 hq.ne' ht.ne' hz.ne' hw.ne')]
    simp [Q, Gmul hd0, Gsmul]
  have bh : B * (Z * H) = q • (D * H) := by
    change D * K * D * (Z * H) = _
    rw [← Matrix.mul_assoc (D * K * D) Z H, Matrix.mul_assoc (D * K) D Z, hDZ, mul_one,
      Matrix.mul_assoc, eigH, Matrix.mul_smul]
  have bq : B⁻¹ * (D * Q) = t⁻¹ • (Z * Q) := by
    change (D * K * D)⁻¹ * (D * Q) = _
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, show D⁻¹ = Z from inv_eq_right_inv hDZ,
      ← Matrix.mul_assoc Z K⁻¹ Z,
      ← Matrix.mul_assoc (Z * K⁻¹ * Z) D Q, Matrix.mul_assoc (Z * K⁻¹) Z D, hZD, mul_one,
        Matrix.mul_assoc, eigQ, Matrix.mul_smul]
  have h₁ := energy_mul_le B (Z * H)
  rw [bh, energy_smul] at h₁
  have h₂ := energy_mul_le B⁻¹ (D * Q)
  rw [bq, energy_smul, ratio, ratio] at h₂
  have h₂' : t⁻¹ ^ 2 * energy (Z * H) ≤ ‖B⁻¹‖ ^ 2 * energy (D * H) := by
    apply le_of_mul_le_mul_left (a := (d : ℝ) - 1) _ hd1; linarith only [h₂]
  have hpos : 0 < energy (D * H) := by
    rw [proj_energy H (Gh ..) hH]
    let i : Fin d := ⟨0, hd0⟩
    have hHpos : H.PosSemidef := Gpsd hd0 zero_le_one le_rfl le_rfl le_rfl
    apply sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) hHpos.diag_nonneg)
    refine ⟨Sum.inl i, mem_univ _, mul_pos (sq_pos_of_pos (hl _)) ?_⟩
    simpa [H, G, F, P] using (inv_pos.mpr (show (0 : ℝ) < d by exact_mod_cast hd0))
  have hsq : (q / t) ^ 2 ≤ (‖B‖ * ‖B⁻¹‖) ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc (q / t) ^ 2 * energy (D * H) = t⁻¹ ^ 2 * (q ^ 2 * energy (D * H)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
         _ = ‖B‖ ^ 2 * (t⁻¹ ^ 2 * energy (Z * H)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left h₂' (sq_nonneg _)
         _ = _ := by ring
  exact (sq_le_sq₀ (div_pos hq ht).le (by positivity)).mp hsq

end Matrix.JacobiSharpness

open Matrix.JacobiSharpness in
/-- **Sharpness of the quadratic Jacobi comparison.** For $d\ge2$, put $t=\sqrt d$ and let $U$
be the all-ones $d\times d$ matrix. The block diagonal matrix $K$ with blocks $tI+U$ and
$I-U/(d+t)$ is real symmetric positive definite. For the Jacobi diagonal $J_{ii}=1/\sqrt{K_{ii}}$,
the spectral condition number of $JKJ$ is $d+t-1$. The positive diagonal $D$ with entries
$1/\sqrt{d+t}$ on the first block and $1$ on the second attains condition number $t+1$; no
positive diagonal congruence of $K$ has a smaller condition number. Here the condition number
is the product of the Euclidean operator norms of a matrix and its inverse.

Source: A. Jambulapati, J. Li, C. Musco, A. Sidford and K. Tian, *Fast and Near-Optimal Diagonal
Preconditioning*, read in arXiv:2008.01722v2, §3, Proposition 3 and its proof, printed p. 8
(https://arxiv.org/pdf/2008.01722v2#page=10), for this family, the Jacobi value $d+\sqrt d-1$,
and the $\Theta(\sqrt d)$ optimal condition number. The specified diagonal and its matching exact
upper and lower bounds $1+\sqrt d$ are derived here.

Source: A. Jambulapati, J. Li, C. Musco, K. Shiragur, A. Sidford and K. Tian, *Structured
Semidefinite Programming for Recovering Structured Preconditioners*, Advances in Neural Information
Processing Systems 36 (2023), 16991–17007 (https://doi.org/10.52202/075280-0743), the merger of
arXiv:2008.01722 with arXiv:1812.06295; its arXiv version, arXiv:2310.18265v1, Appendix C,
Proposition 8 and its proof, printed p. 56 (https://arxiv.org/pdf/2310.18265v1#page=58), gives
the same family, Jacobi value and asymptotic comparison. -/
public theorem Matrix.jacobi_quadratic_sharpness (d : ℕ) (hd : 2 ≤ d) :
    let t := Real.sqrt d
    let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun _ _ => 1
    let K := fromBlocks (t • 1 + U) 0 0 (1 - (d + t)⁻¹ • U)
    let J := diagonal fun i => (Real.sqrt (K i i))⁻¹
    let D := diagonal (Sum.elim (fun _ : Fin d => (Real.sqrt (d + t))⁻¹) (fun _ : Fin d => 1))
    K.PosDef ∧ ‖J * K * J‖ * ‖(J * K * J)⁻¹‖ = d + t - 1 ∧
      ‖D * K * D‖ * ‖(D * K * D)⁻¹‖ = t + 1 ∧
      ∀ l : Fin d ⊕ Fin d → ℝ, (∀ i, 0 < l i) →
        let B := diagonal l * K * diagonal l
        t + 1 ≤ ‖B‖ * ‖B⁻¹‖ := by
  intro t U K J D
  have hd0 : 0 < d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = d := Real.sq_sqrt (by positivity)
  let q : ℝ := d + t
  have hq : 0 < q := by dsimp [q]; positivity
  have hv : 0 < q - 1 := by dsimp [q]; linarith
  have hqf : q = t * (t + 1) := by dsimp [q]; nlinarith
  have hK : K = G d q t (t / q) 1 := by
    change fromBlocks _ 0 0 _ = fromBlocks _ 0 0 _; congr 1
    · ext i j; simp [F, P, U, q, hdne]
    · ext i j
      simp only [F, P, U, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, one_smul, mul_one]
      dsimp [q]; field_simp [hq.ne', hdne, show (d : ℝ) + t ≠ 0 from hq.ne']; ring
  have hj : J = diagonal (Sum.elim (fun _ : Fin d => (Real.sqrt (t + 1))⁻¹)
      (fun _ : Fin d => (Real.sqrt (1 - q⁻¹))⁻¹)) := by
    apply congrArg diagonal; funext i; cases i <;> simp [K, U, q]
  have hnorm {a : ℝ} (ha : 0 < a) : (Real.sqrt a)⁻¹ ^ 2 = a⁻¹ := by
    rw [inv_pow, Real.sq_sqrt ha.le]
  have hvq : 1 - q⁻¹ = (q - 1) / q := by field_simp
  have hbeta : 0 < 1 - q⁻¹ := hvq ▸ div_pos hv hq
  have hja : J * K * J = G d t (t / (t + 1)) (t / (q - 1)) (q / (q - 1)) := by
    rw [hj, hK, sandwich hd0, hnorm (by positivity), hnorm hbeta]; congr 1
    · rw [hqf]; field_simp
    · ring
    · rw [hvq]; field_simp
    · rw [hvq]; field_simp
  have hda : D * K * D = G d 1 (t / q) (t / q) 1 := by
    rw [hK, sandwich hd0, hnorm hq]; congr 1 <;> field_simp
  refine ⟨hK ▸ Gpd hd0 hq ht (div_pos ht hq) zero_lt_one, ?_, ?_, ?_⟩
  · rw [hja, cond hd0 (div_pos ht hv) ?_ ?_ ?_ ?_]
    · change t / (t / (q - 1)) = q - 1; field_simp
    · apply div_le_div_of_nonneg_left ht.le (by positivity); dsimp [q]; linarith
    · apply div_le_self ht.le; linarith
    · apply div_le_div_of_nonneg_right _ hv.le; dsimp [q]; linarith
    · apply (div_le_iff₀ hv).mpr; dsimp [q]; nlinarith [mul_nonneg (sub_nonneg.mpr hd') ht.le]
  · rw [hda, cond hd0 (div_pos ht hq) le_rfl ?_ ?_ le_rfl]
    · rw [hqf]; field_simp
    all_goals apply (div_le_iff₀ hq).mpr; dsimp [q]; linarith
  · intro l hl
    rw [hK]; have h := optimal hd hq ht (div_pos ht hq) zero_lt_one l hl
    rwa [show q / t = t + 1 by rw [hqf]; field_simp] at h
