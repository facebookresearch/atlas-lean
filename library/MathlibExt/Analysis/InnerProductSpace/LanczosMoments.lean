/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.Arnoldi
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Moment exactness of a finite Lanczos compression

The first $k$ powers starting at exponent zero lie in the Krylov subspace. Their coordinates,
plus the projected coordinates of one additional power, can be computed using the compression.
Splitting a scalar moment across its inner product gives exactness through degree $2k-1$.
-/

public section

open Finset Submodule InnerProductSpace Polynomial Matrix

namespace MathlibExt.Analysis.InnerProductSpace.Arnoldi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

private lemma power_expansion (T : E →ₗ[ℝ] E) (r : E)
    (h : LinearIndependent ℝ (krylovVec T r (n + 1))) {d : ℕ} (hd : d ≤ n) :
    (T ^ d) r = ∑ i, ⟪arnoldiVec T r (n + 1) i, (T ^ d) r⟫ • arnoldiVec T r (n + 1) i := by
  let j : Fin (n + 1) := ⟨d, by omega⟩
  apply eq_sum_inner_smul_of_mem_span (orthonormal_arnoldiVec h)
  apply span_mono (Set.image_subset_range _ (Set.Iic j))
  rw [span_arnoldiVec_Iic]; exact subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩

-- The last exponent d=n+1 need not have a Krylov expansion. Only its coordinates against
-- the Arnoldi vectors are asserted; expanding its predecessor suffices for the extra degree.
private lemma power_coordinate (T : E →ₗ[ℝ] E) (r : E) (hr : ‖r‖ = 1)
    (h : LinearIndependent ℝ (krylovVec T r (n + 1))) {d : ℕ} (hd : d ≤ n + 1)
    (i : Fin (n + 1)) :
    ⟪arnoldiVec T r (n + 1) i, (T ^ d) r⟫ = (hessenberg T r (n + 1) ^ d) i 0 := by
  let q := arnoldiVec T r (n + 1)
  let H := hessenberg T r (n + 1)
  change ⟪q i, (T ^ d) r⟫ = (H ^ d) i 0
  induction d generalizing i with
  | zero =>
    have h₀ : q 0 = r := by
      let f := krylovVec T r (n + 1)
      change gramSchmidtNormed ℝ f 0 = r
      rw [gramSchmidtNormed, show gramSchmidt ℝ f 0 = f 0 from gramSchmidt_bot ℝ f]
      simp [f, krylovVec, hr]
    simp only [pow_zero, one_apply_eq_self, Matrix.one_apply]
    rw [← h₀]; exact orthonormal_iff_ite.mp (orthonormal_arnoldiVec h) i 0
  | succ d ih =>
    have hex := power_expansion T r h (d := d) (by omega)
    rw [pow_succ' T, mul_apply_eq_comp, hex, map_sum, inner_sum, pow_succ' H, Matrix.mul_apply]
    apply sum_congr rfl; intro j _
    rw [map_smul, real_inner_smul_right, ih (by omega)]; apply mul_comm

private lemma moment (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (r : E) (hr : ‖r‖ = 1)
    (h : LinearIndependent ℝ (krylovVec T r (n + 1))) {d : ℕ} (hd : d ≤ 2 * n + 1) :
    ⟪r, (T ^ d) r⟫ = (hessenberg T r (n + 1) ^ d) 0 0 := by
  let a := min d n
  let b := d - a
  have ha : a ≤ n := min_le_right _ _
  have hb : b ≤ n + 1 := by dsimp [b, a]; omega
  have e : d = a + b := by dsimp [b, a]; omega
  let H := hessenberg T r (n + 1)
  have hs : H.IsSymm := by
    ext i j; change ⟪arnoldiVec T r _ j, T (arnoldiVec T r _ i)⟫ = _
    rw [← hT, real_inner_comm]; rfl
  rw [e, pow_add, mul_apply_eq_comp, ← hT.pow a, pow_add, Matrix.mul_apply]
  conv_lhs => lhs; rw [power_expansion T r h ha]
  rw [sum_inner]; apply sum_congr rfl; intro i _
  rw [real_inner_smul_left, power_coordinate T r hr h (ha.trans (Nat.le_succ _)),
    power_coordinate T r hr h hb, (hs.pow a).apply 0 i]

/-- **Polynomial moment exactness of the Lanczos compression.**
Let $T$ be a symmetric linear operator on a real inner product space and $r$ a unit vector.
Suppose the first $k$ Krylov vectors $r,Tr,\ldots,T^{k-1}r$ are linearly independent, with
$k=n+1$. For their Arnoldi compression $H$, the scalar moment $\langle r,p(T)r\rangle$
equals the first diagonal entry of $p(H)$ for every real polynomial of degree at most $2k-1$.
This is a scalar identity; the last power need not belong to the Krylov subspace.

Source: T. Chen, *The Lanczos algorithm for matrix functions: a handbook for scientists*,
arXiv:2410.11090v2, §7.1, Definition 7.1 and Corollary 7.3, pp. 51–52
(https://arxiv.org/pdf/2410.11090v2), for real symmetric matrices. The proof here uses only
finitely many Krylov vectors and extends to arbitrary real inner product spaces. -/
theorem lanczos_moment_exactness (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (r : E) (hr : ‖r‖ = 1)
    (h : LinearIndependent ℝ (krylovVec T r (n + 1))) (p : ℝ[X]) (hp : p.natDegree ≤ 2 * n + 1) :
    ⟪r, (aeval T p) r⟫ = (aeval (hessenberg T r (n + 1)) p) 0 0 := by
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    real_inner_smul_right, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply sum_congr rfl; intro d hd; rw [moment T hT r hr h (by have := mem_range.mp hd; omega)]

end MathlibExt.Analysis.InnerProductSpace.Arnoldi
