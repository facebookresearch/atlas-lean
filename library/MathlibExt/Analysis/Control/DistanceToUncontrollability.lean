/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import MathlibExt.Analysis.InnerProductSpace.EckartYoung
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Eising's distance to uncontrollability

Perturb the whole complex pair with the spectral norm of the horizontal concatenation. The
complex Hautus test identifies uncontrollable pairs with pencils losing full row rank at some
shift. For each fixed shift Eckart–Young gives the distance to the closed set of deficient
blocks. The least singular value grows at least as fast as the shift modulus minus the norm
of the state matrix; minimization over a compact disk thus suffices. Both minima are attained.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MathlibExt.Analysis.Control
namespace Uncontrollability

variable {n m : ℕ}

private abbrev M (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
private abbrev Wide (n m : ℕ) := Matrix (Fin n) (Fin n ⊕ Fin m) ℂ

private lemma full_iff {κ : Type*} [Fintype κ] (P : Matrix (Fin n) κ ℂ) :
    P.rank = n ↔ ∀ w : Fin n → ℂ, w ᵥ* P = 0 → w = 0 := by
  have h : P.rank = n ↔ LinearIndependent ℂ P.row := by
    rw [P.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
      eq_comm]; rfl
  rw [h, ← Matrix.vecMul_injective_iff]
  constructor
  · intro hi w hw; apply hi; simpa using hw
  · intro h x y he
    change x ᵥ* P = y ᵥ* P at he
    apply sub_eq_zero.mp; apply h; rw [sub_vecMul, he, sub_self]

private lemma power_mem (A : M n n) (B : M n m) (k : ℕ) (j : Fin m) :
    (A ^ k * B).col j ∈ Submodule.span ℂ (Set.range (reachabilityMatrix A B n).col) := by
  let N := n + k + 1
  have h := (discrete_reachability_and_null_controllability_of_field A B).2.2.2.2.2.2.1 N
    (by dsimp [N]; omega)
  rw [← h]
  exact Submodule.subset_span ⟨(⟨k, by dsimp [N]; omega⟩, j), rfl⟩

private lemma all_powers (A : M n n) (B : M n m) (w : Fin n → ℂ) :
    w ᵥ* reachabilityMatrix A B n = 0 ↔ ∀ k : ℕ, w ᵥ* (A ^ k * B) = 0 := by
  constructor
  · intro h
    let L : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ w ⬝ᵥ x
        map_add' := fun _ _ ↦ dotProduct_add ..
        map_smul' := fun _ _ ↦ dotProduct_smul .. }
    have hs : Submodule.span ℂ (Set.range (reachabilityMatrix A B n).col) ≤ L.ker := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact congrFun h j
    intro k; funext j; exact hs (power_mem A B k j)
  · intro h; funext ⟨k, j⟩; exact congrFun (h k.val) j

end Uncontrollability

open Uncontrollability in
/-- **Complex Kalman–Hautus rank equivalence.** The state-dimension reachability matrix has
full row rank exactly when every complex shift of the Hautus pencil has full row rank.

Source: proved here over the complex field using stabilization of the column span in the
existing finite-horizon reachability theorem. The invariant-subspace argument is the complex
counterpart of the real-input theorem `kalman_matrix_iff_hautus` in `Hautus.lean`. -/
theorem complex_kalman_rank_iff_hautus {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) :
    (reachabilityMatrix A B n).rank = n ↔ ∀ z : ℂ, (fromCols (A - z • 1) B).rank = n := by
  constructor
  · intro h z; apply (full_iff _).mpr; intro w hw
    have heig : w ᵥ* A = z • w := by
      have hv : w ᵥ* (A - z • 1) = 0 := funext fun i ↦ congrFun hw (Sum.inl i)
      apply sub_eq_zero.mp; simpa [vecMul_sub, vecMul_smul] using hv
    have hB : w ᵥ* B = 0 := funext fun j ↦ congrFun hw (Sum.inr j)
    apply (full_iff _).mp h w; apply (all_powers A B w).mpr
    intro k
    have hk : w ᵥ* A ^ k = z ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, heig, smul_smul, pow_succ]
    rw [← vecMul_vecMul, hk, smul_vecMul, hB, smul_zero]
  · intro hall; apply (full_iff _).mpr; intro w hw; by_contra hn
    let K : Submodule ℂ (Fin n → ℂ) := ⨅ k : ℕ, (vecMulLinear (A ^ k * B)).ker
    have mem (v) : v ∈ K ↔ ∀ k : ℕ, v ᵥ* (A ^ k * B) = 0 := by simp [K, Submodule.mem_iInf]
    have hK := (mem w).mpr ((all_powers A B w).mp hw)
    have : Nontrivial K := ⟨⟨⟨w, hK⟩, 0, fun h ↦ hn (congrArg Subtype.val h)⟩⟩
    have hmap : Set.MapsTo (vecMulLinear A) K K := by
      intro v hv; apply (mem _).mpr; intro k
      have h := (mem v).mp hv (k + 1)
      rw [pow_succ', Matrix.mul_assoc, ← vecMul_vecMul] at h; exact h
    let g := (vecMulLinear A).restrict hmap
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue g
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have he : v.val ᵥ* A = z • v.val := congrArg Subtype.val hv.apply_eq_smul
    have hB : v.val ᵥ* B = 0 := by simpa using (mem v.val).mp v.property 0
    have hshift : v.val ᵥ* (A - z • 1) = 0 := by simp [vecMul_sub, vecMul_smul, he]
    apply hv.2; apply Subtype.ext; apply (full_iff _).mp (hall z)
    funext j; cases j with
    | inl j => exact congrFun hshift j
    | inr j => exact congrFun hB j

namespace Uncontrollability

open MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted

variable {n m : ℕ}

private noncomputable def sigma (P : Wide n m) := (toEuclideanLin P).singularValues (n - 1)
private def deficient (n m : ℕ) : Set (Wide n m) := {P | P.rank ≤ n - 1}

private lemma rank_lin (P : Wide n m) : Module.finrank ℂ (toEuclideanLin P).range = P.rank :=
  (P.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℂ).toBasis
    (EuclideanSpace.basisFun _ ℂ).toBasis).symm

private lemma sigma_dist (P : Wide n m) : sigma P = Metric.infDist P (deficient n m) := by
  classical
  let k := n - 1
  have hne : (deficient n m).Nonempty := ⟨0, by simp [deficient]⟩
  let D := {r : ℝ | ∃ S : EuclideanSpace ℂ (Fin n ⊕ Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin n),
    Module.finrank ℂ S.range ≤ k ∧ r = ‖(toEuclideanLin P - S).toContinuousLinearMap‖}
  have hey : sInf D = sigma P := eckartYoung_best_rank_approx_operator_norm _ _
  rw [← hey]; apply le_antisymm
  · apply (Metric.le_infDist hne).mpr; intro Q hQ
    apply csInf_le (s := D) ⟨0, fun r ⟨S, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
    refine ⟨toEuclideanLin Q, (rank_lin Q) ▸ hQ, ?_⟩
    rw [dist_eq_norm, Matrix.l2_opNorm_def]; simp only [LinearEquiv.trans_apply, map_sub]
  · apply le_csInf
    · exact ⟨_, 0, by rw [LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _, rfl⟩
    · rintro r ⟨S, hS, rfl⟩
      let Q : Wide n m := toEuclideanLin.symm S
      have he : toEuclideanLin Q = S := LinearEquiv.apply_symm_apply ..
      have hQ : Q ∈ deficient n m := by change Q.rank ≤ k; rw [← rank_lin, he]; exact hS
      have hb := Metric.infDist_le_dist_of_mem (x := P) hQ
      rw [dist_eq_norm, Matrix.l2_opNorm_def] at hb
      simpa only [LinearEquiv.trans_apply, map_sub, he] using hb

private lemma fixed (P : Wide n m) : ∃ Q ∈ deficient n m, ‖P - Q‖ = sigma P := by
  have hcont : Continuous (sigma (n := n) (m := m)) := by
    simpa only [funext (sigma_dist (n := n) (m := m))] using
      Metric.continuous_infDist_pt (deficient n m)
  have hclosed : IsClosed (deficient n m) := by
    have he : deficient n m = {P | sigma P = 0} := by
      ext P
      simp only [deficient, Set.mem_ofPred_eq, sigma,
        LinearMap.singularValues_eq_zero_iff_le_finrank_range, rank_lin]
    rw [he]; exact isClosed_eq hcont continuous_const
  have : ProperSpace (Wide n m) := FiniteDimensional.proper ℂ _
  obtain ⟨Q, hQ, hval⟩ := hclosed.exists_infDist_eq_dist
    (show (deficient n m).Nonempty from ⟨0, by simp [deficient]⟩) P
  exact ⟨Q, hQ, by rw [sigma_dist, hval, dist_eq_norm]⟩

private def pencil (A : M n n) (B : M n m) (z : ℂ) : Wide n m := fromCols (A - z • 1) B

-- The first square block of a deficient competitor has a nontrivial kernel. Pad a kernel
-- vector with zeros in the input coordinates; testing on it gives the growth estimate.
private lemma coercive_bound (A : M n n) (B : M n m) (hn : 0 < n) (z : ℂ) :
    ‖z‖ ≤ ‖A‖ + sigma (pencil A B z) := by
  obtain ⟨Q, hQ, hd⟩ := fixed (pencil A B z)
  let L : M n n := Q.submatrix id Sum.inl
  have hr : L.rank < n := lt_of_le_of_lt (Q.rank_submatrix_le id Sum.inl)
    (by change Q.rank ≤ n - 1 at hQ; omega)
  have hsing : L.det = 0 := by
    by_contra h
    have he := Matrix.rank_of_det_ne_zero (A := L) h
    simp at he; omega
  obtain ⟨x, hx, hker⟩ := L.exists_mulVec_eq_zero_iff.mpr hsing
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  let v : EuclideanSpace ℂ (Fin n ⊕ Fin m) := WithLp.toLp 2 (Sum.elim x (fun _ ↦ 0))
  have hv : ‖v‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [v, u, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (fun h ↦ hx (congrArg WithLp.ofLp h))
  have hzero : Q *ᵥ (WithLp.ofLp v) = 0 := by
    funext i
    have h := congrFun hker i
    simpa [v, mulVec, dotProduct, Fintype.sum_sum_type, L, submatrix_apply] using h
  have he : (pencil A B z - Q) *ᵥ (WithLp.ofLp v) = A *ᵥ x - z • x := by
    rw [sub_mulVec, hzero, sub_zero]; dsimp only [pencil, v]
    rw [fromCols_mulVec_sumElim, sub_mulVec, smul_mulVec, one_mulVec]
    change _ + B *ᵥ (0 : Fin m → ℂ) = _; rw [mulVec_zero, add_zero]
  let a : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (A *ᵥ x)
  have hb := (pencil A B z - Q).l2_opNorm_mulVec v
  change ‖WithLp.toLp 2 ((pencil A B z - Q) *ᵥ (WithLp.ofLp v))‖ ≤ _ at hb
  rw [he, hv, hd] at hb
  change ‖a - z • u‖ ≤ _ at hb
  have hc := A.l2_opNorm_mulVec u
  change ‖a‖ ≤ ‖A‖ * ‖u‖ at hc
  have hh := norm_sub_le a (a - z • u)
  rw [sub_sub_cancel, norm_smul] at hh
  apply le_of_mul_le_mul_right _ hu
  linarith only [hh, hb, hc, add_mul ‖A‖ (sigma (pencil A B z)) ‖u‖]

private lemma shifted (A : M n n) (B : M n m) (z : ℂ) :
    pencil A B z = fromCols A B - z • fromCols (1 : M n n) (0 : M n m) := by
  ext i j; cases j <;> simp [pencil, fromCols, Matrix.sub_apply, Matrix.smul_apply]

private lemma shift_add (A E : M n n) (B F : M n m) (z : ℂ) :
    pencil (A + E) (B + F) z = pencil A B z + fromCols E F := by
  ext i j; cases j <;> simp [pencil, fromCols, Matrix.sub_apply, Matrix.add_apply]; abel

private lemma attain_shift (A : M n n) (B : M n m) (hn : 0 < n) :
    ∃ z : ℂ, ∀ w : ℂ, sigma (pencil A B z) ≤ sigma (pencil A B w) := by
  let f := fun z ↦ sigma (pencil A B z)
  have hf : Continuous f := by
    have hc : Continuous (fun z : ℂ ↦ fromCols A B - z • fromCols (1 : M n n) (0 : M n m)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa only [f, sigma_dist, shifted, Function.comp_def] using
      (Metric.continuous_infDist_pt (deficient n m)).comp hc
  let R := ‖A‖ + f 0
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _)
    ((toEuclideanLin (pencil A B 0)).singularValues_nonneg _)
  obtain ⟨z, _, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR) hf.continuousOn
  refine ⟨z, fun w ↦ ?_⟩
  by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R
  · exact hmin hw
  · have hl : R < ‖w‖ := by simpa [Metric.mem_closedBall] using hw
    have hz0 : f z ≤ f 0 := hmin (Metric.mem_closedBall_self hR)
    have hw' := coercive_bound A B hn w
    change f z ≤ f w
    change ‖A‖ + f 0 < ‖w‖ at hl
    change ‖w‖ ≤ ‖A‖ + f w at hw'; linarith

end Uncontrollability

open Uncontrollability in
/-- **Eising's distance to uncontrollability for a complex matrix pair.**
Let $A$ be $n\times n$ with $n\ge 1$ and $B$ be $n\times m$. Among complex perturbations $E,F$
for which the Kalman reachability matrix of $(A+E,B+F)$ loses full row rank, the smallest
spectral norm $\|[E\ F]\|_2$ equals the minimum over $z\in\mathbb C$ of the smallest singular
value of $[A-zI\ B]$. Both minima are attained, and the singular value tends to infinity as
$|z|$ tends to infinity. Singular values are in decreasing order: index
$n-1$ is the last of the $n$ row-side values, not one of the additional domain-side zeros.

Source: stated in T. Mitchell, *Fast interpolation-based globality certificates for computing
Kreiss constants and the distance to uncontrollability*, SIAM Journal on Matrix Analysis and
Applications 42 (2021), 578–607 (https://doi.org/10.1137/20M1358955), read in arXiv:1910.01069v3,
(1.2), p. 2 (https://arxiv.org/pdf/1910.01069v3#page=2). Mitchell attributes the distance
notion to C. Paige and the formula to R. Eising; those papers were not read. The case of
zero input coordinates is included here using the Kalman rank criterion. -/
theorem eising_distance_to_uncontrollability {n m : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ) :
    let f (z : ℂ) := (toEuclideanLin (fromCols (A - z • 1) B)).singularValues (n - 1)
    ∃ z : ℂ, IsLeast (Set.range f) (f z) ∧ (IsLeast {r : ℝ |
      ∃ E : Matrix (Fin n) (Fin n) ℂ, ∃ F : Matrix (Fin n) (Fin m) ℂ,
        (reachabilityMatrix (A + E) (B + F) n).rank ≠ n ∧ ‖fromCols E F‖ = r} (f z)) ∧
      Filter.Tendsto f (Filter.cocompact ℂ) Filter.atTop := by
  obtain ⟨z, hz⟩ := attain_shift A B hn
  let P := pencil A B z
  obtain ⟨Q, hQ, hval⟩ := fixed P
  let D := Q - P
  let E := D.submatrix id Sum.inl
  let F := D.submatrix id Sum.inr
  have hD : fromCols E F = D := by ext i j; cases j <;> rfl
  have heu : (reachabilityMatrix (A + E) (B + F) n).rank ≠ n := by
    intro h
    have hfull := (complex_kalman_rank_iff_hautus _ _).mp h z
    change (pencil (A + E) (B + F) z).rank = n at hfull
    rw [shift_add, hD, show pencil A B z + (Q - P) = Q by change P + (Q - P) = Q; abel] at hfull
    change Q.rank ≤ n - 1 at hQ; omega
  have growth : Filter.Tendsto (fun w ↦ sigma (pencil A B w))
      (Filter.cocompact ℂ) Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro t
    have hnorm : Filter.Tendsto (fun w : ℂ ↦ ‖w‖) (Filter.cocompact ℂ) Filter.atTop :=
      tendsto_norm_cocompact_atTop
    apply (Filter.tendsto_atTop.mp hnorm (‖A‖ + t)).mono
    intro w hw
    have h := coercive_bound A B hn w
    exact le_of_add_le_add_left (hw.trans h)
  refine ⟨z, ⟨⟨z, rfl⟩, fun t ⟨w, hw⟩ ↦ hw ▸ hz w⟩, ⟨⟨E, F, heu, ?_⟩, ?_⟩, growth⟩
  · rw [hD]; exact (norm_sub_rev Q P).trans hval
  · rintro t ⟨E', F', hu, rfl⟩
    obtain ⟨w, hw⟩ := not_forall.mp (fun h ↦ hu ((complex_kalman_rank_iff_hautus _ _).mpr h))
    let P' := pencil A B w
    let Q' := pencil (A + E') (B + F') w
    have hlt : Q' ∈ deficient n m := by
      have hle := Q'.rank_le_card_height
      change Q'.rank ≠ n at hw
      change Q'.rank ≤ n - 1; simp only [Fintype.card_fin] at hle; omega
    have hb := Metric.infDist_le_dist_of_mem (x := P') hlt
    rw [← sigma_dist, dist_eq_norm] at hb
    apply (hz w).trans; apply hb.trans_eq
    change ‖P' - Q'‖ = _; dsimp only [P', Q']; rw [shift_add, sub_add_cancel_left, norm_neg]

end MathlibExt.Analysis.Control
