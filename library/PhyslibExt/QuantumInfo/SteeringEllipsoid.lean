/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.RealSVD

/-!
# Two-qubit steering ellipsoid

## i. Conditioning

Bob's effect determines an unnormalized state on Alice. Its Pauli expectations, divided by the
probability of the outcome, are the coordinates of the steered Bloch vector.

## ii. Geometry

A fractional change of coordinates maps the closed unit ball onto itself. A subsequent affine
map gives the ellipsoid. Neither its linear factor nor its shape matrix needs to be invertible.
-/

noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExt.QuantumInfo.SteeringEllipsoid

/-- Real Pauli coordinates. -/
private abbrev V := Fin 3 → ℝ
/-- Linear maps on Pauli coordinates. -/
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
/-- The closed Euclidean unit ball, in coordinates. -/
private def ball : Set V := {x | x ⬝ᵥ x ≤ 1}
/-- The outer product $bb^T$. -/
private abbrev B (b : V) : M := vecMulVec b b
/-- Spatial part of the ball transformation. -/
private def D (b : V) (s : ℝ) : M := s • 1 + (1 + s)⁻¹ • B b
/-- The ball transformation in homogeneous coordinates. -/
private def boost (b : V) (s : ℝ) (x : V) : V := (1 + b ⬝ᵥ x)⁻¹ • (b + D b s *ᵥ x)

private lemma cs (b x : V) : (b ⬝ᵥ x) ^ 2 ≤ (b ⬝ᵥ b) * (x ⬝ᵥ x) := by
  simpa [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b x
private lemma denom {b x : V} (hb : b ⬝ᵥ b < 1) (hx : x ∈ ball) : 0 < 1 + b ⬝ᵥ x := by
  have h := cs b x
  have p : 0 ≤ b ⬝ᵥ b := by simpa using dotProduct_star_self_nonneg b
  have z := mul_le_mul_of_nonneg_left hx p
  change _ ≤ (1 : ℝ) at hx; nlinarith [sq_nonneg (1 + b ⬝ᵥ x)]
-- The following identities avoid choosing a direction for b when b = 0.
private lemma rank_one (u v w : V) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
private lemma D_tr (b : V) (s) : (D b s)ᵀ = D b s := by
  ext i j; simp [D, B, transpose_apply, Matrix.one_apply, vecMulVec_apply, eq_comm, mul_comm]
private lemma D_neg (b : V) (s) : D (-b) s = D b s := by ext i j; simp [D, B, vecMulVec_apply]
private lemma D_b {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) : D b s *ᵥ b = b := by
  rw [D, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, rank_one, h]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; nlinarith [sq_nonneg s]
private lemma D_sq {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) :
    D b s * D b s = s ^ 2 • (1 : M) + B b := by
  have r : B b * B b = (b ⬝ᵥ b) • B b := by
    rw [B, vecMulVec_mul_vecMulVec]; ext i j; simp [vecMulVec_apply]; ring
  rw [D, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, r, h, smul_smul]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; field_simp; ring
private lemma dot_D {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) (x) :
    b ⬝ᵥ D b s *ᵥ x = b ⬝ᵥ x := by
  nth_rw 1 [← D_tr b s]; rw [dotProduct_transpose_mulVec, D_b hs h, dotProduct_comm]
private lemma D_norm {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) (x) :
    (D b s *ᵥ x) ⬝ᵥ (D b s *ᵥ x) = s ^ 2 * (x ⬝ᵥ x) + (b ⬝ᵥ x) ^ 2 := by
  rw [← dotProduct_transpose_mulVec, D_tr, mulVec_mulVec, D_sq hs h, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, rank_one,
    dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm x b]; simp [pow_two]
private lemma boost_ball {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) {x : V}
    (hx : x ∈ ball) : boost b s x ∈ ball := by
  have den := denom (b := b) (by nlinarith) hx
  change boost b s x ⬝ᵥ boost b s x ≤ 1
  simp only [boost, smul_dotProduct, dotProduct_smul, smul_eq_mul, add_dotProduct, dotProduct_add]
  rw [dot_D hs h, dotProduct_comm (D b s *ᵥ x) b, dot_D hs h, D_norm hs h, h]
  change x ⬝ᵥ x ≤ 1 at hx; field_simp; nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hx)]
private lemma boost_dot {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) (x : V) :
    b ⬝ᵥ boost b s x = (1 - s ^ 2 + b ⬝ᵥ x) / (1 + b ⬝ᵥ x) := by
  simp [boost, dotProduct_smul, dotProduct_add, dot_D hs h, h, div_eq_inv_mul, mul_add]
private lemma boost_D {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) {x : V}
    (hx : x ∈ ball) :
    D b s *ᵥ boost b s x = b + (s ^ 2 / (1 + b ⬝ᵥ x)) • x := by
  have den := denom (b := b) (by nlinarith) hx
  rw [boost, Matrix.mulVec_smul, Matrix.mulVec_add, D_b hs h, mulVec_mulVec,
    D_sq hs h, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, rank_one]; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
private lemma boost_inv {b : V} {s : ℝ} (hs : 0 < s) (h : b ⬝ᵥ b = 1 - s ^ 2) {x : V}
    (hx : x ∈ ball) :
    boost (-b) s (boost b s x) = x := by
  have den := denom (b := b) (by nlinarith) hx
  change (1 + (-b) ⬝ᵥ boost b s x)⁻¹ • (-b + D (-b) s *ᵥ boost b s x) = x
  rw [neg_dotProduct, boost_dot hs h, D_neg, boost_D hs h hx]; ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have nz : 1 - (1 - s ^ 2 + b ⬝ᵥ x) / (1 + b ⬝ᵥ x) ≠ 0 := by
    intro eq; apply (ne_of_gt (sq_pos_of_pos hs)); field_simp at eq; nlinarith
  field_simp; ring

/-- Fractional conditional Bloch vector. -/
private def frac (a b : V) (T : M) (x : V) : V := (1 + b ⬝ᵥ x)⁻¹ • (a + T *ᵥ x)
/-- Center from the Pauli data. -/
private def center (a b : V) (T : M) := (1 - b ⬝ᵥ b)⁻¹ • (a - T *ᵥ b)
/-- Shape matrix from the Pauli data. -/
private def shape (a b : V) (T : M) : M :=
  let H := T - vecMulVec a b
  (1 - b ⬝ᵥ b)⁻¹ • (H * (1 + (1 - b ⬝ᵥ b)⁻¹ • B b) * Hᵀ)

-- Take the polar factor using an SVD, including when one or more singular values vanish.
private lemma polar_image (K : M) : (fun x ↦ K *ᵥ x) '' ball =
    (fun x ↦ CFC.sqrt (K * Kᵀ) *ᵥ x) '' ball := by
  obtain ⟨u, v, z, hz, _, _, eq⟩ := Matrix.exists_orthogonalGroup_rectangularDiagonal_antitone 3 3 K
  let S : M := diagonal z
  have ds : Matrix.of (fun i j : Fin 3 ↦ if i.val = j.val then z j else 0) = S := by
    ext i j; by_cases h : i = j
    · simp [S, h]
    · simp [S, h, show i.val ≠ j.val from fun e ↦ h (Fin.ext e)]
  rw [ds] at eq
  have vu := (Matrix.mem_orthogonalGroup_iff' _ _).mp v.2
  have tr : Sᵀ = S := diagonal_transpose _
  let R := (u : M) * S * (u : M)ᵀ
  have rpos : R.PosSemidef := (posSemidef_diagonal_iff.mpr hz).mul_mul_conjTranspose_same (u : M)
  have sq : R * R = K * Kᵀ := by
    rw [eq, transpose_mul, transpose_mul, transpose_transpose, tr]; dsimp only [R]
    have hu := (Matrix.mem_orthogonalGroup_iff' _ _).mp u.2
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (u : M)ᵀ (u : M), hu, Matrix.one_mul,
      ← Matrix.mul_assoc (v : M)ᵀ (v : M), vu]
  rw [CFC.sqrt_unique sq rpos.nonneg]
  have iso (U : orthogonalGroup (Fin 3) ℝ) : (fun x ↦ (U : M) *ᵥ x) '' ball = ball := by
    have hk := (mem_orthogonalGroup_iff' _ _).mp U.2
    have hl := (mem_orthogonalGroup_iff _ _).mp U.2
    have norm (A : M) (ha : Aᵀ * A = 1) (x : V) : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x := by
      rw [← dotProduct_transpose_mulVec, mulVec_mulVec, ha, Matrix.one_mulVec]
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (norm _ hk y).le.trans hy
    · intro hx; refine ⟨(U : M)ᵀ *ᵥ x, ?_, ?_⟩
      · exact (norm _ (by simpa using hl) x).le.trans hx
      · exact (mulVec_mulVec ..).trans (by rw [hl, Matrix.one_mulVec])
  have orb (A : M) (U : orthogonalGroup (Fin 3) ℝ) :
      (fun x ↦ (A * (U : M)) *ᵥ x) '' ball = (fun x ↦ A *ᵥ x) '' ball := by
    simp only [← mulVec_mulVec, ← Set.image_image, iso]
  have o (U : orthogonalGroup (Fin 3) ℝ) : (↑U⁻¹ : M) = (U : M)ᵀ := rfl
  rw [eq, ← o v, orb]; change _ = (fun x ↦ ((u : M) * S * (u : M)ᵀ) *ᵥ x) '' ball
  rw [← o u, orb]

private lemma geometry (a b : V) (T : M) (hb : b ⬝ᵥ b < 1) :
    frac a b T '' ball = (fun y ↦ center a b T + CFC.sqrt (shape a b T) *ᵥ y) '' ball := by
  let s := Real.sqrt (1 - b ⬝ᵥ b)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  have sq : s ^ 2 = 1 - b ⬝ᵥ b := Real.sq_sqrt (sub_pos.mpr hb).le
  have h : b ⬝ᵥ b = 1 - s ^ 2 := by linarith
  let H := T - vecMulVec a b
  let K := (s ^ 2)⁻¹ • (H * D b s)
  have factor : K * Kᵀ = shape a b T := by
    have ds : D b s * D b s = s ^ 2 • (1 + (s ^ 2)⁻¹ • B b) := by
      rw [D_sq hs h, smul_add, smul_smul]; simp [ne_of_gt hs]
    change ((s ^ 2)⁻¹ • (H * D b s)) * ((s ^ 2)⁻¹ • (H * D b s))ᵀ =
      (1 - b ⬝ᵥ b)⁻¹ • (H * (1 + (1 - b ⬝ᵥ b)⁻¹ • B b) * Hᵀ)
    rw [← sq, transpose_smul, transpose_mul, D_tr, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc,
      ← Matrix.mul_assoc (D b s), ds, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [ne_of_gt hs, smul_smul, mul_assoc]
  have pt (x : V) (hx : x ∈ ball) : frac a b T x = center a b T + K *ᵥ boost b s x := by
    have d := denom hb hx
    dsimp only [K, center, frac, H]; rw [← sq, Matrix.smul_mulVec, ← mulVec_mulVec, boost_D hs h hx,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.sub_mulVec,
      rank_one, rank_one, h]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have onto : boost b s '' ball = ball := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact boost_ball hs h hx
    · intro hy; have hn : (-b) ⬝ᵥ (-b) = 1 - s ^ 2 := by simpa using h
      refine ⟨boost (-b) s y, boost_ball hs hn hy, ?_⟩; simpa using boost_inv hs hn hy
  calc frac a b T '' ball = ((fun y ↦ center a b T + K *ᵥ y) ∘ boost b s) '' ball :=
         Set.image_congr (fun x hx ↦ pt x hx)
       _ = (fun x ↦ center a b T + x) '' ((fun y ↦ K *ᵥ y) '' ball) := by
         rw [Set.image_comp, onto, Set.image_image]
       _ = _ := by rw [polar_image, factor, Set.image_image]

/-- One-qubit observables. -/
private abbrev O := Matrix Qubit Qubit ℂ
/-- Pauli observables in coordinate order. -/
private abbrev pauli : Fin 3 → O := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
/-- Raw joint expectation (before conditioning). -/
private def joint (ρ : MState (Qubit × Qubit)) (L E : O) : ℝ := (ρ.m * (L ⊗ₖ E)).trace.re
/-- Unnormalized conditional state in the partial-trace formula. -/
private def post (ρ : MState (Qubit × Qubit)) (E : O) : O := (ρ.m * ((1 : O) ⊗ₖ E)).traceRight

private lemma post_pair (ρ : MState (Qubit × Qubit)) (L E : O) :
    ((post ρ E) * L).trace.re = joint ρ L E := by
  apply congrArg Complex.re; simp [post, Matrix.trace, Matrix.mul_apply, Matrix.traceRight,
    kroneckerMap_apply, Matrix.one_apply, Fin.sum_univ_two, Fintype.sum_prod_type]; ring

/-- The Pauli matrix with scalar part $t$ and real vector part $v$. -/
private def pencil (t : ℝ) (v : V) : O :=
  !![↑(t + v 2), (v 0 : ℂ) - Complex.I * v 1; (v 0 : ℂ) + Complex.I * v 1, ↑(t - v 2)]
private lemma pencil_H (t : ℝ) (v : V) : (pencil t v).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pencil, conjTranspose_apply]; ring
private lemma pencil_det (t : ℝ) (v : V) : (pencil t v).det.re = t ^ 2 - v ⬝ᵥ v := by
  simp [pencil, Matrix.det_fin_two, dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]
  ring
private lemma pencil_trace (t : ℝ) (v : V) : (pencil t v).trace.re = 2 * t := by
  simp [pencil, Matrix.trace, Fin.sum_univ_two]; ring
private lemma pencil_pos (t : ℝ) (v : V) : (pencil t v).PosSemidef ↔ 0 ≤ t ∧ v ⬝ᵥ v ≤ t ^ 2 := by
  have H := pencil_H t v
  have tr := congrArg Complex.re H.trace_eq_sum_eigenvalues
  have det := congrArg Complex.re H.det_eq_prod_eigenvalues
  rw [pencil_trace] at tr; rw [pencil_det] at det
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Complex.add_re] at tr det
  change 2 * t = H.eigenvalues 0 + H.eigenvalues 1 at tr
  change t ^ 2 - v ⬝ᵥ v = ((H.eigenvalues 0 : ℂ) * (H.eigenvalues 1 : ℂ)).re at det
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at det
  rw [H.posSemidef_iff_eigenvalues_nonneg]; change (∀ i, 0 ≤ H.eigenvalues i) ↔ _
  constructor
  · intro hp; constructor
    · linarith [hp 0, hp 1]
    · nlinarith [mul_nonneg (hp 0) (hp 1)]
  · rintro ⟨ht, hd⟩ i; fin_cases i
    · by_contra! hn; change H.eigenvalues 0 < 0 at hn
      have h1 : 0 < H.eigenvalues 1 := by linarith
      linarith [mul_neg_of_neg_of_pos hn h1]
    · by_contra! hn; change H.eigenvalues 1 < 0 at hn
      have h0 : 0 < H.eigenvalues 0 := by linarith
      linarith [mul_neg_of_pos_of_neg h0 hn]
private lemma expand (E : O) (hE : E.IsHermitian) : ∃ t v, E = pencil t v := by
  let v : V := ![(E 0 1).re, -(E 0 1).im, ((E 0 0).re - (E 1 1).re) / 2]
  refine ⟨((E 0 0).re + (E 1 1).re) / 2, v, ?_⟩
  have e (i j) := congrFun₂ hE.eq i j
  have im (i) : (E i i).im = 0 := by
    have h := congrArg Complex.im (e i i); simp [conjTranspose_apply] at h; linarith
  have off := e 0 1; simp only [conjTranspose_apply] at off
  have re := congrArg Complex.re off; have oi := congrArg Complex.im off
  simp at re oi; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pencil, v, Complex.mul_re, Complex.mul_im, im] <;> linarith
private lemma pencil_sum (t : ℝ) (v : V) : pencil t v = t • (1 : O) +
    v 0 • pauli 0 + v 1 • pauli 1 + v 2 • pauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pencil, pauli, Qubit.X, Qubit.Y, Qubit.Z,
    Complex.real_smul] <;> ring
private lemma joint_pencil (ρ : MState (Qubit × Qubit)) (L : O) (t : ℝ) (v : V) :
    joint ρ L (pencil t v) = t * joint ρ L 1 + (fun i ↦ joint ρ L (pauli i)) ⬝ᵥ v := by
  simp [joint, pencil_sum, kronecker_add, kronecker_smul, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_smul, Complex.real_smul, dotProduct, Fin.sum_univ_three]; ring
private lemma joint_one (ρ : MState (Qubit × Qubit)) : joint ρ 1 1 = 1 := by
  simp [joint]

private lemma pencil_compl (t : ℝ) (v : V) : 1 - pencil t v = pencil (1 - t) (-v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pencil]; all_goals ring

/-- **Bloch vectors reachable by measuring Bob.** For a binary measurement effect $0\le E\le I$, the
unnormalized conditional matrix of Alice is the partial trace of $\rho(I\otimes E)$. Divide by
its trace only for outcomes of strictly positive probability. The set contains the three Pauli
expectations of all such normalized matrices, in $X,Y,Z$ order.

Source: S. Jevtic, M. Pusey, D. Jennings and T. Rudolph, *Quantum Steering Ellipsoids*,
Phys. Rev. Lett. 113 (2014), 020402, [DOI](https://doi.org/10.1103/PhysRevLett.113.020402), read
in [arXiv:1303.4724v2, pp. 1–2](https://arxiv.org/pdf/1303.4724v2#page=2). -/
@[expose] public def reachable (ρ : MState (Qubit × Qubit)) : Set (Fin 3 → ℝ) :=
  {y | ∃ E : HermitianMat Qubit ℂ, 0 ≤ E ∧ E ≤ 1 ∧
    let A := (ρ.m * ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ E.mat)).traceRight
    let σ : Fin 3 → Matrix Qubit Qubit ℂ := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
    0 < A.trace.re ∧ ∀ i, y i = (A * σ i).trace.re / A.trace.re}

private lemma reach (ρ : MState (Qubit × Qubit)) (y : V) : y ∈ reachable ρ ↔
    ∃ E : O, E.PosSemidef ∧ (1 - E).PosSemidef ∧ 0 < joint ρ 1 E ∧
      ∀ i, y i = joint ρ (pauli i) E / joint ρ 1 E := by
  have tr (E : O) : (post ρ E).trace.re = joint ρ 1 E := by simpa using post_pair ρ 1 E
  constructor
  · rintro ⟨E, hp, h1, h, hy⟩
    change 0 < (post ρ E.mat).trace.re at h
    change ∀ i, y i = ((post ρ E.mat) * pauli i).trace.re / (post ρ E.mat).trace.re at hy
    exact ⟨E.mat, HermitianMat.zero_le_iff.mp hp, HermitianMat.zero_le_iff.mp (sub_nonneg.mpr h1),
      h.trans_eq (tr _), fun i ↦ by rw [hy, post_pair, tr]⟩
  · rintro ⟨E, hp, h1, h, hy⟩; let F : HermitianMat Qubit ℂ := ⟨E, hp.1⟩
    refine ⟨F, HermitianMat.zero_le_iff.mpr hp,
      sub_nonneg.mp (HermitianMat.zero_le_iff.mpr h1), ?_, ?_⟩
    · change 0 < (post ρ E).trace.re; rwa [tr]
    · intro i; change y i = ((post ρ E) * pauli i).trace.re / (post ρ E).trace.re
      rw [post_pair, tr, hy]

-- The scale of a nonzero effect cancels. Conversely, half of I + x·σ is always an effect.
private lemma operational (ρ : MState (Qubit × Qubit)) (a b : V) (T : M)
    (ha : ∀ i, joint ρ (pauli i) 1 = a i) (hb : ∀ i, joint ρ 1 (pauli i) = b i)
    (hT : ∀ i j, joint ρ (pauli i) (pauli j) = T i j) (strict : b ⬝ᵥ b < 1) :
    reachable ρ = frac a b T '' ball := by
  have pr (t : ℝ) (v : V) : joint ρ 1 (pencil t v) = t + b ⬝ᵥ v := by
    simp only [joint_pencil, joint_one, mul_one, hb]
  have num (t : ℝ) (v : V) (i) : joint ρ (pauli i) (pencil t v) = t * a i + (T *ᵥ v) i := by
    simp only [joint_pencil, ha, hT]; rfl
  have rescale (t : ℝ) (ht : 0 < t) (x : V) (hx : x ∈ ball) (i) :
      joint ρ (pauli i) (pencil t (t • x)) / joint ρ 1 (pencil t (t • x)) = frac a b T x i := by
    have d := denom strict hx; rw [pr, num, dotProduct_smul, Matrix.mulVec_smul]
    simp only [frac, Pi.smul_apply, smul_eq_mul, Pi.add_apply]; field_simp
  ext y; rw [reach]; constructor
  · rintro ⟨E, hp, _, prob, val⟩; obtain ⟨t, v, rfl⟩ := expand E hp.1
    obtain ⟨ht, hv⟩ := (pencil_pos t v).mp hp
    have ht' : 0 < t := by
      by_contra! h; have e : t = 0 := by linarith
      have vv : v ⬝ᵥ v = 0 := le_antisymm (by simpa [e] using hv)
        (by simpa using dotProduct_star_self_nonneg v)
      rw [pr, e, dotProduct_self_eq_zero.mp vv, dotProduct_zero] at prob; linarith
    let x := t⁻¹ • v; have v' : t • x = v := by simp [x, smul_smul, ne_of_gt ht']
    have hx : x ∈ ball := by
      change (t⁻¹ • v) ⬝ᵥ (t⁻¹ • v) ≤ 1
      rw [smul_dotProduct, dotProduct_smul]; change t⁻¹ * (t⁻¹ * (v ⬝ᵥ v)) ≤ 1
      field_simp; nlinarith
    refine ⟨x, hx, ?_⟩; ext i; rw [val, ← v']; exact (rescale t ht' x hx i).symm
  · rintro ⟨x, hx, rfl⟩; let v := (1 / 2 : ℝ) • x
    have bound : v ⬝ᵥ v ≤ (1 / 2 : ℝ) ^ 2 := by
      change ((1 / 2 : ℝ) • x) ⬝ᵥ ((1 / 2 : ℝ) • x) ≤ _; rw [smul_dotProduct, dotProduct_smul]
      change x ⬝ᵥ x ≤ 1 at hx; change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (x ⬝ᵥ x)) ≤ _; linarith
    refine ⟨pencil (1 / 2) v, (pencil_pos ..).mpr ⟨by norm_num, bound⟩, ?_, ?_, ?_⟩
    · rw [pencil_compl, pencil_pos]; simp only [neg_dotProduct, dotProduct_neg, neg_neg]
      constructor <;> linarith
    · rw [pr]; dsimp only [v]; rw [dotProduct_smul]
      change 0 < 1 / 2 + 1 / 2 * (b ⬝ᵥ x); linarith [denom strict hx]
    · exact fun i ↦ (rescale (1 / 2) (by norm_num) x hx i).symm

/-- **The steering ellipsoid of a two-qubit state.** Let $a,b$ be Alice's and Bob's local Bloch
vectors and $T$ the matrix of Pauli correlations. If $b^Tb<1$, the exact set Alice can be steered
to is the image of the closed unit ball under $y\mapsto c+\sqrt Q y$, with
$c=(a-Tb)/(1-b^Tb)$ and $Q=H(I+bb^T/(1-b^Tb))H^T/(1-b^Tb)$ for $H=T-ab^T$.
The shape $Q$ may be singular; there is no restriction to the interior or to pure outcomes.

Source: S. Jevtic, M. Pusey, D. Jennings and T. Rudolph, *Quantum Steering Ellipsoids*,
Phys. Rev. Lett. 113 (2014), 020402, [DOI](https://doi.org/10.1103/PhysRevLett.113.020402), read
in [arXiv:1303.4724v2, Eq. (2), p. 2](https://arxiv.org/pdf/1303.4724v2#page=2). The authors
include degenerate ellipsoids on p. 2 and discuss disks and segments in the appendix, p. 13. -/
public theorem reachable_eq_ellipsoid (ρ : MState (Qubit × Qubit)) :
    let σ : Fin 3 → Matrix Qubit Qubit ℂ := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
    let a := fun i ↦ (ρ.m * (σ i ⊗ₖ 1)).trace.re
    let b := fun i ↦ (ρ.m * (1 ⊗ₖ σ i)).trace.re
    let T := Matrix.of fun i j ↦ (ρ.m * (σ i ⊗ₖ σ j)).trace.re
    let r := 1 - b ⬝ᵥ b
    let H := T - vecMulVec a b
    let Q := r⁻¹ • (H * (1 + r⁻¹ • vecMulVec b b) * Hᵀ)
    b ⬝ᵥ b < 1 → reachable ρ = (fun y ↦ r⁻¹ • (a - T *ᵥ b) + CFC.sqrt Q *ᵥ y) ''
      {y : Fin 3 → ℝ | y ⬝ᵥ y ≤ 1} := by
  intro σ a b T r H Q hb
  exact (operational ρ a b T (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hb).trans
    (geometry a b T hb)

end PhyslibExt.QuantumInfo.SteeringEllipsoid
