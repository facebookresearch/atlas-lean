/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Perfect one-way local discrimination of an orthogonal pair

## i. Protocol

Alice measures in a basis and sends its index to Bob. Bob chooses a binary projective
measurement from that index. Branch vectors are unnormalized, so a zero-probability outcome
needs no conditional probability or arbitrary normalization.

## ii. Proof

The trace-zero overlap matrix can be given a zero diagonal by unitary similarity. Convexity
of the numerical range supplies the first basis vector. Compress to its orthogonal complement
and repeat; the operator need not be normal or preserve the complement.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder

namespace PhyslibExt.QuantumInfo.OneWayDiscrimination

/-- Alice's square matrices. -/
private abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
/-- Euclidean column space for Alice. -/
private abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)

open MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted in
private lemma zero_expect {n : ℕ} (A : M (n + 1)) (h : A.trace = 0) :
    ∃ x : E (n + 1), ‖x‖ = 1 ∧ star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = 0 := by
  let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have basis (i : Fin (n + 1)) : star (A i i) ∈ numericalRange T := by
    let e := EuclideanSpace.single i (1 : ℂ)
    refine ⟨e, by simp [e], ?_⟩
    change inner ℂ (Matrix.toEuclideanLin A e) (EuclideanSpace.single i 1) = _
    rw [EuclideanSpace.inner_single_right]; change 1 * star ((A *ᵥ Pi.single i 1) i) = _
    simp
  let w := ((n + 1 : ℝ))⁻¹
  have hw : ∑ _ : Fin (n + 1), w = 1 := by simp [w]; field_simp
  have cv := (toeplitz_hausdorff_general T).sum_mem (t := Finset.univ) (w := fun _ ↦ w)
    (fun _ _ ↦ by dsimp [w]; positivity) hw (fun i _ ↦ basis i)
  have z : ∑ i, w • star (A i i) = 0 := by
    rw [← Finset.smul_sum, ← star_sum]; change w • star A.trace = 0; rw [h, star_zero, smul_zero]
  rw [z] at cv; obtain ⟨x, hx, e⟩ := cv; refine ⟨x, hx, ?_⟩
  have e' := congrArg (starRingEnd ℂ) e
  change (starRingEnd ℂ) (x.ofLp ⬝ᵥ star (A *ᵥ x.ofLp)) = (starRingEnd ℂ) 0 at e'
  simpa [dotProduct] using e'

private lemma first_zero {n : ℕ} (A : M (n + 1)) (h : A.trace = 0) :
    ∃ U : unitaryGroup (Fin (n + 1)) ℂ, (U.valᴴ * A * U.val) 0 0 = 0 := by
  obtain ⟨x, hx, ex⟩ := zero_expect A h
  let f : Fin (n + 1) → E (n + 1) := fun _ ↦ x
  have orth : Orthonormal ℂ (({0} : Set (Fin (n + 1))).domRestrict f) := by
    rw [orthonormal_iff_ite]; intro i j; have e : i = j := Subsingleton.elim ..
    subst j; change inner ℂ x x = if _ then _ else _; simp [inner_self_eq_norm_sq_to_K, hx]
  obtain ⟨b, hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let c := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  let U := c.toBasis.toMatrix b.toBasis
  refine ⟨⟨U, c.toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  have col (i : Fin (n + 1)) : U i 0 = x i := by
    change b 0 i = x i; rw [hb 0 (Set.mem_singleton 0)]
  rw [Matrix.mul_assoc, Matrix.mul_apply]; simpa [col, Matrix.mul_apply, conjTranspose_apply,
    mulVec, dotProduct] using ex

-- Conjugating the trailing block cannot disturb the new first diagonal entry.
private lemma hollow (n : ℕ) (A : M n) (h : A.trace = 0) :
    ∃ U : unitaryGroup (Fin n) ℂ, ∀ i, (U.valᴴ * A * U.val) i i = 0 := by
  induction n with
  | zero => exact ⟨1, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨U, hu⟩ := first_zero A h
    let B := U.valᴴ * A * U.val
    have tr : B.trace = 0 := by
      change (U.valᴴ * A * U.val).trace = 0
      have u : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.2
      rw [trace_mul_cycle, u, one_mul, h]
    let C := B.submatrix Fin.succ Fin.succ
    have hc : C.trace = 0 := by
      change ∑ i : Fin n, B i.succ i.succ = 0
      change ∑ i, B i i = 0 at tr
      rw [Fin.sum_univ_succ, show B 0 0 = 0 from hu, zero_add] at tr; exact tr
    obtain ⟨V, hv⟩ := ih C hc
    let S : M (n + 1) := of (Fin.cons (Pi.single 0 1) (fun i ↦ Fin.cons 0 (V.val i)))
    have s00 : S 0 0 = 1 := by simp [S]
    have s0 (j : Fin n) : S 0 j.succ = 0 := by simp [S]
    have ss (i : Fin n) : S i.succ 0 = 0 := by simp [S]
    have st (i j : Fin n) : S i.succ j.succ = V.val i j := by simp [S]
    have unit : S ∈ unitaryGroup (Fin (n + 1)) ℂ := by
      rw [mem_unitaryGroup_iff]; change S * Sᴴ = 1; ext i j
      have uv : V.val * V.valᴴ = 1 := mem_unitaryGroup_iff.mp V.2
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, s00, s0]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, s00, s0, ss,
          Ne.symm (Fin.succ_ne_zero b)]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, s00, s0, ss]
      · simpa [Matrix.mul_apply, Fin.sum_univ_succ, ss, st, Matrix.one_apply] using
          congrFun (congrFun uv a) b
    refine ⟨U * ⟨S, unit⟩, fun i ↦ ?_⟩
    change ((U.val * S)ᴴ * A * (U.val * S)) i i = 0
    have e : (U.val * S)ᴴ * A * (U.val * S) = Sᴴ * B * S := by
      rw [conjTranspose_mul]; dsimp [B]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_assoc]; refine Fin.cases ?_ (fun j ↦ ?_) i
    · have b0 : B 0 0 = 0 := hu
      simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_succ, s00, ss, b0]
    · have v := hv j; rw [Matrix.mul_assoc] at v
      simpa only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_succ, s0, st, star_zero,
        zero_mul, mul_zero, add_zero, zero_add, C, submatrix_apply] using v

/-- **Bob's branch after Alice measures.** If the columns of $U$ are Alice's measurement basis,
branch $i$ has unnormalized amplitude $x_i(b)=\sum_a\overline{U_{ai}}\,\psi(a,b)$. Its squared
norm is the probability of Alice's outcome; the zero vector is allowed.

Source: J. Walgate, A. J. Short, L. Hardy and V. Vedral, *Local Distinguishability of Multipartite
Orthogonal Quantum States*, Phys. Rev. Lett. 85 (2000), no. 23, 4972–4975,
[DOI](https://doi.org/10.1103/PhysRevLett.85.4972), read in arXiv:quant-ph/0007098v1,
[Eqs. (1)–(3), p. 1](https://arxiv.org/pdf/quant-ph/0007098v1#page=1). -/
@[expose] public def branch {d m : ℕ} (U : unitaryGroup (Fin d) ℂ) (ψ : Ket (Fin d × Fin m))
    (i : Fin d) : Fin m → ℂ := (U.valᴴ * of (fun a b ↦ ψ (a, b))) i

/-- **Joint probability of two local outcomes.** For Alice's unnormalized branch $x_i$ and
Bob's orthogonal projector $Q$, the joint probability is $\|Qx_i\|^2$. This includes the
probability of Alice's outcome and is zero when her branch vector is zero.

Source: J. Walgate, A. J. Short, L. Hardy and V. Vedral, *Local Distinguishability of Multipartite
Orthogonal Quantum States*, Phys. Rev. Lett. 85 (2000), no. 23, 4972–4975,
[DOI](https://doi.org/10.1103/PhysRevLett.85.4972), read in arXiv:quant-ph/0007098v1,
[Eq. (1), p. 1](https://arxiv.org/pdf/quant-ph/0007098v1#page=1).
This joint-probability formulation is defined here. -/
@[expose] public def jointProbability {d m : ℕ} (U : unitaryGroup (Fin d) ℂ)
    (ψ : Ket (Fin d × Fin m)) (i : Fin d) (Q : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ b, ‖(Q *ᵥ branch U ψ i) b‖ ^ 2

private lemma branch_norm {d m : ℕ} (U : unitaryGroup (Fin d) ℂ) (ψ : Ket (Fin d × Fin m)) :
    ∑ i, ∑ j, ‖branch U ψ i j‖ ^ 2 = 1 := by
  let A := of (fun i j ↦ ψ (i, j)); let C := U.valᴴ * A
  have tr (X : Matrix (Fin d) (Fin m) ℂ) : (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
    rw [trace_mul_comm]; simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  change ∑ i, ∑ j, ‖C i j‖ ^ 2 = 1; rw [← tr]
  have u : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.2
  have same : Cᴴ * C = Aᴴ * A := by
    change (U.valᴴ * A)ᴴ * (U.valᴴ * A) = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U.val,
      u, Matrix.one_mul]
  rw [same, tr]; exact (Fintype.sum_prod_type (fun p ↦ ‖ψ p‖ ^ 2)).symm.trans ψ.normalized'

private lemma orthogonal_branches {d m : ℕ} (ψ φ : Ket (Fin d × Fin m))
    (orth : ∑ p, star (ψ p) * φ p = 0) : ∃ U : unitaryGroup (Fin d) ℂ,
    ∀ i, star (branch U ψ i) ⬝ᵥ branch U φ i = 0 := by
  let A := of (fun i j ↦ ψ (i, j)); let B := of (fun i j ↦ φ (i, j))
  have h : (B * Aᴴ).trace = 0 := by
    rw [Fintype.sum_prod_type] at orth
    simpa [Matrix.trace, Matrix.mul_apply, A, B, mul_comm] using orth
  obtain ⟨U, hu⟩ := hollow d (B * Aᴴ) h; refine ⟨U, fun i ↦ ?_⟩
  have mat : (U.valᴴ * B) * (U.valᴴ * A)ᴴ = U.valᴴ * (B * Aᴴ) * U.val := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hi := hu i; rw [← mat, Matrix.mul_apply] at hi
  change (star ((U.valᴴ * A) i) ⬝ᵥ ((U.valᴴ * B) i)) = 0
  simpa only [dotProduct, Pi.star_apply, conjTranspose_apply, mul_comm] using hi

/-- Orthogonal projection onto the line of an unnormalized branch, zero on an empty branch. -/
private def line {m : ℕ} (x : Fin m → ℂ) : M m :=
  (star x ⬝ᵥ x)⁻¹ • vecMulVec x (star x)

private lemma line_action {m : ℕ} (x : Fin m → ℂ) : line x *ᵥ x = x := by
  by_cases ne : x = 0
  · simp [ne]
  · have nz := mt dotProduct_star_self_eq_zero.mp ne
    ext j; rw [line, smul_mulVec, vecMulVec_mulVec]; change _⁻¹ * (x j * _) = x j
    field_simp [nz]; exact mul_comm ..

private lemma line_orth {m : ℕ} {x y : Fin m → ℂ} (h : star x ⬝ᵥ y = 0) : line x *ᵥ y = 0 := by
  rw [line, smul_mulVec, vecMulVec_mulVec, h]; simp

private lemma line_proj {m : ℕ} (x : Fin m → ℂ) :
    (line x).IsHermitian ∧ line x * line x = line x := by
  constructor
  · change (_ • vecMulVec x (star x))ᴴ = _
    rw [conjTranspose_smul, star_inv₀, ← star_dotProduct x x]
    congr 1; ext i j; simp [vecMulVec_apply, mul_comm]
  · change line x * (_ • vecMulVec x (star x)) = _
    rw [Matrix.mul_smul, mul_vecMulVec, line_action]; rfl

/-- The two complementary projectors of Bob's binary measurement. -/
private def binary {m : ℕ} (x : Fin m → ℂ) : POVM Bool (Fin m) := by
  let Q := line x
  have h := line_proj x
  let Y : HermitianMat (Fin m) ℂ := ⟨Q, h.1⟩
  have comp : (1 - Q) * (1 - Q) = 1 - Q := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, h.2, sub_self, sub_zero]
  have psd (A : M m) (a : Aᴴ = A) (b : A * A = A) : A.PosSemidef := by
    have e : A * Aᴴ = A := (congrArg (A * ·) a).trans b
    exact e ▸ posSemidef_self_mul_conjTranspose A
  refine ⟨fun t ↦ if t then Y else 1 - Y, ?_, ?_⟩
  · intro t; apply HermitianMat.zero_le_iff.mpr; cases t
    · change (1 - Q).PosSemidef; have e : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub,
        conjTranspose_one, h.1.eq]
      exact psd _ e comp
    · exact psd Q h.1 h.2
  · simp

/-- **One-way projective discrimination of two orthogonal pure states.** Alice can measure in an
orthonormal basis and send just her outcome to Bob. His binary projective measurement then
returns true with certainty on the first state and false with certainty on the second. Each
wrong joint outcome has probability zero, including branches that Alice never observes.

Source: J. Walgate, A. J. Short, L. Hardy and V. Vedral, *Local Distinguishability of Multipartite
Orthogonal Quantum States*, Phys. Rev. Lett. 85 (2000), no. 23, 4972–4975,
[DOI](https://doi.org/10.1103/PhysRevLett.85.4972), read in arXiv:quant-ph/0007098v1,
[Eq. (1), p. 1](https://arxiv.org/pdf/quant-ph/0007098v1#page=1),
Eqs. (2)–(6), pp. 1–2, and §III, pp. 2–4. The paper uses two-dimensional rotations and allows
Alice to enlarge her space in general dimension. The bipartite projective protocol on her
original space is proved here. -/
public theorem exists_perfect_protocol {d m : ℕ} (ψ φ : Ket (Fin d × Fin m))
    (orth : ∑ p, star (ψ p) * φ p = 0) :
    ∃ (U : unitaryGroup (Fin d) ℂ) (R : Fin d → POVM Bool (Fin m)),
      (∀ i t, let Q := ((R i).mats t).mat; Q * Q = Q) ∧
      (∀ i, jointProbability U ψ i (((R i).mats false).mat) = 0 ∧
        jointProbability U φ i (((R i).mats true).mat) = 0) ∧
      (∑ i, jointProbability U ψ i (((R i).mats true).mat)) = 1 ∧
      (∑ i, jointProbability U φ i (((R i).mats false).mat)) = 1 := by
  obtain ⟨U, h⟩ := orthogonal_branches ψ φ orth
  let x := branch U ψ; let y := branch U φ
  let R (i) := binary (x i)
  have fixed (i) := line_action (x i)
  have kill (i) := line_orth (h i)
  have k' (i) : (1 - line (x i)) *ᵥ x i = 0 := by rw [sub_mulVec, one_mulVec, fixed, sub_self]
  have f' (i) : (1 - line (x i)) *ᵥ y i = y i := by rw [sub_mulVec, one_mulVec, kill, sub_zero]
  refine ⟨U, R, ?_, ?_, ?_, ?_⟩
  · intro i t; cases t
    · change (1 - line (x i)) * (1 - line (x i)) = 1 - line (x i)
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (line_proj _).2,
        sub_self, sub_zero]
    · exact (line_proj _).2
  · intro i; constructor
    · change ∑ b, ‖((1 - line (x i)) *ᵥ x i) b‖ ^ 2 = 0; simp [k']
    · change ∑ b, ‖(line (x i) *ᵥ y i) b‖ ^ 2 = 0; simp [kill, y, x]
  · change ∑ i, ∑ b, ‖(line (x i) *ᵥ x i) b‖ ^ 2 = 1
    simp only [fixed]; exact branch_norm U ψ
  · change ∑ i, ∑ b, ‖((1 - line (x i)) *ᵥ y i) b‖ ^ 2 = 1
    simp only [f']; exact branch_norm U φ

end PhyslibExt.QuantumInfo.OneWayDiscrimination
