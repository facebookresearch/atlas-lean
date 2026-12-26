/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Ensemble
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# The Tiles unextendible product basis and its PPT entangled complement

Five product vectors on two qutrits leave a four-dimensional subspace containing no nonzero
product vector. Its uniform mixed state is entangled but unchanged by partial transposition.

## i. Overview

Four Tiles vectors are signed differences across pairs of computational cells. The fifth is the
uniform product vector on all nine cells, called the stopper. The five are mutually orthonormal.
On either side every three of their local factors span the complex qutrit space. Consequently
nonzero local vectors can each be orthogonal to at most two factors: their product cannot be
orthogonal to all five Tiles.

Write $U$ for the matrix of Tiles columns. The complementary projector is $P=I-UU^*$ and the
state is $P/4$. Its range is exactly $\ker U^*$. Since every tile has real product amplitudes,
partial transposition on Bob fixes the state. A separable state would have a decomposition
into pure product states, and every positive-weight component would be supported on the
complement, contradicting unextendibility. These are the PPT and entanglement conclusions;
the operational theorem that PPT states are undistillable is not formalized here.

## ii. Key results

* `TilesUPB.orthonormal_product_set` gives the local normalizations and the five-column isometry.
* `TilesUPB.three_span` and `TilesUPB.unextendible` give the spanning and no-extension results.
* `TilesUPB.complement_support` identifies the projector and the range of its normalized state.
* `TilesUPB.ppt_entangled` proves rank four, invariance and positivity under Bob's partial
  transpose, and failure of separability for the bundled density state.

## iii. Table of contents

* A. The five vectors and unextendibility
* B. Projector, uniform state and partial transposition
* C. Exclusion of separable decompositions

## iv. References

C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2](https://arxiv.org/pdf/quant-ph/9808030v2), Definition 1 and
(3), p. 1, the Tiles discussion, Lemma 1 and Theorem 1 with (5), p. 2.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex Ensemble
open scoped Matrix ComplexOrder

namespace TilesUPB

/-! ## A. The five vectors and unextendibility -/

/-- Local qutrit basis. -/
private abbrev Q :=
  Fin 3

/-- Five preparation labels. -/
private abbrev F :=
  Fin 5

/-- Joint computational basis. -/
private abbrev J :=
  Q × Q

/-- Complex matrices on the bipartite system. -/
private abbrev M :=
  Matrix J J ℂ

/-- Integer coordinate rows of the unnormalized local kets. -/
private def raw : Matrix F Q ℤ :=
  !![1, 0, 0; 1, -1, 0; 0, 0, 1; 0, 1, -1; 1, 1, 1]

/-- Index of the appropriate row, depending on the party. -/
private def idx (b : Bool) (i : F) : F :=
  if b then ![1, 2, 3, 0, 4] i else i

/-- Positive normalizing factor for each integer row. -/
private def scale (i : F) : ℝ :=
  ![1, (√2)⁻¹, 1, (√2)⁻¹, (√3)⁻¹] i

/-- **Local factors of the five Tiles.** Each row of the table represents a qutrit ket in the
computational basis: first $|0\rangle$, then $(|0\rangle-|1\rangle)/\sqrt2$, $|2\rangle$,
$(|1\rangle-|2\rangle)/\sqrt2$, and $(|0\rangle+|1\rangle+|2\rangle)/\sqrt3$. For label
$i=0,\ldots,4$, Alice uses row $i$; Bob uses rows $1,2,3,0,4$ in that
order. In particular the fifth product ket is the uniform stopper.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, (3), p. 1](https://arxiv.org/pdf/quant-ph/9808030v2#page=1).
Immediately after (3), Bennett et al. identify the first four states as the interlocking tiles of
their reference [3]; the fifth is the stopper. -/
def localFactor (bob : Bool) (i : Fin 5) (k : Fin 3) : ℂ :=
  let rows : Matrix (Fin 5) (Fin 3) ℤ := !![1, 0, 0; 1, -1, 0; 0, 0, 1; 0, 1, -1; 1, 1, 1]
  let r := if bob then ![1, 2, 3, 0, 4] i else i
  let weights : Fin 5 → ℝ := ![1, (√2)⁻¹, 1, (√2)⁻¹, (√3)⁻¹]
  (weights r : ℂ) * (rows r k : ℤ)

/-- A local ket as a scalar times its integer row. -/
private def localV (b : Bool) (i : F) (k : Q) : ℂ :=
  (scale (idx b i) : ℂ) * (raw (idx b i) k : ℤ)

/-- Amplitudes of a pure product vector. -/
private def prodV (a b : Q → ℂ) (p : J) :=
  a p.1 * b p.2

/-- **Matrix of Tiles product columns.** The column labelled $i$ has amplitude $a_i(j)b_i(k)$
in joint coordinate $(j,k)$, where $a_i$ and $b_i$ are the normalized Alice and Bob factors
of Tiles state $i$ from (3).

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, (3), p. 1](https://arxiv.org/pdf/quant-ph/9808030v2#page=1). -/
def tilesMatrix : Matrix (Fin 3 × Fin 3) (Fin 5) ℂ :=
  Matrix.of fun p i ↦ localFactor false i p.1 * localFactor true i p.2

/-- Product columns in factored coordinates for the matrix computations. -/
private def U : Matrix J F ℂ :=
  .of fun p i ↦ prodV (localV false i) (localV true i) p

private lemma scpos (i : F) : 0 < scale i := by fin_cases i <;> norm_num [scale]

/-- Three selected unnormalized local rows. -/
private def row3 (b : Bool) (i j k : F) : Matrix Q Q ℤ :=
  .of fun t q ↦ raw (idx b (![i, j, k] t)) q

private lemma all3 :
    ∀ (b : Bool) (i j k : F), i ≠ j → i ≠ k → j ≠ k → (row3 b i j k).det ≠ 0 := by
  intro b i j k hij hik hjk; rw [Matrix.det_fin_three]; revert hij hik hjk; revert k j i b
  decide

/-- Overlap of a local Tiles factor with a candidate local ket. -/
private def ov (b : Bool) (i : F) (v : Q → ℂ) :=
  star (localV b i) ⬝ᵥ v

private lemma three {b : Bool} {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {v : Q → ℂ} (hi : ov b i v = 0) (hj : ov b j v = 0) (hk : ov b k v = 0) : v = 0 := by
  let A : Matrix Q Q ℂ := (Int.castRingHom ℂ).mapMatrix (row3 b i j k)
  have hd : A.det ≠ 0 := by
    unfold A; rw [← RingHom.map_det]
    change ((row3 b i j k).det : ℂ) ≠ 0; exact_mod_cast all3 b i j k hij hik hjk
  have kill (r : F) (h : ov b r v = 0) : (∑ q : Q, (raw (idx b r) q : ℂ) * v q) = 0 := by
    have eq : ov b r v = (scale (idx b r) : ℂ) * ∑ q : Q, (raw (idx b r) q : ℂ) * v q := by
      simp [ov, localV, dotProduct, Finset.mul_sum, mul_assoc, mul_comm]
    exact
      (mul_eq_zero.mp (eq.symm.trans h)).resolve_left
        (by exact_mod_cast (scpos (idx b r)).ne')
  apply
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd))
  rw [Matrix.mulVec_zero]; funext t
  change ∑ q : Q, ((raw (idx b (![i, j, k] t)) q : ℤ) : ℂ) * v q = 0
  fin_cases t
  · exact kill i hi
  · exact kill j hj
  · exact kill k hk

private lemma full3 (b : Bool) (i j k : F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Submodule.span ℂ (Set.range (fun t : Q ↦ localV b (![i, j, k] t))) = ⊤ := by
  let A : Matrix Q Q ℂ := .of (fun t q ↦ localV b (![i, j, k] t) q)
  have ev (v : Q → ℂ) (t : Q) : (A *ᵥ v) t = ov b (![i, j, k] t) v := by
    simp [A, ov, localV, Matrix.mulVec, dotProduct]
  have inj : Function.Injective A.mulVec := by
    intro v w h
    have eq : A *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have z (t : Q) : ov b (![i, j, k] t) (v - w) = 0 := (ev _ t).symm.trans (congrFun eq t)
    exact sub_eq_zero.mp (three hij hik hjk (z 0) (z 1) (z 2))
  have li : LinearIndependent ℂ (fun t : Q ↦ localV b (![i, j, k] t)) :=
    Matrix.linearIndependent_row_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp inj)
  apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_eq_card li]; simp [Q]

/-- Tile labels on which the specified local overlap vanishes. -/
private def zeros (b : Bool) (v : Q → ℂ) := by
  classical exact univ.filter fun i : F ↦ ov b i v = 0

private lemma count {b : Bool} {v : Q → ℂ} (hv : v ≠ 0) : (zeros b v).card ≤ 2 := by
  by_contra! hn
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hn
  exact
    hv
      (three hij hik hjk (by simpa [zeros] using hi) (by simpa [zeros] using hj)
        (by simpa [zeros] using hk))

private lemma overlap (a b : Q → ℂ) (i : F) :
    (Uᴴ *ᵥ prodV a b) i = ov false i a * ov true i b := by
  simp only [U, Matrix.mulVec, dotProduct, prodV, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, ov, Pi.star_apply, star_mul']
  rw [Finset.sum_mul]; apply sum_congr rfl; intro k _; rw [Finset.mul_sum]
  apply sum_congr rfl; intro l _; ring

private lemma upb {a b : Q → ℂ} (h : Uᴴ *ᵥ prodV a b = 0) : a = 0 ∨ b = 0 := by
  by_contra! hh
  have he : zeros false a ∪ zeros true b = univ := by
    apply eq_univ_of_forall; intro i
    have hi := congrFun h i; rw [overlap] at hi; simpa [zeros] using (mul_eq_zero.mp hi)
  have hl := Finset.card_union_le (zeros false a) (zeros true b)
  rw [he, card_univ, Fintype.card_fin] at hl; have ha := count (b := false) hh.1
  have hb := count (b := true) hh.2; omega

private lemma pairnorm (b : Bool) (i : F) : ∑ j, Complex.normSq (localV b i j) = 1 := by
  cases b <;> fin_cases i <;>
    norm_num [localV, idx, scale, raw, Fin.sum_univ_three, Complex.normSq_ofReal, inv_pow,
      Real.sq_sqrt]

private lemma orth : Uᴴ * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, prodV, localV, idx, raw, scale, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Complex.star_def, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt]

/-- **Five normalized orthogonal product states.** For each Tiles label $i$, both qutrit factors
have unit squared norm. The columns of $U$ are their pairwise products, and $U^*U=I_5$, so the
five states are orthonormal in the nine-dimensional complex product space.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, (3), p. 1](https://arxiv.org/pdf/quant-ph/9808030v2#page=1). -/
theorem orthonormal_product_set :
    (∀ (bob : Bool) (i : Fin 5), (∑ j, Complex.normSq (localFactor bob i j)) = 1) ∧
      tilesMatrixᴴ * tilesMatrix = 1 := ⟨pairnorm, orth⟩

/-- **Three local factors span the qutrit space.** For either party, any three distinct labels
of the Tiles system give local vectors whose complex linear span is all of $\mathbb C^3$.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, (3), p. 1](https://arxiv.org/pdf/quant-ph/9808030v2#page=1).
The spanning property is stated for Tiles immediately after (3), p. 2. -/
theorem three_span (bob : Bool) (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Submodule.span ℂ (Set.range (fun t : Fin 3 ↦ localFactor bob (![i, j, k] t))) = ⊤ :=
  full3 bob i j k hij hik hjk

/-- **Unextendibility over the complex numbers.** If a product vector $a\otimes b$ is
orthogonal to each of the five Tiles columns, at least one of its local factors vanishes.
Neither normalization nor real coordinates are assumed for the candidate product vector.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, (3), p. 1](https://arxiv.org/pdf/quant-ph/9808030v2#page=1).
See Definition 1, p. 1, and the spanning observation and Lemma 1, p. 2. -/
theorem unextendible (a b : Fin 3 → ℂ) (h : tilesMatrixᴴ *ᵥ (fun p ↦ a p.1 * b p.2) = 0) :
    a = 0 ∨ b = 0 := upb h

/-! ## B. Projector, uniform state and partial transposition -/

/-- **Projector onto the Tiles complement.** Subtract the sum $UU^*$ of the five orthogonal
product-state projectors from the identity on the nine-dimensional product space. Here $U$ is
the matrix with the five normalized Tiles as its columns.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, Theorem 1 and (5),
p. 2](https://arxiv.org/pdf/quant-ph/9808030v2#page=2). -/
def complementProjector : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  1 - tilesMatrix * tilesMatrixᴴ

/-- Orthogonal complement projector in computational coordinates. -/
private def P : M :=
  1 - U * Uᴴ

private lemma pH : Pᴴ = P := by
  simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

private lemma pI : P * P = P := by
  unfold P
  have h : U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
    rw [show U * Uᴴ * (U * Uᴴ) = U * (Uᴴ * U) * Uᴴ by simp [Matrix.mul_assoc], orth]; simp
  simp only [sub_mul, mul_sub, one_mul, mul_one, h]; abel

private lemma pPos : P.PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose P; rwa [pH, pI] at h

private lemma pTr : P.trace = 4 := by
  rw [P, Matrix.trace_sub, Matrix.trace_mul_comm, orth]; norm_num [J, Q, F]

/-- The trace-normalized complement matrix. -/
private def R : M :=
  (1 / 4 : ℂ) • P

private lemma rPos : R.PosSemidef :=
  pPos.smul (by rw [Complex.nonneg_iff]; norm_num : (0 : ℂ) ≤ 1 / 4)

private lemma rTr : R.trace = 1 := by rw [R, Matrix.trace_smul, pTr]; norm_num

/-- **Uniform state on the Tiles complement.** The orthogonal complement of the five Tiles
in the two-qutrit space has dimension four. Its uniform mixed state has density matrix
$(I-UU^*)/4$, where the columns of $U$ are the normalized Tiles states.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, Theorem 1 and (5),
p. 2](https://arxiv.org/pdf/quant-ph/9808030v2#page=2). -/
def complementState : MState (Fin 3 × Fin 3) where
  M := ⟨(1 / 4 : ℂ) • complementProjector, by exact rPos.isHermitian⟩
  nonneg := by exact HermitianMat.zero_le_iff.mpr rPos
  tr := by change R.trace.re = 1; rw [rTr]; rfl

private lemma rk : R.rank = 4 := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, pI]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr h).trace
  rw [Matrix.trace_toLin'_eq, pTr] at ht
  rw [R,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
  rw [← Matrix.finrank_range_mulVecLin P]
  exact_mod_cast ht.symm

/-- Swap the two Bob indices while keeping the Alice indices and the complex coefficient. -/
private def partialTranspose (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun i j ↦ A (i.1, j.2) (j.1, i.2)

private lemma ptR : partialTranspose R = R := by
  ext ⟨a, b⟩ ⟨d, e⟩; unfold partialTranspose R P
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  congr 1
  have hI : (1 : M) (a, e) (d, b) = (1 : M) (a, b) (d, e) := by
    simp only [Matrix.one_apply, Prod.mk.injEq]; by_cases h : b = e <;> simp [h, Ne.symm]
  rw [hI]; congr 1; apply sum_congr rfl; intro i _; simp [U, prodV, localV]; ring

private lemma annih : Uᴴ * R = 0 := by
  rw [R, Matrix.mul_smul, P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, orth,
    Matrix.one_mul, sub_self, smul_zero]

private lemma support (v : J → ℂ) : v ∈ LinearMap.range R.mulVecLin ↔ Uᴴ *ᵥ v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩; change Uᴴ *ᵥ (R *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, annih, Matrix.zero_mulVec]
  · intro h; refine ⟨(4 : ℂ) • v, ?_⟩; change R *ᵥ ((4 : ℂ) • v) = v
    rw [R, Matrix.smul_mulVec, Matrix.mulVec_smul, P, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, sub_zero, smul_smul]
    norm_num

/-- **Support of the uniform complementary state.** The Tiles complementary projector
$P=I-UU^*$ is Hermitian and idempotent, and the density matrix is $P/4$. Its range consists
exactly of vectors orthogonal to the five Tiles columns. In particular it contains no nonzero
complex product vector.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, Theorem 1 and (5),
p. 2](https://arxiv.org/pdf/quant-ph/9808030v2#page=2).
The explicit range equality for the normalized matrix is proved here. -/
theorem complement_support :
    complementProjector.IsHermitian ∧
    complementProjector * complementProjector = complementProjector ∧
    complementState.m = (1 / 4 : ℂ) • complementProjector ∧
    (∀ v, v ∈ LinearMap.range complementState.m.mulVecLin ↔ tilesMatrixᴴ *ᵥ v = 0) ∧
    ∀ a b : Fin 3 → ℂ, (fun p : Fin 3 × Fin 3 ↦ a p.1 * b p.2) ∈
      LinearMap.range complementState.m.mulVecLin → a = 0 ∨ b = 0 :=
  ⟨pH, pI, rfl, support, fun a b hab ↦ upb ((support (prodV a b)).mp hab)⟩

/-! ## C. Exclusion of separable decompositions -/

private lemma pureEq (ψ : Ket J) :
    (MState.pure ψ).m = Matrix.vecMulVec ψ.vec (star ψ.vec) := by
  ext i j
  rw [MState.pure_apply]; rfl

private lemma diag_pure (ψ : Ket J) (i : F) :
    (Uᴴ * (MState.pure ψ).m * U) i i = (Complex.normSq ((Uᴴ *ᵥ ψ.vec) i) : ℂ) := by
  rw [pureEq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have h := Matrix.star_mulVec Uᴴ ψ.vec; rw [Matrix.conjTranspose_conjTranspose] at h
  rw [← h]; simp [Matrix.vecMulVec_apply, Complex.normSq_eq_conj_mul_self, mul_comm]

-- Evaluate the ensemble identity on each Tiles column. These nonnegative terms
-- cannot cancel, so every component with positive weight has zero Tiles overlaps.
private lemma pmix {n : ℕ} (e : PEnsemble J (Fin n)) (h : mix (toMEnsemble e) = complementState)
    (i : F) :
    (∑ s : Fin n, (e.distr s : ℝ) * Complex.normSq ((Uᴴ *ᵥ (e.states s).vec) i)) = 0 := by
  have hd := congrArg MState.m h; rw [mix_of] at hd
  change (∑ s : Fin n, (e.distr s : ℝ) • (MState.pure (e.states s)).m) = R at hd
  have hz : (Uᴴ * R * U) i i = 0 := by rw [annih, Matrix.zero_mul]; rfl
  rw [← hd, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply] at hz
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, diag_pure,
    Complex.real_smul, ← Complex.ofReal_mul] at hz
  exact_mod_cast hz

private lemma ent : ¬complementState.IsSeparable := by
  intro h; obtain ⟨n, e, _, hm, hprod⟩ := h.exists_pEnsemble_isProd
  obtain ⟨s, hs⟩ : ∃ s : Fin n, 0 < (e.distr s : ℝ) := by
    by_contra! hall
    have zz (s : Fin n) : (e.distr s : ℝ) = 0 := le_antisymm (hall s) (e.distr s).2.1
    have one := e.distr.normalized; simp [zz] at one
  have vz : Uᴴ *ᵥ (e.states s).vec = 0 := by
    funext i
    have hh :=
      congrFun
        ((Fintype.sum_eq_zero_iff_of_nonneg
              (fun j : Fin n ↦
                mul_nonneg (e.distr j).2.1
                  (Complex.normSq_nonneg ((Uᴴ *ᵥ (e.states j).vec) i)))).mp
          (pmix e hm i))
        s
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hs.ne')
  obtain ⟨a, b, he⟩ := hprod s; rw [he] at vz; change Uᴴ *ᵥ prodV a.vec b.vec = 0 at vz
  rcases upb vz with ha | hb
  · obtain ⟨k, hk⟩ := a.exists_ne_zero; exact hk (congrFun ha k)
  · obtain ⟨k, hk⟩ := b.exists_ne_zero; exact hk (congrFun hb k)

/-- **Rank-four PPT entanglement from the Tiles basis.** The normalized complementary density
matrix has trace one and rank four. Transposing Bob's qutrit fixes it, so the partial transpose
is positive semidefinite. Nonetheless the state is not separable: it cannot be written as a
convex combination of product states. No assertion about the rate of distillation is made here.

Source: C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin and B. M. Terhal,
*Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82 (1999), 5385,
[DOI](https://doi.org/10.1103/PhysRevLett.82.5385), read in
[arXiv:quant-ph/9808030v2, Theorem 1 and (5),
p. 2](https://arxiv.org/pdf/quant-ph/9808030v2#page=2).
Theorem 1 proves entanglement and PPT for bipartite UPB complements. The stronger equality
of this real Tiles state with its own partial transpose and its explicit rank are proved here. -/
theorem ppt_entangled :
    complementState.m.trace = 1 ∧ complementState.m.rank = 4 ∧
    let Γ := Matrix.of fun i j : Fin 3 × Fin 3 ↦ complementState.m (i.1, j.2) (j.1, i.2)
    Γ = complementState.m ∧ Γ.PosSemidef ∧ ¬complementState.IsSeparable := by
  have he : partialTranspose complementState.m = complementState.m := ptR
  exact ⟨rTr, rk, he, he.symm ▸ complementState.psd, ent⟩

end TilesUPB
