/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.KTheory.CStar.Projection.Functoriality
public import MathlibExt.KTheory.CStar.Projection.BlockMatrix
public import MathlibExt.Analysis.CStarAlgebra.Unitization
public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.Map
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.Basic

/-!
# Halmos block operators and scalar-centered projection paths

Let `p,q` be finite self-adjoint idempotent matrices over a unital involutive
ring, and let `v` satisfy `v* v=p`, `v v*=q` and `v v* v=v`. The Halmos matrix
`H(v,p,q)=[[v,1-q],[1-p,v*]]` is unitary and sends `diag(1,0)` to
`diag(q,1-p)` by conjugation. For a rectangular matrix `u` with `u* u=1`,
the finite projection `(n,P)` is sent to `(m,u P u*)`; this preserves its
Murray--von Neumann class.

For a unital involutive complex algebra `A`, the scalar block rotation is
`scalarRotation (A := A) θ n=[[cos(θ)I,sin(θ)I],[-sin(θ)I,cos(θ)I]]`.
Writing this matrix as `R_A(θ)`, define, for any square matrix `W`,
`whiteheadMatrix W θ=R_A(θ) diag(W,I) R_A(-θ) diag(I,W*)`. When `W` is unitary,
this is a path of unitaries with values `diag(W,W*)` at `θ=0` and `I` at
`θ=π/2`. For C-star coefficients its entries are continuous in their norm
topologies, and its matrix values are continuous in the C-star matrix norm.

For a nonunital C-star algebra `B`, use its C-star unitization, scalar
projection `σ` and scalar inclusion `ι`. The scalar-centered form is
`C_W(θ)=ι(σ(whiteheadMatrix W θ)*) whiteheadMatrix W θ` and has scalar part `I`
for unitary `W`. With `W=H(v,p,q)` and `D=diag(I,0,0,0)`, conjugating `ι(D)`
by `C_W(θ)` gives a projection path with scalar part `D`. At `θ=π/2` it equals
`ι(D)`; at `θ=0` it is the explicit scalar conjugate of `diag(q,1-p,0,0)`.
Its non-scalar entries are continuous. Zero coefficient algebras and all
finite matrix sizes, including zero, are allowed.

## References

B. Blackadar, *K-Theory for Operator Algebras*, second edition (1998),
Proposition 3.4.1 (unitary Whitehead rotation path), Definition 4.6.1 and
Propositions 4.6.4--4.6.5 (partial isometries and projection equivalence).
https://bruceblackadar.com/Mathematics/book6.pdf
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace CStarKTheory

noncomputable section

universe u v

/-- **Star of square blocks.** `[[P,Q],[R,S]]*=[[P*,R*],[Q*,S*]]` for blocks of one common size. -/
theorem blockMatrix_star
    {A : Type u} [NonUnitalRing A] [StarRing A] {N : ℕ}
    (P Q R S : CStarMatrix (Fin N) (Fin N) A) :
    star (blockMatrix P Q R S) =
      blockMatrix (star P) (star R) (star Q) (star S) := by
  rw [CStarMatrix.star_eq_conjTranspose, blockMatrix_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose]


/-- **A block diagonal of two star projections is a star projection.** -/
theorem isStarProjection_blockDiagonal
    {A : Type u} [NonUnitalRing A] [StarRing A] {m n : ℕ}
    {U : CStarMatrix (Fin m) (Fin m) A}
    {V : CStarMatrix (Fin n) (Fin n) A}
    (hU : IsStarProjection U) (hV : IsStarProjection V) :
    IsStarProjection (blockDiagonal U V) := by
  rw [isStarProjection_iff']
  constructor
  · rw [blockDiagonal_mul, hU.isIdempotentElem.eq,
      hV.isIdempotentElem.eq]
  · rw [CStarMatrix.star_eq_conjTranspose, blockDiagonal_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose,
      hU.isSelfAdjoint.star_eq, hV.isSelfAdjoint.star_eq]

/-- **Block diagonals of unitaries.** For arbitrary finite block sizes over an involutive ring,
unitary membership of both blocks gives unitary membership of their block diagonal.
-/
theorem blockDiagonal_mem_unitary
    {A : Type u} [Ring A] [StarRing A] {m n : ℕ}
    {U : CStarMatrix (Fin m) (Fin m) A} {V : CStarMatrix (Fin n) (Fin n) A}
    (hU : U ∈ unitary _) (hV : V ∈ unitary _) :
    blockDiagonal U V ∈ unitary _ := by
  apply (Unitary.mem_iff).2
  have hstar : star (blockDiagonal U V) = blockDiagonal (star U) (star V) := by
    simpa only [← CStarMatrix.star_eq_conjTranspose] using
      (blockDiagonal_conjTranspose U V)
  rw [hstar]
  constructor
  · rw [blockDiagonal_mul, Unitary.star_mul_self_of_mem hU,
      Unitary.star_mul_self_of_mem hV, blockDiagonal_one]
  · rw [blockDiagonal_mul, Unitary.mul_star_self_of_mem hU,
      Unitary.mul_star_self_of_mem hV, blockDiagonal_one]

private theorem conjTranspose_mul_rect
    {A : Type u} [Ring A] [StarRing A] {m n k : Type*} [Fintype n]
    (u : CStarMatrix m n A) (v : CStarMatrix n k A) :
    CStarMatrix.conjTranspose (u * v) =
      CStarMatrix.conjTranspose v * CStarMatrix.conjTranspose u := by
  apply CStarMatrix.ofMatrix.symm.injective
  change Matrix.conjTranspose (CStarMatrix.ofMatrix.symm (u * v)) =
    CStarMatrix.ofMatrix.symm
      (CStarMatrix.conjTranspose v * CStarMatrix.conjTranspose u)
  rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul]
  exact Matrix.conjTranspose_mul _ _

private theorem cStarMatrix_mul_assoc_rect
    {A : Type u} [Ring A] {l m n k : Type*} [Fintype m] [Fintype n]
    (u : CStarMatrix l m A) (v : CStarMatrix m n A)
    (w : CStarMatrix n k A) :
    (u * v) * w = u * (v * w) := by
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_assoc]

/-- **Conjugating a star projection by a rectangular star-isometry gives a star projection on the
codomain index.** -/
theorem isStarProjection_isometry_conj
    {A : Type u} [Ring A] [StarRing A] {M N : ℕ}
    {U : CStarMatrix (Fin M) (Fin N) A}
    {D : CStarMatrix (Fin N) (Fin N) A}
    (hD : IsStarProjection D)
    (hU : CStarMatrix.conjTranspose U * U = 1) :
    IsStarProjection (U * D * CStarMatrix.conjTranspose U) := by
  have hDstar : CStarMatrix.conjTranspose D = D := by
    rw [← CStarMatrix.star_eq_conjTranspose,
      hD.isSelfAdjoint.star_eq]
  rw [isStarProjection_iff']
  constructor
  · calc
      (U * D * CStarMatrix.conjTranspose U) *
          (U * D * CStarMatrix.conjTranspose U) =
        U * (D * (CStarMatrix.conjTranspose U * U) * D) *
          CStarMatrix.conjTranspose U := by
        apply CStarMatrix.ofMatrix.symm.injective
        simp only [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_assoc]
      _ = U * D * CStarMatrix.conjTranspose U := by
        simp only [hU, mul_one, hD.isIdempotentElem.eq]
  · have hUU : CStarMatrix.conjTranspose (CStarMatrix.conjTranspose U) = U := by
      ext i j
      simp only [CStarMatrix.conjTranspose_apply, star_star]
    rw [CStarMatrix.star_eq_conjTranspose,
      conjTranspose_mul_rect, conjTranspose_mul_rect, hUU, hDstar]
    exact (cStarMatrix_mul_assoc_rect U D
      (CStarMatrix.conjTranspose U)).symm

namespace MatrixProjection

/-- **Rectangular star-isometric conjugation of a finite projection.**
Let `A` be a unital involutive ring, `p=(n,P)` a finite self-adjoint idempotent,
and `u` an `m×n` matrix with `u* u=I_n`. `starIsometryConj p u hu` is the finite
projection `(m,u P u*)`. Thus its size is `m` and its matrix is `u P u*`.
Both `m` and `n` may be zero. The condition is `u* u=I_n` alone.

Source: B. Blackadar, *K-Theory for Operator Algebras*, second edition (1998),
Definition 4.6.1 (projection and isometry terminology).
-/
def starIsometryConj
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) : MatrixProjection A where
  size := m
  matrix := u * p.matrix * CStarMatrix.conjTranspose u
  isProjection := isStarProjection_isometry_conj p.isProjection hu

/-- **Size after rectangular isometry conjugation.** Conjugating a finite projection by an
isometry with `m` rows gives a projection of size `m`. -/
@[simp]
theorem starIsometryConj_size
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    (starIsometryConj p u hu).size = m :=
  rfl

/-- **Matrix after isometry conjugation.** The underlying finite matrix is `u p u*` for the given
rectangular isometry `u`. -/
theorem starIsometryConj_matrix
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    (starIsometryConj p u hu).matrix =
      u * p.matrix * CStarMatrix.conjTranspose u :=
  rfl

/-- **A finite projection is rectangularly Murray--von Neumann equivalent to its conjugate by a
rectangular star-isometry.** -/
theorem murrayVonNeumannEquivalent_starIsometryConj
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    MurrayVonNeumannEquivalent p (starIsometryConj p u hu) := by
  change ∃ v : CStarMatrix (Fin m) (Fin p.size) A,
    p.matrix = CStarMatrix.conjTranspose v * v ∧
      u * p.matrix * CStarMatrix.conjTranspose u =
        v * CStarMatrix.conjTranspose v
  refine ⟨u * p.matrix, ?_, ?_⟩
  · have hpstar : CStarMatrix.conjTranspose p.matrix = p.matrix := by
      rw [← CStarMatrix.star_eq_conjTranspose,
        p.isProjection.isSelfAdjoint.star_eq]
    rw [conjTranspose_mul_rect, hpstar]
    calc
      p.matrix = p.matrix * p.matrix :=
        p.isProjection.isIdempotentElem.eq.symm
      _ = p.matrix * (CStarMatrix.conjTranspose u * u) * p.matrix := by
        rw [hu, mul_one]
      _ = (p.matrix * CStarMatrix.conjTranspose u) *
          (u * p.matrix) := by
        apply CStarMatrix.ofMatrix.symm.injective
        simp only [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_assoc]
  · have hpstar : CStarMatrix.conjTranspose p.matrix = p.matrix := by
      rw [← CStarMatrix.star_eq_conjTranspose,
        p.isProjection.isSelfAdjoint.star_eq]
    rw [conjTranspose_mul_rect, hpstar]
    rw [← cStarMatrix_mul_assoc_rect
      (u * p.matrix) p.matrix (CStarMatrix.conjTranspose u),
      cStarMatrix_mul_assoc_rect u p.matrix p.matrix,
      p.isProjection.isIdempotentElem.eq]

end MatrixProjection

namespace ProjectionV

/-- **Rectangular star-isometric conjugation does not change the stable projection class.** -/
@[simp]
theorem mk_starIsometryConj
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    mk (MatrixProjection.starIsometryConj p u hu) = mk p :=
  Quotient.sound <|
    MatrixProjection.murrayVonNeumannEquivalent_symm <|
      MatrixProjection.murrayVonNeumannEquivalent_starIsometryConj p u hu

end ProjectionV

/-- **The four absorption identities of a partial isometry, derived from the defining relations
`star v * v = p`, `v * star v = q` and the partial isometry identity `v * star v * v = v`.** -/
theorem partialIsometry_identities
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hv : star v * v = p) (hv' : v * star v = q)
    (hpi : v * star v * v = v) :
    v * p = v ∧ q * v = v ∧ star v * q = star v ∧ p * star v = star v := by
  have hstar : star v * v * star v = star v := by
    have h := congrArg star hpi
    simpa only [star_mul, star_star, mul_assoc] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hv, ← mul_assoc]
    exact hpi
  · rw [← hv']
    exact hpi
  · rw [← hv', ← mul_assoc]
    exact hstar
  · rw [← hv]
    exact hstar

/-- **Projection range implies the partial-isometry identity.**
Let `A` be a C-star algebra and let `v,q` be square C-star matrices of finite
size `N`. If `v v*=q` and `q` is a self-adjoint idempotent, then `v v* v=v`.
The size `N` may be zero.

Source: B. Blackadar, *K-Theory for Operator Algebras*, second edition (1998),
Definition 4.6.1 (partial-isometry terminology).
-/
theorem mul_star_mul_self_of_isStarProjection
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {N : ℕ}
    {v q : CStarMatrix (Fin N) (Fin N) A}
    (hv' : v * star v = q) (hq : IsStarProjection q) :
    v * star v * v = v := by
  have h0 : (1 - q) * v = 0 := by
    refine (mul_star_self_eq_zero (x := (1 - q) * v)).mp ?_
    rw [star_mul, star_sub, star_one, hq.isSelfAdjoint.star_eq]
    calc ((1 - q) * v) * (star v * (1 - q))
        = (1 - q) * (v * star v) * (1 - q) := by simp only [mul_assoc]
      _ = (1 - q) * q * (1 - q) := by rw [hv']
      _ = 0 := by
          rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self, zero_mul]
  have hqv : q * v = v := by
    rw [sub_mul, one_mul] at h0
    exact (sub_eq_zero.mp h0).symm
  calc v * star v * v = q * v := by rw [hv']
    _ = v := hqv

/-- **Halmos block matrix.** For square matrices `v,p,q` over an involutive unital ring,
`H(v,p,q)=[[v,1-q],[1-p,v*]]`.
-/
def halmosUnitary
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    (v p q : CStarMatrix (Fin N) (Fin N) A) :
    CStarMatrix (Fin (N + N)) (Fin (N + N)) A :=
  blockMatrix v (1 - q) (1 - p) (star v)

/-- **Adjoint of the Halmos matrix.** For star projections `p,q`, `H(v,p,q)*=[[v*,1-p],[1-q,v]]`.
-/
theorem halmosUnitary_star
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star (halmosUnitary v p q) =
      blockMatrix (star v) (1 - p) (1 - q) v := by
  change star (blockMatrix v (1 - q) (1 - p) (star v)) = _
  rw [blockMatrix_star]
  simp only [star_sub, star_one, hp.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq, star_star]

/-- **Unitary identities of the Halmos matrix.** If `p,q` are star projections, `v*v=p`, `vv*=q`
and `vv*v=v`, then `HH*=H*H=1`.
-/
theorem halmosUnitary_mem_unitary
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv : star v * v = p) (hv' : v * star v = q)
    (hpi : v * star v * v = v) :
    halmosUnitary v p q ∈ unitary _ := by
  have hpair : halmosUnitary v p q * star (halmosUnitary v p q) = 1 ∧
      star (halmosUnitary v p q) * halmosUnitary v p q = 1 := by

    obtain ⟨h1, h2, h3, h4⟩ := partialIsometry_identities hv hv' hpi
    have hidp : (1 - p) * (1 - p) = 1 - p := hp.one_sub.isIdempotentElem.eq
    have hidq : (1 - q) * (1 - q) = 1 - q := hq.one_sub.isIdempotentElem.eq
    have e12a : v * (1 - p) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
    have e12b : (1 - q) * v = 0 := by rw [sub_mul, one_mul, h2, sub_self]
    have e21a : (1 - p) * star v = 0 := by rw [sub_mul, one_mul, h4, sub_self]
    have e21b : star v * (1 - q) = 0 := by rw [mul_sub, mul_one, h3, sub_self]
    have hq1 : q + (1 - q) = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
    have hp1 : p + (1 - p) = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
    have hq2 : (1 - q) + q = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
    have hp2 : (1 - p) + p = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
    rw [halmosUnitary_star hp hq]
    constructor
    · change blockMatrix v (1 - q) (1 - p) (star v) *
          blockMatrix (star v) (1 - p) (1 - q) v = 1
      rw [blockMatrix_mul, hv', hv, hidq, hidp, e12a, e12b, e21a, e21b,
        hq1, hp2]
      simp only [add_zero]
      exact blockMatrix_one
    · change blockMatrix (star v) (1 - p) (1 - q) v *
          blockMatrix v (1 - q) (1 - p) (star v) = 1
      rw [blockMatrix_mul, hv, hv', hidp, hidq, e21b, e21a, e12b, e12a,
        hp1, hq2]
      simp only [add_zero]
      exact blockMatrix_one

  exact ⟨hpair.2, hpair.1⟩

/-- **Halmos conjugation.** Under the star-projection and partial-isometry relations `v*v=p`,
`vv*=q`, `vv*v=v`, the matrix `H=H(v,p,q)` satisfies `H diag(I,0) H*=diag(q,1-p)`.
-/
theorem halmosUnitary_conj_diag
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv : star v * v = p) (hv' : v * star v = q)
    (hpi : v * star v * v = v) :
    halmosUnitary v p q * blockDiagonal 1 0 * star (halmosUnitary v p q) =
      blockDiagonal q (1 - p) := by
  obtain ⟨h1, -, -, h4⟩ := partialIsometry_identities hv hv' hpi
  have hidp : (1 - p) * (1 - p) = 1 - p := hp.one_sub.isIdempotentElem.eq
  have e12a : v * (1 - p) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
  have e21a : (1 - p) * star v = 0 := by rw [sub_mul, one_mul, h4, sub_self]
  rw [halmosUnitary_star hp hq, blockDiagonal_eq_blockMatrix,
    blockDiagonal_eq_blockMatrix]
  change blockMatrix v (1 - q) (1 - p) (star v) * blockMatrix 1 0 0 0 *
      blockMatrix (star v) (1 - p) (1 - q) v =
    blockMatrix q 0 0 (1 - p)
  rw [blockMatrix_mul, blockMatrix_mul]
  simp only [mul_one, mul_zero, zero_mul, add_zero, hv', e12a,
    e21a, hidp]

section ScalarRotation
variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

private theorem smulOne_mul_smulOne (a b : ℂ) (M : ℕ) :
    (a • (1 : CStarMatrix (Fin M) (Fin M) A)) *
        (b • (1 : CStarMatrix (Fin M) (Fin M) A)) =
      (a * b) • (1 : CStarMatrix (Fin M) (Fin M) A) := by
  rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]

private theorem star_ofReal_smul_one (x : ℝ) (M : ℕ) :
    star ((x : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) A)) =
      (x : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) A) := by
  rw [star_smul, star_one]
  congr 1
  simp

/-- **Scalar block rotation.** `R_M(θ)=[[cos(θ)I,sin(θ)I],[-sin(θ)I,cos(θ)I]]`. -/
def scalarRotation (θ : ℝ) (M : ℕ) :
    CStarMatrix (Fin (M + M)) (Fin (M + M)) A :=
  blockMatrix
    ((Real.cos θ : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) A))
    ((Real.sin θ : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) A))
    (((-Real.sin θ : ℝ) : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) A))
    ((Real.cos θ : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) A))

/-- **Rotation at zero.** `R_M(0)=I`. -/
theorem scalarRotation_zero (M : ℕ) : scalarRotation (A := A) 0 M = 1 := by
  simp only [scalarRotation, Real.cos_zero, Real.sin_zero, neg_zero,
    Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul]
  exact blockMatrix_one

/-- **Adjoint rotation.** `R_M(θ)*=R_M(-θ)`. -/
theorem star_scalarRotation (θ : ℝ) (M : ℕ) :
    star (scalarRotation θ M) = scalarRotation (A := A) (-θ) M := by
  simp only [scalarRotation, Real.cos_neg, Real.sin_neg, neg_neg,
    blockMatrix_star, star_ofReal_smul_one]

/-- **Unitary rotation.** `R_M(θ)R_M(θ)*=R_M(θ)*R_M(θ)=I`. -/
theorem scalarRotation_mem_unitary (θ : ℝ) (M : ℕ) :
    scalarRotation (A := A) θ M ∈ unitary _ := by
  have hpair : scalarRotation (A := A) θ M * star (scalarRotation (A := A) θ M) = 1 ∧
      star (scalarRotation (A := A) θ M) * scalarRotation (A := A) θ M = 1 := by

    have hd : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
        (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← pow_two, ← pow_two, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    have hd' : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) +
        (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
      rw [add_comm]
      exact hd
    have hd2 : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
        ((-Real.sin θ : ℝ) : ℂ) * ((-Real.sin θ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      norm_cast
      linear_combination Real.cos_sq_add_sin_sq θ
    have hd2' : ((-Real.sin θ : ℝ) : ℂ) * ((-Real.sin θ : ℝ) : ℂ) +
        (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
      rw [add_comm]
      exact hd2
    have ho1 : (Real.cos θ : ℂ) * ((-Real.sin θ : ℝ) : ℂ) +
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      norm_cast
      ring
    have ho1' : (Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
        (Real.cos θ : ℂ) * ((-Real.sin θ : ℝ) : ℂ) = 0 := by
      rw [add_comm]
      exact ho1
    have ho2 : ((-Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) +
        (Real.cos θ : ℂ) * (Real.sin θ : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      norm_cast
      ring
    have ho2' : (Real.cos θ : ℂ) * (Real.sin θ : ℂ) +
        ((-Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) = 0 := by
      rw [add_comm]
      exact ho2
    rw [star_scalarRotation]
    simp only [scalarRotation, Real.cos_neg, Real.sin_neg, neg_neg]
    constructor <;>
      rw [blockMatrix_mul,
        show (1 : CStarMatrix (Fin (M + M)) (Fin (M + M)) A) =
          blockMatrix 1 0 0 1 from blockMatrix_one.symm] <;>
      congr 1 <;>
      rw [smulOne_mul_smulOne, smulOne_mul_smulOne, ← add_smul] <;>
      simp only [hd, hd', hd2, hd2', ho1, ho1', ho2, ho2', one_smul,
        zero_smul]
  exact ⟨hpair.2, hpair.1⟩

/-- **Positive quarter-turn.** `R_M(π/2)=[[0,I],[-I,0]]`. -/
theorem scalarRotation_pi_div_two (M : ℕ) :
    scalarRotation (A := A) (Real.pi / 2) M =
      blockMatrix (0 : CStarMatrix (Fin M) (Fin M) A)
        (1 : CStarMatrix (Fin M) (Fin M) A)
        (-1 : CStarMatrix (Fin M) (Fin M) A)
        (0 : CStarMatrix (Fin M) (Fin M) A) := by
  simp only [scalarRotation, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    zero_smul, one_smul, neg_smul]

/-- **Negative quarter-turn.** `R_M(-π/2)=[[0,-I],[I,0]]`. -/
theorem scalarRotation_neg_pi_div_two (M : ℕ) :
    scalarRotation (A := A) (-(Real.pi / 2)) M =
      blockMatrix (0 : CStarMatrix (Fin M) (Fin M) A)
        (-1 : CStarMatrix (Fin M) (Fin M) A)
        (1 : CStarMatrix (Fin M) (Fin M) A)
        (0 : CStarMatrix (Fin M) (Fin M) A) := by
  simp only [scalarRotation, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, neg_neg,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    zero_smul, one_smul, neg_smul]

end ScalarRotation

/-- **Coefficient naturality of the shared rotation.** Entrywise unital coefficient maps preserve
its scalar blocks. This includes the canonical map from complex scalars to any coefficient algebra.
-/
theorem map_scalarRotation
    {A : Type u} {B : Type v} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (f : A →⋆ₐ[ℂ] B) (θ : ℝ) (M : ℕ) :
    CStarMatrix.mapStarAlgHom f (scalarRotation (A := A) θ M) =
      scalarRotation (A := B) θ M := by
  apply CStarMatrix.ext
  intro i j
  change f (scalarRotation (A := A) θ M i j) = scalarRotation (A := B) θ M i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin M ⊕ Fin M ≃ Fin (M + M)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin M ⊕ Fin M ≃ Fin (M + M)).surjective j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [scalarRotation, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      ← Fin.natAdd_eq_addNat, blockMatrix_castAdd_castAdd, blockMatrix_castAdd_natAdd,
      blockMatrix_natAdd_castAdd, blockMatrix_natAdd_natAdd, CStarMatrix.smul_apply,
      CStarMatrix.one_apply]
    by_cases h : i = j <;>
      simp only [h, if_true, if_false, map_smul, map_one, map_zero, smul_zero]

/-- **Whitehead matrix.** For a square matrix `W`, form
`R(θ) diag(W,I) R(-θ) diag(I,W*)` using the same coefficient rotation.
-/
def whiteheadMatrix
    {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {M : ℕ}
    (W : CStarMatrix (Fin M) (Fin M) A) (θ : ℝ) :
    CStarMatrix (Fin (M + M)) (Fin (M + M)) A :=
  (scalarRotation (A := A) θ M * blockDiagonal W 1 *
    scalarRotation (A := A) (-θ) M) * blockDiagonal 1 (star W)

/-- **Unitarity of the Whitehead matrix.** Unitary membership of `W` makes every path value unitary.
-/
theorem whiteheadMatrix_mem_unitary
    {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {M : ℕ}
    {W : CStarMatrix (Fin M) (Fin M) A} (hW : W ∈ unitary _) (θ : ℝ) :
    whiteheadMatrix W θ ∈ unitary _ := by
  exact (unitary _).mul_mem
    ((unitary _).mul_mem
      ((unitary _).mul_mem (scalarRotation_mem_unitary θ M)
        (blockDiagonal_mem_unitary hW (unitary _).one_mem))
      (scalarRotation_mem_unitary (-θ) M))
    (blockDiagonal_mem_unitary (unitary _).one_mem (Unitary.star_mem hW))

/-- **Initial Whitehead value.** At angle zero the value is `diag(W,W*)`. -/
theorem whiteheadMatrix_zero
    {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {M : ℕ}
    (W : CStarMatrix (Fin M) (Fin M) A) :
    whiteheadMatrix W 0 = blockDiagonal W (star W) := by
  simp only [whiteheadMatrix, neg_zero, scalarRotation_zero, one_mul, mul_one,
    blockDiagonal_mul]

/-- **Terminal Whitehead value.** At angle `π/2` the value of the unitary path is identity. -/
theorem whiteheadMatrix_pi_div_two
    {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {M : ℕ}
    {W : CStarMatrix (Fin M) (Fin M) A} (hW : W ∈ unitary _) :
    whiteheadMatrix W (Real.pi / 2) = 1 := by
  rw [whiteheadMatrix, scalarRotation_pi_div_two, scalarRotation_neg_pi_div_two]
  simp only [blockDiagonal_eq_blockMatrix, blockMatrix_mul,
    zero_mul, mul_zero, one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_zero,
    zero_add, add_zero, Unitary.mul_star_self_of_mem hW,
    Unitary.star_mul_self_of_mem hW, blockMatrix_one]

section NormedWhitehead
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Norm continuity of coefficient rotations.** The coefficient rotation varies continuously.
-/
theorem continuous_scalarRotation (M : ℕ) :
    Continuous (fun θ : ℝ => scalarRotation (A := A) θ M) := by
  change Continuous
    ((CStarMatrix.ofMatrixL (m := Fin (M + M)) (n := Fin (M + M)) (A := A)) ∘
      fun theta => CStarMatrix.ofMatrix.symm (scalarRotation (A := A) theta M))
  let e : Matrix (Fin (M + M)) (Fin (M + M)) A ≃L[ℂ]
      CStarMatrix (Fin (M + M)) (Fin (M + M)) A := CStarMatrix.ofMatrixL
  apply e.continuous.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin M ⊕ Fin M ≃ Fin (M + M)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin M ⊕ Fin M ≃ Fin (M + M)).surjective j
  rcases i with i | i <;> rcases j with j | j
  · simpa only [scalarRotation, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_left,
      CStarKTheory.blockMatrix_castAdd_castAdd, CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_cos).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin M) (Fin M) A) i j))
  · simpa only [scalarRotation, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      ← Fin.natAdd_eq_addNat, CStarKTheory.blockMatrix_castAdd_natAdd,
      CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_sin).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin M) (Fin M) A) i j))
  · simpa only [scalarRotation, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      ← Fin.natAdd_eq_addNat, CStarKTheory.blockMatrix_natAdd_castAdd,
      CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply, Pi.neg_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_sin.neg).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin M) (Fin M) A) i j))
  · simpa only [scalarRotation, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_right, ← Fin.natAdd_eq_addNat,
      CStarKTheory.blockMatrix_natAdd_natAdd, CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_cos).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin M) (Fin M) A) i j))

/-- **Norm continuity of Whitehead matrices.** The fixed-matrix path uses continuous rotation
and multiplication in the coefficient C-star matrix algebra.
-/
theorem continuous_whiteheadMatrix {M : ℕ}
    (W : CStarMatrix (Fin M) (Fin M) A) : Continuous (whiteheadMatrix W) :=
  by
    unfold whiteheadMatrix
    apply Continuous.mul _ continuous_const
    apply Continuous.mul _ ((continuous_scalarRotation (A := A) M).comp continuous_neg)
    exact (continuous_scalarRotation (A := A) M).mul continuous_const

private theorem continuous_matrix_entry {M : ℕ} (i j : Fin M) :
    Continuous (fun T : CStarMatrix (Fin M) (Fin M) A => T i j) := by
  exact (continuous_apply j).comp ((continuous_apply i).comp
    (CStarMatrix.ofMatrixL (m := Fin M) (n := Fin M) (A := A)).symm.continuous)

end NormedWhitehead

private theorem continuous_entries_mul
    {𝕜 : Type*} [NonUnitalRing 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
    [ContinuousAdd 𝕜]
    {l m n : ℕ} {M : ℝ → CStarMatrix (Fin l) (Fin m) 𝕜}
    {N : ℝ → CStarMatrix (Fin m) (Fin n) 𝕜}
    (hM : ∀ i j, Continuous fun θ => M θ i j)
    (hN : ∀ i j, Continuous fun θ => N θ i j) (i : Fin l) (j : Fin n) :
    Continuous fun θ => (M θ * N θ) i j := by
  simp only [CStarMatrix.mul_apply]
  exact continuous_finsetSum _ fun k _ => (hM i k).mul (hN k j)

private theorem continuous_entries_star
    {𝕜 : Type*} [Star 𝕜] [TopologicalSpace 𝕜] [ContinuousStar 𝕜]
    {N : ℕ} {M : ℝ → CStarMatrix (Fin N) (Fin N) 𝕜}
    (hM : ∀ i j, Continuous fun θ => M θ i j) (i j : Fin N) :
    Continuous fun θ => (star (M θ)) i j := by
  simp only [CStarMatrix.star_apply]
  exact (hM j i).star


private theorem mapStarAlgHom_blockDiagonal
    {A : Type u} {B : Type v} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] {m n : ℕ}
    (f : A →⋆ₐ[ℂ] B) (U : CStarMatrix (Fin m) (Fin m) A)
    (V : CStarMatrix (Fin n) (Fin n) A) :
    CStarMatrix.mapStarAlgHom f (blockDiagonal U V) =
      blockDiagonal (CStarMatrix.mapStarAlgHom f U) (CStarMatrix.mapStarAlgHom f V) := by
  change (blockDiagonal U V).map f = blockDiagonal (U.map f) (V.map f)
  exact blockDiagonal_map f.toNonUnitalStarAlgHom U V

/-- **Four-block reference projection.** `whiteheadScalarDiag N=diag(I_N,0_N,0_(N+N))`. -/
def whiteheadScalarDiag (N : ℕ) :
    CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N))) ℂ :=
  blockDiagonal (blockDiagonal (1 : CStarMatrix (Fin N) (Fin N) ℂ) 0)
    (0 : CStarMatrix (Fin (N + N)) (Fin (N + N)) ℂ)

/-- **The scalar reference is a star projection.** -/
theorem isStarProjection_whiteheadScalarDiag (N : ℕ) :
    IsStarProjection (whiteheadScalarDiag N) :=
  isStarProjection_blockDiagonal
    (isStarProjection_blockDiagonal (IsStarProjection.one _) (IsStarProjection.zero _))
    (IsStarProjection.zero _)

private def centeredWhiteheadMatrix
    {B : Type v} [NonUnitalCStarAlgebra B] {M : ℕ}
    (W : CStarMatrix (Fin M) (Fin M) (Unitization ℂ B)) (θ : ℝ) :=
  CStarMatrix.mapStarAlgHom (StarAlgHom.ofId ℂ (Unitization ℂ B))
      (star (CStarMatrix.mapStarAlgHom (Unitization.fstStarAlgHom B)
        (whiteheadMatrix W θ))) * whiteheadMatrix W θ

/-- **Initial scalar correction.** Apply the canonical scalar projection to `diag(H,H*)`. -/
def whiteheadScalarCorrection
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    (v p q : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)) :=
  CStarMatrix.mapStarAlgHom (Unitization.fstStarAlgHom B)
    (blockDiagonal (halmosUnitary v p q) (star (halmosUnitary v p q)))

/-- **Scalar-centered projection Whitehead path.** The actual partial isometry yields a path of
star projections with fixed scalar reference and the stated scalar-conjugate initial value.
-/
theorem exists_whiteheadPath
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    {p q v : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv : star v * v = p) (hv' : v * star v = q) :
    ∃ P : ℝ → CStarMatrix (Fin ((N + N) + (N + N)))
        (Fin ((N + N) + (N + N))) (Unitization ℂ B),
      (∀ θ, IsStarProjection (P θ)) ∧
      (∀ θ i j, (P θ i j).fst = whiteheadScalarDiag N i j) ∧
      (∀ i j, Continuous fun θ => (P θ i j).snd) ∧
      (P (Real.pi / 2) =
        CStarMatrix.mapStarAlgHom (StarAlgHom.ofId ℂ (Unitization ℂ B))
          (whiteheadScalarDiag N)) ∧
      (P 0 =
        CStarMatrix.mapStarAlgHom (StarAlgHom.ofId ℂ (Unitization ℂ B))
          (star (whiteheadScalarCorrection v p q)) *
            blockDiagonal (blockDiagonal q (1 - p)) 0 *
        CStarMatrix.mapStarAlgHom (StarAlgHom.ofId ℂ (Unitization ℂ B))
          (whiteheadScalarCorrection v p q)) ∧
      whiteheadScalarCorrection v p q ∈ unitary _ := by
  letI : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  letI : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  letI : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  let M := (N + N) + (N + N)
  let σ : CStarMatrix (Fin M) (Fin M) (Unitization ℂ B) →⋆ₐ[ℂ]
      CStarMatrix (Fin M) (Fin M) ℂ :=
    CStarMatrix.mapStarAlgHom (Unitization.fstStarAlgHom B)
  let ι : CStarMatrix (Fin M) (Fin M) ℂ →⋆ₐ[ℂ]
      CStarMatrix (Fin M) (Fin M) (Unitization ℂ B) :=
    CStarMatrix.mapStarAlgHom (StarAlgHom.ofId ℂ (Unitization ℂ B))
  have hσapply (T : CStarMatrix (Fin M) (Fin M) (Unitization ℂ B)) (i j : Fin M) :
      σ T i j = (T i j).fst := by
    change Unitization.fstStarAlgHom B (T i j) = (T i j).fst
    rfl
  have hιapply (T : CStarMatrix (Fin M) (Fin M) ℂ) (i j : Fin M) :
      ι T i j = Unitization.inl (T i j) := by
    change algebraMap ℂ (Unitization ℂ B) (T i j) = Unitization.inl (T i j)
    simp only [Unitization.algebraMap_eq_inl]
  have hσι (T : CStarMatrix (Fin M) (Fin M) ℂ) : σ (ι T) = T := by
    ext i j
    rw [hσapply, hιapply, Unitization.fst_inl]
  set W := halmosUnitary v p q with hWdef
  have hpi : v * star v * v = v := mul_star_mul_self_of_isStarProjection hv' hq
  have hWunit : W ∈ unitary _ := halmosUnitary_mem_unitary hp hq hv hv' hpi
  have hWconj : W * blockDiagonal 1 0 * star W = blockDiagonal q (1 - p) :=
    halmosUnitary_conj_diag hp hq hv hv' hpi
  have hUunit (θ : ℝ) : whiteheadMatrix W θ ∈ unitary _ :=
    whiteheadMatrix_mem_unitary hWunit θ
  have hCunit (θ : ℝ) : centeredWhiteheadMatrix W θ ∈ unitary _ :=
    (unitary _).mul_mem
      (Unitary.map_mem ι (Unitary.star_mem (Unitary.map_mem σ (hUunit θ)))) (hUunit θ)
  have hCpart (θ : ℝ) : σ (centeredWhiteheadMatrix W θ) = 1 := by
    change σ (ι (star (σ (whiteheadMatrix W θ))) * whiteheadMatrix W θ) = 1
    rw [map_mul, hσι]
    exact Unitary.star_mul_self_of_mem (Unitary.map_mem σ (hUunit θ))
  have hUcont := continuous_whiteheadMatrix W
  have hUentry (i j : Fin M) : Continuous fun θ => whiteheadMatrix W θ i j :=
    (continuous_matrix_entry i j).comp hUcont
  have hσentry (i j : Fin M) : Continuous fun θ => σ (whiteheadMatrix W θ) i j := by
    simp only [hσapply]
    exact Unitization.continuous_fst.comp (hUentry i j)
  have hCentry (i j : Fin M) : Continuous fun θ => centeredWhiteheadMatrix W θ i j := by
    change Continuous fun θ => (ι (star (σ (whiteheadMatrix W θ))) * whiteheadMatrix W θ) i j
    simp only [CStarMatrix.mul_apply]
    apply continuous_finsetSum
    intro k hk
    refine Continuous.mul ?_ (hUentry k j)
    simp only [hιapply, CStarMatrix.star_apply]
    have hinl : Continuous (Unitization.inl : ℂ → Unitization ℂ B) := by
      have h : (Unitization.inl : ℂ → Unitization ℂ B) =
          fun z => z • (1 : Unitization ℂ B) := by
        funext z
        rw [← Unitization.algebraMap_eq_inl]
        exact Algebra.algebraMap_eq_smul_one z
      rw [h]
      exact continuous_id.smul continuous_const
    exact hinl.comp (hσentry k i).star
  have hU0 : whiteheadMatrix W 0 = blockDiagonal W (star W) := whiteheadMatrix_zero W
  have hσ0 : σ (whiteheadMatrix W 0) = whiteheadScalarCorrection v p q := by
    rw [hU0]
    rfl
  have hC0 : centeredWhiteheadMatrix W 0 =
      ι (star (whiteheadScalarCorrection v p q)) * blockDiagonal W (star W) := by
    change ι (star (σ (whiteheadMatrix W 0))) * whiteheadMatrix W 0 = _
    rw [hσ0, hU0]
  have hChalf : centeredWhiteheadMatrix W (Real.pi / 2) = 1 := by
    change ι (star (σ (whiteheadMatrix W (Real.pi / 2)))) *
      whiteheadMatrix W (Real.pi / 2) = 1
    rw [whiteheadMatrix_pi_div_two hWunit, map_one, star_one, map_one, mul_one]
  have hDemb : ι (whiteheadScalarDiag N) = blockDiagonal (blockDiagonal 1 0) 0 := by
    unfold ι whiteheadScalarDiag
    rw [mapStarAlgHom_blockDiagonal, mapStarAlgHom_blockDiagonal, map_one, map_zero, map_zero]
  have hmid : blockDiagonal W (star W) * ι (whiteheadScalarDiag N) *
      blockDiagonal (star W) W = blockDiagonal (blockDiagonal q (1 - p)) 0 := by
    rw [hDemb, blockDiagonal_mul, blockDiagonal_mul, hWconj]
    simp only [mul_zero, zero_mul]
  refine ⟨fun θ => centeredWhiteheadMatrix W θ * ι (whiteheadScalarDiag N) *
    star (centeredWhiteheadMatrix W θ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    exact isStarProjection_isometry_conj
      ((isStarProjection_whiteheadScalarDiag N).map ι)
      (by simpa only [← CStarMatrix.star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem (hCunit θ))
  · intro θ i j
    have hpart : σ (centeredWhiteheadMatrix W θ * ι (whiteheadScalarDiag N) *
        star (centeredWhiteheadMatrix W θ)) = whiteheadScalarDiag N := by
      rw [map_mul, map_mul, map_star, hCpart, hσι, star_one, one_mul, mul_one]
    rw [← hσapply, hpart]
  · intro i j
    exact Unitization.continuous_snd.comp
      (continuous_entries_mul
        (M := fun θ => centeredWhiteheadMatrix W θ * ι (whiteheadScalarDiag N))
        (N := fun θ => star (centeredWhiteheadMatrix W θ))
        (continuous_entries_mul (M := centeredWhiteheadMatrix W)
          (N := fun _ => ι (whiteheadScalarDiag N)) hCentry (fun _ _ => continuous_const))
        (continuous_entries_star (M := centeredWhiteheadMatrix W) hCentry) i j)
  · change centeredWhiteheadMatrix W (Real.pi / 2) * ι (whiteheadScalarDiag N) *
      star (centeredWhiteheadMatrix W (Real.pi / 2)) = ι (whiteheadScalarDiag N)
    rw [hChalf, star_one, one_mul, mul_one]
  · change centeredWhiteheadMatrix W 0 * ι (whiteheadScalarDiag N) *
      star (centeredWhiteheadMatrix W 0) =
        ι (star (whiteheadScalarCorrection v p q)) *
          blockDiagonal (blockDiagonal q (1 - p)) 0 * ι (whiteheadScalarCorrection v p q)
    rw [hC0, star_mul]
    have hstar : star (blockDiagonal W (star W)) = blockDiagonal (star W) W := by
      simpa only [← CStarMatrix.star_eq_conjTranspose, star_star] using
        (blockDiagonal_conjTranspose W (star W))
    rw [hstar, ← map_star, star_star]
    calc
      _ = ι (star (whiteheadScalarCorrection v p q)) *
          (blockDiagonal W (star W) * ι (whiteheadScalarDiag N) *
            blockDiagonal (star W) W) * ι (whiteheadScalarCorrection v p q) := by
        simp only [mul_assoc]
      _ = _ := by rw [hmid]
  · have h := Unitary.map_mem σ (hUunit 0)
    rwa [hσ0] at h

end

end CStarKTheory
