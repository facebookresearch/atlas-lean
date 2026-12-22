/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Zayn Blore

Adapted from `CsdLean4/Mathlib/Analysis/InnerProductSpace/Gleason/ProjectionPackage.lean` of
https://github.com/zblore/csd-lean4 at revision 1cd5cbe8aa660f1611cf5705a19b37bd3596df2c.
Changes: module paths and the namespace moved under `MathlibExt`; documentation edited;
`isStarProjection_sum` proved from Mathlib's `IsStarProjection.sum`.
-/
module

public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Gleason's theorem, finite-dimensional: the projection package and its frame function

The statement side of the finite-dimensional Gleason theorem, and the first reductions of its
proof, which are pure linear algebra.

A **projection package** on `ℂᴺ` assigns to every orthogonal projection `P` (an `IsStarProjection`
matrix — self-adjoint idempotent) a number `p P` with `0 ≤ p P`, `p 1 = 1`, and
`p (P + Q) = p P + p Q` whenever `P * Q = 0`. Gleason's theorem says that for `N ≥ 3` such a
`p` is `P ↦ Re Tr(ρ P)` for a unique density matrix `ρ`; the theorem is
`ProjectionPackage.gleason_representation` in `Gleason/Core.lean`, and this file sets up:

* `rankOne v = |v⟩⟨v|`, a star projection for `‖v‖ = 1` (`isStarProjection_rankOne`), phase
  invariant (`rankOne_smul_of_norm_one`), with `∑ᵢ rankOne (bᵢ) = 1` over every orthonormal basis
  (`sum_rankOne_orthonormalBasis`) and pairwise-orthogonal products over orthonormal families;
* `ProjectionPackage.p_sum` — additivity over any finite family of pairwise-orthogonal
  projections (induction on `IsStarProjection.add`), `p_zero`, `p_le_one`;
* **A1**, the frame function `frame v = p (rankOne v)`: on unit vectors its values lie in
  `[0, 1]`; it is constant on phases (`frame_smul`), summing to `1` over every orthonormal basis
  (`sum_frame_orthonormalBasis`), i.e. `IsFrameFunction ℂ OP.frame 1`;
* **A2**, restriction: for a complex-orthonormal family `e : Fin k → ℂᴺ`, the function
  `realRestrict OP e x = frame (∑ᵢ xᵢ eᵢ)` on `ℝᵏ` is a real frame function with weight
  `p (∑ᵢ rankOne (eᵢ))` (`isFrameFunction_realRestrict`) — for `k = 3` a frame function on the
  real sphere `S²`, the input of Gleason's core lemma.

## Design

Projections are matrices with `IsStarProjection` (Mathlib's self-adjoint idempotents), and `p`
is a total function on matrices whose values off the projections are never constrained: this
keeps every statement free of subtypes, and Mathlib's `IsStarProjection.add` is exactly the
closure property the additivity axiom needs. Vectors live in `EuclideanSpace ℂ (Fin N)` and
rank-one projections are `vecMulVec v (star v)`, so `Matrix.posSemidef_vecMulVec_self_star` and
the `vecMulVec` calculus apply verbatim.

## Source

Gleason 1957, *J. Math. Mech.* **6**, 885 (§1 frame functions, §3 the complex reduction);
Cooke–Keane–Moran 1985, *Math. Proc. Cambridge Philos. Soc.* **98**, 117 (not read; unverified), for
the elementary proof of the core lemma.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace MathlibExt.Analysis.Gleason

/-! ### Column matrices and Gram identities, over any `RCLike` field -/

section Gram

variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}

-- The matrix whose `i`-th column is `e i`.
def colMatrix (e : Fin k → EuclideanSpace 𝕜 (Fin N)) : Matrix (Fin N) (Fin k) 𝕜 :=
  Matrix.of fun a i => e i a

omit [RCLike 𝕜] in
@[simp] lemma colMatrix_apply (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (a : Fin N) (i : Fin k) :
    colMatrix e a i = e i a := rfl

-- The Gram matrix of a family: `(Eᴴ E) i j = ⟪e i, e j⟫`.
lemma conjTranspose_mul_colMatrix_apply (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (i j : Fin k) :
    ((colMatrix e)ᴴ * colMatrix e) i j = ⟪e i, e j⟫_𝕜 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply', RCLike.star_def]

-- An orthonormal family has Gram matrix `1`.
lemma conjTranspose_mul_colMatrix_of_orthonormal {e : Fin k → EuclideanSpace 𝕜 (Fin N)}
    (he : Orthonormal 𝕜 e) : (colMatrix e)ᴴ * colMatrix e = 1 := by
  ext i j
  rw [conjTranspose_mul_colMatrix_apply, orthonormal_iff_ite.mp he, Matrix.one_apply]

-- An orthonormal basis has `E Eᴴ = 1` as well (square matrices).
lemma colMatrix_mul_conjTranspose_of_orthonormalBasis
    (b : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 (Fin N))) :
    colMatrix b * (colMatrix b)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_colMatrix_of_orthonormal b.orthonormal)

-- `E *ᵥ c = ∑ᵢ cᵢ • eᵢ`.
lemma colMatrix_mulVec (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (c : Fin k → 𝕜) :
    colMatrix e *ᵥ c = ⇑(∑ i, c i • e i) := by
  ext a
  simp [Matrix.mulVec, dotProduct, mul_comm]

-- `∑ᵢ |eᵢ⟩⟨eᵢ| = E Eᴴ`.
lemma sum_vecMulVec_eq_colMatrix_mul (e : Fin k → EuclideanSpace 𝕜 (Fin N)) :
    ∑ i, vecMulVec (⇑(e i)) (star ⇑(e i)) = colMatrix e * (colMatrix e)ᴴ := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

end Gram

/-! ### Rank-one projections -/

variable {N : ℕ}

-- **The rank-one projection** `|v⟩⟨v|` onto `v` (a projection when `‖v‖ = 1`).
def rankOne (v : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  vecMulVec (⇑v) (star ⇑v)

lemma rankOne_apply (v : EuclideanSpace ℂ (Fin N)) (a c : Fin N) :
    rankOne v a c = v a * conj (v c) := rfl

lemma rankOne_posSemidef (v : EuclideanSpace ℂ (Fin N)) : (rankOne v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (R := ℂ) (⇑v)

lemma rankOne_isHermitian (v : EuclideanSpace ℂ (Fin N)) : (rankOne v).IsHermitian :=
  (rankOne_posSemidef v).isHermitian

-- `|v⟩⟨v| |w⟩⟨w| = ⟪v, w⟫ |v⟩⟨w|`.
lemma rankOne_mul_rankOne (v w : EuclideanSpace ℂ (Fin N)) :
    rankOne v * rankOne w = ⟪v, w⟫_ℂ • vecMulVec (⇑v) (star ⇑w) := by
  rw [rankOne, rankOne, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma rankOne_mul_self {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) :
    rankOne v * rankOne v = rankOne v := by
  rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, hv]
  simp [rankOne]

lemma rankOne_mul_rankOne_of_inner_eq_zero {v w : EuclideanSpace ℂ (Fin N)}
    (h : ⟪v, w⟫_ℂ = 0) : rankOne v * rankOne w = 0 := by
  rw [rankOne_mul_rankOne, h, zero_smul]

-- `|v⟩⟨v|` is an orthogonal projection for every unit vector `v`.
lemma isStarProjection_rankOne {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) :
    IsStarProjection (rankOne v) where
  isIdempotentElem := rankOne_mul_self hv
  isSelfAdjoint := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    exact (rankOne_isHermitian v).eq

-- Phase invariance: `|c v⟩⟨c v| = |v⟩⟨v|` for `‖c‖ = 1`.
lemma rankOne_smul_of_norm_one {c : ℂ} (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    rankOne (c • v) = rankOne v := by
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [rankOne, rankOne]
  change vecMulVec (c • ⇑v) (star (c • ⇑v)) = _
  rw [star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, Complex.star_def, hcc, one_smul]

-- The rank-one projections of an orthonormal family are pairwise orthogonal.
lemma rankOne_mul_rankOne_of_orthonormal {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {i j : Fin k} (hij : i ≠ j) : rankOne (e i) * rankOne (e j) = 0 :=
  rankOne_mul_rankOne_of_inner_eq_zero (he.inner_eq_zero hij)

-- `∑ᵢ |eᵢ⟩⟨eᵢ| = E Eᴴ` for the column matrix `E` of the family.
lemma sum_rankOne_eq (e : Fin N → EuclideanSpace ℂ (Fin N)) :
    ∑ i, rankOne (e i) = colMatrix e * (colMatrix e)ᴴ :=
  sum_vecMulVec_eq_colMatrix_mul e

-- **Resolution of the identity:** `∑ᵢ |bᵢ⟩⟨bᵢ| = 1` over an orthonormal basis.
lemma sum_rankOne_orthonormalBasis (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    ∑ i, rankOne (b i) = 1 := by
  rw [sum_rankOne_eq, colMatrix_mul_conjTranspose_of_orthonormalBasis]

/-! ### Frame functions -/

/-- **Frame function on $\mathbb{K}^n$.** Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, $n$ a
natural number, and $\mathbb{K}^n$ the space of $n$-tuples with its standard inner product. A
function $f : \mathbb{K}^n \to \mathbb{R}$ is a frame function of weight $W \in \mathbb{R}$ if
$f(b_1) + \dots + f(b_n) = W$ for every orthonormal basis $(b_1, \dots, b_n)$ of $\mathbb{K}^n$.

Only the values of $f$ at unit vectors matter, and neither a sign condition nor any regularity is
required. For $n = 0$ the only basis is empty and the condition says $W = 0$.

Source: A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6
(1957), 885-893, §1. -/
def IsFrameFunction (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (f : EuclideanSpace 𝕜 (Fin n) → ℝ)
    (W : ℝ) : Prop :=
  ∀ b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)), ∑ i, f (b i) = W

/-! ### The projection package -/

/-- **Projection package.** Let $N$ be a natural number. An orthogonal projection here is an
$N \times N$ complex matrix $P$ with $P^2 = P$ and $P^* = P$, where $P^*$ is the conjugate
transpose. A projection package on $\mathbb{C}^N$ is a function $p$ from $N \times N$ complex
matrices to $\mathbb{R}$ such that

- $p(P) \ge 0$ for every orthogonal projection $P$;
- $p(I) = 1$ for the identity matrix $I$;
- $p(P + Q) = p(P) + p(Q)$ for all orthogonal projections $P$, $Q$ with $PQ = 0$.

The values of $p$ at matrices that are not orthogonal projections are unconstrained. For $N = 0$
there is no projection package: then $I = 0$, and additivity at $P = Q = 0$ would force
$p(I) = p(0) = 0$. -/
structure ProjectionPackage (N : ℕ) where
  -- The assignment.
  p : Matrix (Fin N) (Fin N) ℂ → ℝ
  -- `0 ≤ p P` for every projection.
  nonneg : ∀ P, IsStarProjection P → 0 ≤ p P
  -- `p 1 = 1`.
  total_one : p 1 = 1
  -- `p (P + Q) = p P + p Q` for orthogonal projections (`P * Q = 0`).
  additive : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q

namespace ProjectionPackage

variable (OP : ProjectionPackage N)

-- `p 0 = 0`: `0 = 0 + 0` with `0 * 0 = 0`.
theorem p_zero : OP.p 0 = 0 := by
  have h := OP.additive 0 0 (IsStarProjection.zero _) (IsStarProjection.zero _) (by simp)
  rw [add_zero] at h
  linarith

-- `p P ≤ 1`: `P + (1 − P) = 1` and `p (1 − P) ≥ 0`.
theorem p_le_one {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) : OP.p P ≤ 1 := by
  have h := OP.additive P (1 - P) hP hP.one_sub hP.mul_one_sub_self
  rw [add_sub_cancel, OP.total_one] at h
  have := OP.nonneg (1 - P) hP.one_sub
  linarith

-- A finite sum of pairwise-orthogonal projections is a projection: Mathlib's
-- `IsStarProjection.sum`, with orthogonality stated as `P i * P j = 0`.
theorem isStarProjection_sum {ι : Type*} (P : ι → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : ∀ i j, i ≠ j → P i * P j = 0) (s : Finset ι) :
    IsStarProjection (∑ i ∈ s, P i) :=
  IsStarProjection.sum (fun i _ => hP i) fun i _ j _ hij =>
    ((hP i).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hP j).isSelfAdjoint).mpr (horth i j hij)

-- **Additivity over any finite family of pairwise-orthogonal projections.**
theorem p_sum {ι : Type*} (P : ι → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : ∀ i j, i ≠ j → P i * P j = 0) (s : Finset ι) :
    OP.p (∑ i ∈ s, P i) = ∑ i ∈ s, OP.p (P i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [OP.p_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine OP.additive _ _ (hP a) (isStarProjection_sum P hP horth s) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => horth a j (fun h => ha (h ▸ hj))

/-- **Frame function of a projection package.** Let $N$ be a natural number and $p$ a projection
package on $\mathbb{C}^N$: a function $p$ from $N \times N$ complex matrices to $\mathbb{R}$ with
$p(P) \ge 0$ for every orthogonal projection $P$ (a matrix with $P^2 = P$ and $P^* = P$, where $P^*$
is the conjugate transpose), $p(I) = 1$ for the identity matrix $I$, and $p(P + Q) = p(P) + p(Q)$
for all orthogonal projections $P$, $Q$ with $PQ = 0$. The frame function of $p$ is
$f(v) = p(v v^*)$ for $v \in \mathbb{C}^N$, where $v v^*$ is the $N \times N$ matrix with entries
$v_j \overline{v_k}$.

For a unit vector $v$, $v v^*$ is the orthogonal projection onto the line $\mathbb{C} v$; for other
vectors $f(v)$ is the value of $p$ at a matrix that need not be a projection. -/
def frame (v : EuclideanSpace ℂ (Fin N)) : ℝ := OP.p (rankOne v)

theorem frame_nonneg {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) : 0 ≤ OP.frame v :=
  OP.nonneg _ (isStarProjection_rankOne hv)

theorem frame_le_one {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) : OP.frame v ≤ 1 :=
  OP.p_le_one (isStarProjection_rankOne hv)

-- The frame function is constant on phases.
theorem frame_smul {c : ℂ} (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    OP.frame (c • v) = OP.frame v := by
  rw [frame, frame, rankOne_smul_of_norm_one hc]

-- Additivity over the rank-one projections of an orthonormal family.
theorem p_sum_rankOne {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)} (he : Orthonormal ℂ e) :
    OP.p (∑ i, rankOne (e i)) = ∑ i, OP.frame (e i) :=
  OP.p_sum _ (fun i => isStarProjection_rankOne (he.norm_eq_one i))
    (fun _ _ hij => rankOne_mul_rankOne_of_orthonormal he hij) Finset.univ

-- **A1.** The frame function sums to `1` over every orthonormal basis.
theorem sum_frame_orthonormalBasis (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    ∑ i, OP.frame (b i) = 1 := by
  rw [← OP.p_sum_rankOne b.orthonormal, sum_rankOne_orthonormalBasis, OP.total_one]

/-- **The frame function of a projection package has weight one.** Let $N$ be a natural number, $p$
a projection package on $\mathbb{C}^N$: a function $p$ from $N \times N$ complex matrices to
$\mathbb{R}$ with $p(P) \ge 0$ for every orthogonal projection $P$ (a matrix with $P^2 = P$ and
$P^* = P$, where $P^*$ is the conjugate transpose), $p(I) = 1$ for the identity matrix $I$, and
$p(P + Q) = p(P) + p(Q)$ for all orthogonal projections $P$, $Q$ with $PQ = 0$, and
$f(v) = p(v v^*)$ its frame function, where $v v^*$ has entries $v_j \overline{v_k}$. Then
$f(b_1) + \dots + f(b_N) = 1$ for every orthonormal basis $(b_1, \dots, b_N)$ of $\mathbb{C}^N$ with
its standard inner product. -/
theorem isFrameFunction_frame : IsFrameFunction ℂ OP.frame 1 :=
  OP.sum_frame_orthonormalBasis

/-! ### A2 — restriction to a completely real subspace -/

-- The vectors of `ℂᴺ` with real coordinates in a complex-orthonormal family `e`: the completely
-- real subspace `span_ℝ {e₁, …, eₖ}`, parametrised by `ℝᵏ`.
def realCombination {k : ℕ} (e : Fin k → EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℂ (Fin N) :=
  ∑ i, ((x i : ℝ) : ℂ) • e i

-- The complex column matrix of a real vector family.
lemma colMatrix_map_ofReal {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k)) :
    colMatrix (fun j => WithLp.toLp 2 fun i => ((b j i : ℝ) : ℂ))
      = (colMatrix b).map ((↑) : ℝ → ℂ) := by
  ext a i
  rfl

-- Transporting a real orthonormal family through a complex-orthonormal `e` gives a
-- complex-orthonormal family: `Gram = Bᴴ (Eᴴ E) B = Bᴴ B = 1`.
lemma orthonormal_realCombination {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {b : Fin k → EuclideanSpace ℝ (Fin k)} (hb : Orthonormal ℝ b) :
    Orthonormal ℂ fun j => realCombination e (b j) := by
  rw [orthonormal_iff_ite]
  intro j l
  have hcol : colMatrix (fun j => realCombination e (b j))
      = colMatrix e * (colMatrix b).map ((↑) : ℝ → ℂ) := by
    ext a j
    simp [realCombination, colMatrix_apply, Matrix.mul_apply, mul_comm]
  have hgram := conjTranspose_mul_colMatrix_apply (fun j => realCombination e (b j)) j l
  rw [hcol, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (colMatrix e)ᴴ,
    conjTranspose_mul_colMatrix_of_orthonormal he, Matrix.one_mul] at hgram
  rw [← hgram]
  have hB := conjTranspose_mul_colMatrix_of_orthonormal hb
  have hBc : ((colMatrix b).map ((↑) : ℝ → ℂ))ᴴ * (colMatrix b).map ((↑) : ℝ → ℂ)
      = ((colMatrix b)ᴴ * colMatrix b).map ((↑) : ℝ → ℂ) := by
    ext i i'
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hBc, hB]
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

-- The rank-one projections of a transported orthonormal basis sum to those of `e`: `∑ⱼ |wⱼ⟩⟨wⱼ| = E
-- (B Bᴴ) Eᴴ = E Eᴴ = ∑ᵢ |eᵢ⟩⟨eᵢ|`.
lemma sum_rankOne_realCombination {k : ℕ} (e : Fin k → EuclideanSpace ℂ (Fin N))
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    ∑ j, rankOne (realCombination e (b j)) = ∑ i, rankOne (e i) := by
  have hcol : colMatrix (fun j => realCombination e (b j))
      = colMatrix e * (colMatrix b).map ((↑) : ℝ → ℂ) := by
    ext a j
    simp [realCombination, colMatrix_apply, Matrix.mul_apply, mul_comm]
  have hBB : (colMatrix b).map ((↑) : ℝ → ℂ) * ((colMatrix b).map ((↑) : ℝ → ℂ))ᴴ = 1 := by
    have h := colMatrix_mul_conjTranspose_of_orthonormalBasis b
    have hmap : (colMatrix b).map ((↑) : ℝ → ℂ) * ((colMatrix b).map ((↑) : ℝ → ℂ))ᴴ
        = (colMatrix b * (colMatrix b)ᴴ).map ((↑) : ℝ → ℂ) := by
      ext i i'
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    rw [hmap, h]
    ext i i'
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [show ∑ j, rankOne (realCombination e (b j))
      = colMatrix (fun j => realCombination e (b j))
        * (colMatrix (fun j => realCombination e (b j)))ᴴ from
      sum_vecMulVec_eq_colMatrix_mul _,
    show ∑ i, rankOne (e i) = colMatrix e * (colMatrix e)ᴴ from
      sum_vecMulVec_eq_colMatrix_mul _,
    hcol, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (colMatrix e)ᴴ,
    hBB, Matrix.one_mul]

-- A real unit vector transports to a complex unit vector.
lemma norm_realCombination {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
    ‖realCombination e x‖ = 1 := by
  have hsq : ‖realCombination e x‖ ^ 2 = 1 := by
    rw [← @inner_self_eq_norm_sq ℂ, realCombination, he.inner_sum]
    have hc : ∑ i, conj ((x i : ℝ) : ℂ) * ((x i : ℝ) : ℂ) = ((∑ i, x i ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_ofReal, sq]
    rw [hc]
    change ((∑ i, x i ^ 2 : ℝ) : ℂ).re = 1
    rw [Complex.ofReal_re]
    have hx2 := hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hx2
    simpa [Real.norm_eq_abs, sq_abs] using hx2
  have := norm_nonneg (realCombination e x)
  nlinarith

/-- **Real restriction of the frame function.** Let $N$ and $k$ be natural numbers, $p$ a projection
package on $\mathbb{C}^N$: a function $p$ from $N \times N$ complex matrices to $\mathbb{R}$ with
$p(P) \ge 0$ for every orthogonal projection $P$ (a matrix with $P^2 = P$ and $P^* = P$, where $P^*$
is the conjugate transpose), $p(I) = 1$ for the identity matrix $I$, and $p(P + Q) = p(P) + p(Q)$
for all orthogonal projections $P$, $Q$ with $PQ = 0$, $f(v) = p(v v^*)$ its frame function ($v v^*$
has entries $v_j \overline{v_k}$), and $e_1, \dots, e_k$ vectors of $\mathbb{C}^N$. The real
restriction of $f$ along $e$ is the function $x \mapsto f(x_1 e_1 + \dots + x_k e_k)$ on
$\mathbb{R}^k$.

The definition imposes no condition on $e$. It is used for orthonormal $e$, whose real span is a
completely real subspace of $\mathbb{C}^N$. -/
def realRestrict {k : ℕ} (e : Fin k → EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin k)) :
    ℝ :=
  OP.frame (realCombination e x)

/-- **Real restrictions are frame functions.** Let $N$ and $k$ be natural numbers, $p$ a projection
package on $\mathbb{C}^N$: a function $p$ from $N \times N$ complex matrices to $\mathbb{R}$ with
$p(P) \ge 0$ for every orthogonal projection $P$ (a matrix with $P^2 = P$ and $P^* = P$, where $P^*$
is the conjugate transpose), $p(I) = 1$ for the identity matrix $I$, and $p(P + Q) = p(P) + p(Q)$
for all orthogonal projections $P$, $Q$ with $PQ = 0$, and $f(v) = p(v v^*)$ its frame function
($v v^*$ has entries $v_j \overline{v_k}$). Let $e_1, \dots, e_k$ be an orthonormal family in
$\mathbb{C}^N$ with its standard inner product. Then $g(x) = f(x_1 e_1 + \dots + x_k e_k)$ is a
frame function on $\mathbb{R}^k$ of weight $p(e_1 e_1^* + \dots + e_k e_k^*)$:
$g(b_1) + \dots + g(b_k) = p(e_1 e_1^* + \dots + e_k e_k^*)$ for every orthonormal basis
$(b_1, \dots, b_k)$ of $\mathbb{R}^k$. -/
theorem isFrameFunction_realRestrict {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) :
    IsFrameFunction ℝ (OP.realRestrict e) (OP.p (∑ i, rankOne (e i))) := by
  intro b
  rw [← sum_rankOne_realCombination e b, OP.p_sum_rankOne (orthonormal_realCombination he
    b.orthonormal)]
  rfl

-- The restriction is nonnegative on the real unit sphere.
theorem realRestrict_nonneg {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
    0 ≤ OP.realRestrict e x := by
  exact OP.frame_nonneg (norm_realCombination he hx)

end ProjectionPackage

end MathlibExt.Analysis.Gleason

end
