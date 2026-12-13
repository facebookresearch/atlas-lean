/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# A common symmetric basis for rank-one orthogonal perturbations of a normal matrix

An eigenbasis of the normal matrix admits independent phase changes. Choosing the phases
from a vector spanning the projection range makes the projection real in that basis,
without disturbing the diagonal normal matrix.
-/

open scoped ComplexConjugate

namespace Matrix.NormalProjectionPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev M (ι : Type*) := Matrix ι ι ℂ

private abbrev outer (v : ι → ℂ) := vecMulVec v (star v)

omit [DecidableEq ι] in
private lemma cong_outer (B : M ι) (v : ι → ℂ) : B * outer v * Bᴴ = outer (B *ᵥ v) := by
  rw [outer, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

omit [DecidableEq ι] in
private lemma represent {P : M ι} (hp : P.IsHermitian) (hi : P * P = P)
    (hr : P.rank = 1) :
    ∃ v : ι → ℂ, P = outer v := by
  classical
  obtain ⟨k, uniq⟩ := Fintype.card_eq_one_iff.mp (hp.rank_eq_card_non_zero_eigs.symm.trans hr)
  let f : ι → ℂ := fun j ↦ (hp.eigenvalues j : ℂ)
  let F := Unitary.conjStarAlgAut ℂ (M ι) (star hp.eigenvectorUnitary)
  have hF : F P = diagonal f := hp.conjStarAlgAut_star_eigenvectorUnitary
  have ide := congrArg F hi
  rw [map_mul, hF, diagonal_mul_diagonal] at ide
  have ek : f k = 1 := by
    have hf := congrArg (fun D : M ι ↦ D k k) ide
    simp only [diagonal_apply_eq] at hf
    exact (mul_eq_left₀ (by dsimp only [f]; exact_mod_cast k.property : f k ≠ 0)).mp hf
  -- Idempotence makes the only nonzero eigenvalue equal to one.
  have e : f = Pi.single k.val 1 := by
    ext j; by_cases hj : j = k.val
    · subst j; simpa using ek
    · have hz : hp.eigenvalues j = 0 := by
        by_contra hn; exact hj (congrArg Subtype.val (uniq ⟨j, hn⟩))
      simp [f, hz, hj]
  let v : ι → ℂ := Pi.single k.val 1
  have sv : star v = v := by ext j; simp [v, Pi.single_apply]
  have hd : diagonal f = outer v := by
    rw [e, Matrix.diagonal_single, Matrix.single_eq_single_vecMulVec_single]
    change _ = vecMulVec v (star v); rw [sv]
  let W := (hp.eigenvectorUnitary : M ι)
  refine ⟨W *ᵥ v, ?_⟩
  calc P = W * diagonal f * Wᴴ := hp.spectral_theorem
       _ = _ := by rw [hd, cong_outer]

private noncomputable def phase (c : ℂ) := if c = 0 then 1 else c / (‖c‖ : ℂ)

private lemma norm_phase (c : ℂ) : ‖phase c‖ = 1 := by by_cases h : c = 0 <;> simp [phase, h]

private lemma phase_real (c : ℂ) : conj (phase c) * c = (‖c‖ : ℂ) := by
  by_cases h : c = 0
  · simp [h, phase]
  · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    simp only [phase, ite_eq_right h, map_div₀, Complex.conj_ofReal]
    field_simp; rw [Complex.conj_mul']

private lemma pencil (N P : M ι) (hn : IsStarNormal N) (hp : P.IsHermitian)
    (hi : P * P = P) (hr : P.rank = 1) :
    ∃ U : unitaryGroup ι ℂ, ∀ a : ℂ, ((U : M ι)ᴴ * (N + a • P) * (U : M ι)).IsSymm := by
  obtain ⟨v, rfl⟩ := represent hp hi hr
  obtain ⟨B, hB, d, hd⟩ := exists_unitary_diagonal_of_isStarNormal hn
  let c := Bᴴ *ᵥ v
  -- Choose phases independently in the eigenbasis, including at zero coordinates.
  let p := fun i ↦ phase (c i)
  let D := diagonal p
  have hs (i) : conj (p i) * p i = 1 := by rw [Complex.conj_mul', norm_phase]; norm_num
  have hD : D ∈ unitaryGroup ι ℂ := by
    apply mem_unitaryGroup_iff'.mpr; change (diagonal p)ᴴ * diagonal p = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_eq_one]; funext i; exact hs i
  let U : unitaryGroup ι ℂ := (⟨B, hB⟩ : unitaryGroup ι ℂ) * ⟨D, hD⟩
  have simpD (A : M ι) : (U : M ι)ᴴ * A * (U : M ι) = Dᴴ * (Bᴴ * A * B) * D := by
    change (B * D)ᴴ * A * (B * D) = _; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have diagN : ((U : M ι)ᴴ * N * (U : M ι)).IsSymm := by
    rw [simpD, show Bᴴ * N * B = diagonal d from hd]
    dsimp only [D]; rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact isSymm_diagonal _
  have cv : (U : M ι)ᴴ *ᵥ v = fun i ↦ (‖c i‖ : ℂ) := by
    change (B * D)ᴴ *ᵥ v = _; rw [conjTranspose_mul, ← mulVec_mulVec]; change Dᴴ *ᵥ c = _
    ext i; dsimp only [D]; rw [diagonal_conjTranspose, mulVec_diagonal]; exact phase_real _
  have projP : ((U : M ι)ᴴ * outer v * (U : M ι)).IsSymm := by
    have hh := cong_outer (U : M ι)ᴴ v
    rw [conjTranspose_conjTranspose, cv] at hh; rw [hh]
    ext i j; simp [outer, vecMulVec, mul_comm]
  refine ⟨U, fun a ↦ ?_⟩
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; exact diagN.add (projP.smul a)

/-- **A common symmetric basis for a normal matrix and a fixed rank-one orthogonal projection.**

Let $N$ be a complex normal matrix and $P$ a rank-one orthogonal projection. There is a
single unitary $U$, independent of $a$, such that

$$\big(U^*(N+aP)U\big)^\top=U^*(N+aP)U \qquad\text{for every }a\in\mathbb C.$$

Symmetry here uses ordinary transpose, not conjugate transpose. Orthogonality of the
projection means $P^*=P$ in addition to $P^2=P$. No commutation between $N$ and $P$ is
assumed.

Source: S. R. Garcia and W. R. Wogen, *Some new classes of complex symmetric operators*,
Transactions of the American Mathematical Society 362 (2010), 6065–6077,
[DOI](https://doi.org/10.1090/S0002-9947-2010-05068-8), read in
[arXiv:0907.3761v1](https://arxiv.org/pdf/0907.3761v1#page=9), §1, p. 1, Theorem 3,
pp. 6–7, and Corollary 8, p. 9. Corollary 8 states complex symmetry for each perturbation;
the proof of Theorem 3 uses a conjugation independent of the scalar. The single unitary for
all $a$, in matrix form, is derived here. -/
public theorem exists_unitary_forall_scalar (N P : Matrix ι ι ℂ) (hn : IsStarNormal N)
    (hp : P.IsHermitian) (hi : P * P = P) (hr : P.rank = 1) :
    ∃ U : unitaryGroup ι ℂ, ∀ a : ℂ,
      ((U : Matrix ι ι ℂ)ᴴ * (N + a • P) * (U : Matrix ι ι ℂ)).IsSymm := by
  exact pencil N P hn hp hi hr

end Matrix.NormalProjectionPencil
