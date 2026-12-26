/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.LinearAlgebra.Trace

/-!
# Minimal dimension of a finite Naimark dilation

Only the nonzero spectral directions of each positive effect are needed. Stacking the
corresponding rectangular Gram factors realizes all effects on a single dilation space.
-/

open Finset
open scoped ComplexOrder

namespace Matrix.Naimark

variable {m n N : ℕ}

/-- **Projective dilation in a prescribed dimension.**

A family admits dimension $N$ if there is an isometry from the input space into $\mathbb C^N$
and a family of mutually orthogonal self-adjoint projections there which sum to the identity.
Compressing each projection along the same isometry gives the corresponding input effect.

Source: J. E. McCarthy and O. M. Shalit, *Unitary N-dilations for tuples of commuting
matrices*, Proceedings of the American Mathematical Society 141 (2013), no. 2, 563–571,
[DOI](https://doi.org/10.1090/S0002-9939-2012-11714-9), read in
[arXiv:1105.2020v1](https://arxiv.org/pdf/1105.2020v1#page=8), (2.5), p. 8. The authors
invoke Naimark's theorem via V. I. Paulsen [15, Theorem 4.6] (as attributed, not read). -/
@[expose] public def AdmitsDimension (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  ∃ (V : Matrix (Fin N) (Fin n) ℂ) (P : Fin m → Matrix (Fin N) (Fin N) ℂ),
    Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (P i)) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∑ i, P i) = 1 ∧ ∀ i, Vᴴ * P i * V = A i

private abbrev Mat (r c : ℕ) := Matrix (Fin r) (Fin c) ℂ

private lemma trace_rank (P : Mat N N) (h : IsIdempotentElem P) : P.trace = (P.rank : ℂ) := by
  have idem : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin; rw [← mulVecLin_mul, h.eq]
  rw [← P.trace_toLin'_eq, Matrix.toLin'_apply', ← Matrix.finrank_range_mulVecLin]
  exact (LinearMap.IsIdempotentElem.isProj_range _ idem).trace

private lemma lower (A : Fin m → Mat n n) (h : AdmitsDimension A N) : ∑ i, (A i).rank ≤ N := by
  obtain ⟨V, P, _, hp, _, total, eq⟩ := h
  have tr := congrArg Matrix.trace total
  simp only [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at tr
  simp_rw [trace_rank _ (hp _).isIdempotentElem] at tr
  have size : (∑ i, (P i).rank) = N := by exact_mod_cast tr
  rw [← size]; apply sum_le_sum; intro i _; rw [← eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma compact_gram (A : Mat n n) (ha : A.PosSemidef) : ∃ F : Mat A.rank n, Fᴴ * F = A := by
  classical
  let d := ha.1.eigenvalues; let U := ha.1.eigenvectorUnitary
  let I := {j // d j ≠ 0}
  -- Retain just the nonzero rows of the square root in an eigenbasis.
  let T : Matrix I (Fin n) ℂ := of fun j i ↦ if j.val = i then (√(d i) : ℂ) else 0
  have e : Tᴴ * T = diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j; rw [Matrix.mul_apply]; by_cases h : d i = 0
    · have no (v : I) : v.val ≠ i := fun eq ↦ v.2 (eq ▸ h)
      simp [T, conjTranspose_apply, no, diagonal_apply, h]
    · rw [sum_eq_single (⟨i, h⟩ : I)]
      · by_cases ij : i = j
        · subst j
          have sq : ((√(d i) : ℝ) : ℂ) ^ 2 = (d i : ℂ) := by
            exact_mod_cast Real.sq_sqrt (ha.eigenvalues_nonneg i)
          simpa [T, conjTranspose_apply, ← pow_two] using sq
        · simp [T, conjTranspose_apply, ij]
      · intro v _ ne; have vne : v.val ≠ i := fun eq ↦ ne (Subtype.ext eq)
        simp [T, conjTranspose_apply, vne]
      · simp
  let G := T * U.valᴴ
  have gg : Gᴴ * G = A := by
    change (T * U.valᴴ)ᴴ * (T * U.valᴴ) = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T,
      e, ← Matrix.mul_assoc]; exact ha.1.spectral_theorem.symm
  let q : Fin A.rank ≃ I := (Fintype.equivFinOfCardEq ha.1.rank_eq_card_non_zero_eigs.symm).symm
  refine ⟨G.submatrix q id, Eq.trans ?_ gg⟩; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  exact q.sum_comp (fun b : I ↦ star (G b i) * G b j)

private lemma upper (A : Fin m → Mat n n) (ha : ∀ i, (A i).PosSemidef) (hs : ∑ i, A i = 1) :
    AdmitsDimension A (∑ i, (A i).rank) := by
  classical
  choose F hF using fun i ↦ compact_gram _ (ha i)
  let S := Σ i : Fin m, Fin (A i).rank
  let N := ∑ i, (A i).rank
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq (by simp [S, N])).symm
  let V : Mat N n := of fun a j ↦ F (e a).1 (e a).2 j
  let P := fun i : Fin m ↦ diagonal (fun a : Fin N ↦ if (e a).1 = i then (1 : ℂ) else 0)
  have total : (∑ i, P i) = 1 := by
    ext a b; rw [Matrix.sum_apply]; by_cases eq : a = b
    · subst b; simp [P]
    · simp [P, eq]
  have comp (i) : Vᴴ * P i * V = A i := by
    rw [← hF i]; ext x y; rw [Matrix.mul_apply, Matrix.mul_apply]
    let f := fun a : S ↦ (star (F a.1 a.2 x) * (if a.1 = i then 1 else 0)) * F a.1 a.2 y
    change _ = ∑ b, star (F i b x) * F i b y
    calc _ = ∑ a, f (e a) := by
               apply sum_congr rfl; intro b _; dsimp only [P]; rw [mul_diagonal]; rfl
         _ = ∑ a, f a := e.sum_comp _
         _ = _ := by
           rw [Fintype.sum_sigma, sum_eq_single i]
           · simp [f]
           · intro j _ ne; simp [f, ne]
           · simp
  refine ⟨V, P, ?_, ?_, ?_, total, comp⟩
  · rw [← hs]; simp_rw [← comp]; rw [← Matrix.sum_mul, ← Matrix.mul_sum, total, Matrix.mul_one]
  · intro i; constructor
    · change P i * P i = P i; dsimp [P]; rw [diagonal_mul_diagonal]; apply congrArg diagonal
      funext a; split_ifs <;> simp
    · change (P i)ᴴ = P i; dsimp [P]; rw [diagonal_conjTranspose]; apply congrArg diagonal
      funext a; change star (if _ then (1 : ℂ) else 0) = _; split_ifs <;> simp
  · intro i j ne; dsimp [P]; rw [diagonal_mul_diagonal, ← diagonal_zero]; apply congrArg diagonal
    funext a; by_cases h : (e a).1 = i <;> simp_all

/-- **The least projective dilation dimension of a finite complex POVM is the sum of its ranks.**

Let $A_1,\ldots,A_m$ be positive semidefinite matrices with $\sum_i A_i=I$. A dilation in
$\mathbb C^N$ consists of an isometry $V$ and mutually orthogonal projections $P_i$ summing
to the identity with $A_i=V^*P_iV$. Its least possible dimension, including attainment, is

$$N_{\min}=\sum_i\operatorname{rank}(A_i).$$

A zero effect costs no dimension: its projection in the construction is zero.

Source: J. E. McCarthy and O. M. Shalit, *Unitary N-dilations for tuples of commuting
matrices*, Proceedings of the American Mathematical Society 141 (2013), no. 2, 563–571,
[DOI](https://doi.org/10.1090/S0002-9939-2012-11714-9), read in
[arXiv:1105.2020v1](https://arxiv.org/pdf/1105.2020v1#page=8), (2.5), p. 8. They use a
finite Naimark dilation and give the upper bound $mn$, citing V. I. Paulsen [15, Theorem
4.6] for Naimark's theorem (as attributed, not read). The exact rank sum and proof of
minimality here sharpen that bound. -/
public theorem isLeast_dilation_dimension (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i, (A i).PosSemidef) (hs : ∑ i, A i = 1) :
    IsLeast {N : ℕ | AdmitsDimension A N} (∑ i, (A i).rank) :=
  ⟨upper A ha hs, fun _ h ↦ lower A h⟩

end Matrix.Naimark
