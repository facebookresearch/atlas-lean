/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Greville's reverse-order law for real Moore–Penrose inverses

The two range inclusions express invariance under symmetric Gram matrices. To turn them into
Penrose equations for the product, separate commutation of the middle support projections from
symmetry of the two outer products. All spaces and all four Penrose identities are over ℝ.
-/

public section

open LinearMap

namespace Matrix
namespace Greville

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

private lemma transp {A : Matrix m n ℝ} {U : Matrix n m ℝ} (h : IsMoorePenroseInverse A U) :
    IsMoorePenroseInverse Aᵀ Uᵀ := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [transpose_mul, Matrix.mul_assoc] using congrArg transpose a
  · simpa only [transpose_mul, Matrix.mul_assoc] using congrArg transpose b
  · rw [← transpose_mul, transpose_transpose, d]
  · rw [← transpose_mul, transpose_transpose, c]

-- G preserves im B exactly when it commutes with the orthogonal projection onto im B.
private lemma invariant {B : Matrix n k ℝ} {V : Matrix k n ℝ} (h : IsMoorePenroseInverse B V)
    {G : Matrix n n ℝ} (hg : G.IsSymm) :
    range (G * B).mulVecLin ≤ range B.mulVecLin ↔ G * (B * V) = B * V * G := by
  let Q := B * V
  have qb : Q * B = B := h.1
  have hq : Q.IsSymm := h.2.2.1
  constructor
  · intro le
    have fix : Q * (G * B) = G * B := by
      apply Matrix.mulVec_injective; funext x
      obtain ⟨v, hv⟩ := le (mem_range_self (G * B).mulVecLin x)
      change B *ᵥ v = (G * B) *ᵥ x at hv
      rw [← mulVec_mulVec, ← hv, mulVec_mulVec, qb]
    have eq : Q * G * Q = G * Q := by
      simpa only [Q, Matrix.mul_assoc] using congrArg (· * V) fix
    have t := congrArg transpose eq
    simp only [transpose_mul, hg.eq, hq.eq, ← Matrix.mul_assoc] at t
    exact eq.symm.trans t
  · intro comm
    have eq : G * B = B * (V * G * B) := by
      calc
        G * B = G * (Q * B) := by rw [qb]
        _ = B * (V * G * B) := by rw [← Matrix.mul_assoc, comm]; simp only [Matrix.mul_assoc]
    rw [eq, mulVecLin_mul]; exact range_comp_le_range ..

-- A product of two orthogonal projections is idempotent only when they commute.
private lemma support_comm {P Q : Matrix n n ℝ} (hp : P.IsSymm) (hq : Q.IsSymm)
    (pp : P * P = P) (qq : Q * Q = Q) (h : P * Q * P * Q = P * Q) : P * Q = Q * P := by
  classical
  let N := 1 - Q
  have hn : N.IsSymm := by change (1 - Q)ᵀ = 1 - Q; rw [transpose_sub, transpose_one, hq.eq]
  have nn : N * N = N := by dsimp only [N]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, qq, sub_self, sub_zero]
  have hz : P * N * P * Q = 0 := by
    dsimp only [N]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, pp, h, sub_self]
  let Z := N * P * Q
  have z : Z = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    calc
      Zᴴ * Z = Q * (P * (N * N) * P * Q) := by
        simp only [Z, conjTranspose_eq_transpose_of_trivial, transpose_mul, hn.eq, hp.eq, hq.eq,
          Matrix.mul_assoc]
      _ = 0 := by rw [nn, hz, Matrix.mul_zero]
  change (1 - Q) * P * Q = 0 at z
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at z
  have zt := congrArg transpose z
  simp only [transpose_mul, hp.eq, hq.eq, ← Matrix.mul_assoc] at zt
  exact z.trans zt.symm

-- Reduce commutation of AᵀA with Q to support commutation and one outer symmetry.
private lemma gram_comm {A : Matrix m n ℝ} {U : Matrix n m ℝ} (h : IsMoorePenroseInverse A U)
    {Q : Matrix n n ℝ} (hq : Q.IsSymm) :
    (Aᵀ * A) * Q = Q * (Aᵀ * A) ↔ (U * A) * Q = Q * (U * A) ∧ (A * Q * U).IsSymm := by
  let P := U * A
  let G := Aᵀ * A
  have hp : P.IsSymm := h.2.2.2
  have hg : G.IsSymm := by simp [IsSymm, G, transpose_mul]
  have ap : A * P = A := by change A * (U * A) = A; rw [← Matrix.mul_assoc, h.1]
  have ga : Uᵀ * G = A := by
    calc
      _ = (A * U)ᵀ * A := by simp only [G, transpose_mul, Matrix.mul_assoc]
      _ = A := by rw [h.2.2.1, h.1]
  have gp : G * P = G := by change (Aᵀ * A) * P = Aᵀ * A; rw [Matrix.mul_assoc, ap]
  constructor
  · intro eq
    change G * Q = Q * G at eq
    have hz : G * (Q * P - Q) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, eq, Matrix.mul_assoc, gp, sub_self]
    have zero : A * (Q * P - Q) = 0 := by
      apply (conjTranspose_mul_self_mul_eq_zero A _).mp
      simpa only [conjTranspose_eq_transpose_of_trivial] using hz
    have eq' := congrArg (U * ·) zero
    change U * (A * (Q * P - Q)) = U * 0 at eq'
    rw [← Matrix.mul_assoc, Matrix.mul_zero] at eq'
    change P * (Q * P - Q) = 0 at eq'
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, sub_eq_zero] at eq'
    have t := congrArg transpose eq'
    simp only [transpose_mul, hp.eq, hq.eq, ← Matrix.mul_assoc] at t
    refine ⟨eq'.symm.trans t, ?_⟩
    have mid : (G * Q).IsSymm := by rw [IsSymm, transpose_mul, hq.eq, hg.eq, ← eq]
    have e : A * Q * U = Uᵀ * (G * Q) * U := by rw [← Matrix.mul_assoc, ga]
    rw [e, IsSymm, transpose_mul, transpose_mul, transpose_transpose, mid.eq]
    simp only [Matrix.mul_assoc]
  · rintro ⟨comm, sym⟩
    change P * Q = Q * P at comm
    have e : Aᵀ * (A * Q * U) * A = G * Q := by
      calc
        _ = G * (Q * P) := by simp only [G, P, Matrix.mul_assoc]
        _ = G * Q := by rw [← comm, ← Matrix.mul_assoc, gp]
    have hh : (G * Q).IsSymm := by
      rw [← e, IsSymm, transpose_mul, transpose_mul, transpose_transpose, sym.eq]
      simp only [Matrix.mul_assoc]
    exact hh.eq.symm.trans (by rw [transpose_mul, hq.eq, hg.eq])

-- The four identities of the product reduce to one commutation and two symmetries.
private lemma reverse {A : Matrix m n ℝ} {B : Matrix n k ℝ} {U : Matrix n m ℝ} {V : Matrix k n ℝ}
    (a : IsMoorePenroseInverse A U) (b : IsMoorePenroseInverse B V) :
    IsMoorePenroseInverse (A * B) (V * U) ↔
      (U * A) * (B * V) = (B * V) * (U * A) ∧ (A * (B * V) * U).IsSymm ∧
        (V * (U * A) * B).IsSymm := by
  let P := U * A
  let Q := B * V
  have hp : P.IsSymm := a.2.2.2
  have hq : Q.IsSymm := b.2.2.1
  have pp : P * P = P := by change (U * A) * (U * A) = _; rw [← Matrix.mul_assoc, a.2.1]
  have qq : Q * Q = Q := by change (B * V) * (B * V) = _; rw [← Matrix.mul_assoc, b.1]
  have ap : A * P = A := by change A * (U * A) = A; rw [← Matrix.mul_assoc, a.1]
  have vq : V * Q = V := by change V * (B * V) = V; rw [← Matrix.mul_assoc, b.2.1]
  have qb : Q * B = B := b.1
  have pu : P * U = U := a.2.1
  have left : (A * B) * (V * U) = A * Q * U := by simp only [Q, Matrix.mul_assoc]
  have right : (V * U) * (A * B) = V * P * B := by simp only [P, Matrix.mul_assoc]
  constructor
  · intro c
    have c₁ := congrArg (fun Z ↦ U * Z * V) c.1
    have cut : P * Q * P * Q = P * Q := by simpa only [P, Q, Matrix.mul_assoc] using c₁
    exact ⟨support_comm hp hq pp qq cut, left ▸ c.2.2.1, right ▸ c.2.2.2⟩
  · rintro ⟨comm, s, t⟩
    change P * Q = Q * P at comm
    refine ⟨?_, ?_, left ▸ s.eq, right ▸ t.eq⟩
    · calc
        _ = A * (Q * P) * B := by simp only [P, Q, Matrix.mul_assoc]
        _ = A * B := by rw [← comm, ← Matrix.mul_assoc, ap, Matrix.mul_assoc, qb]
    · calc
        _ = V * (P * Q) * U := by simp only [P, Q, Matrix.mul_assoc]
        _ = V * U := by rw [comm, ← Matrix.mul_assoc, vq, Matrix.mul_assoc, pu]

end Greville

/-- **Greville's reverse-order criterion for the Moore–Penrose inverse.**
For real rectangular matrices $A,B$ of compatible sizes, $(AB)^\dagger=B^\dagger A^\dagger$
if and only if the range of $A^TAB$ is contained in the range of $B$ and the range of
$BB^TA^T$ is contained in the range of $A^T$. No rank or invertibility hypotheses are needed.

Source: M. P. Karpowicz and G. Strang, *Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions*, arXiv:2602.00386v1, equation (2), p. 5 and (42), p. 24
(https://arxiv.org/pdf/2602.00386v1), where the two range inclusions are attributed to Greville. -/
theorem moorePenrose_mul_eq_reverse_iff {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).moorePenrose = B.moorePenrose * A.moorePenrose ↔
      range (Aᵀ * A * B).mulVecLin ≤ range B.mulVecLin ∧
        range (B * Bᵀ * Aᵀ).mulVecLin ≤ range Aᵀ.mulVecLin := by
  let U := A.moorePenrose
  let V := B.moorePenrose
  let P := U * A
  let Q := B * V
  have a := isMoorePenroseInverse_moorePenrose A
  have b := isMoorePenroseInverse_moorePenrose B
  have hP : P.IsSymm := a.2.2.2
  have hQ : Q.IsSymm := b.2.2.1
  have h₁ := (Greville.invariant b (G := Aᵀ * A) (by simp [IsSymm, transpose_mul])).trans
    (Greville.gram_comm a hQ)
  have at' := Greville.transp a
  have bt := Greville.transp b
  have tP : Aᵀ * Uᵀ = P := by rw [← transpose_mul, hP.eq]
  have tQ : Vᵀ * Bᵀ = Q := by rw [← transpose_mul, hQ.eq]
  have second := (Greville.invariant at' (G := B * Bᵀ) (by simp [IsSymm, transpose_mul])).trans
    (by simpa only [transpose_transpose] using Greville.gram_comm bt (Q := Aᵀ * Uᵀ) at'.2.2.1)
  rw [tP, tQ] at second
  have symm₂ : (Bᵀ * P * Vᵀ).IsSymm ↔ (V * P * B).IsSymm := by
    have e : Bᵀ * P * Vᵀ = (V * P * B)ᵀ := by
      rw [transpose_mul, transpose_mul, hP.eq]; simp only [Matrix.mul_assoc]
    rw [e]; simp [IsSymm, eq_comm]
  rw [symm₂] at second
  have main := Greville.reverse a b
  constructor
  · intro eq
    have pen : IsMoorePenroseInverse (A * B) (V * U) := eq ▸ isMoorePenroseInverse_moorePenrose _
    obtain ⟨c, s, t⟩ := main.mp pen
    exact ⟨h₁.mpr ⟨c, s⟩, second.mpr ⟨c.symm, t⟩⟩
  · rintro ⟨e₁, e₂⟩
    obtain ⟨c, s⟩ := h₁.mp e₁
    obtain ⟨_, t⟩ := second.mp e₂
    exact (main.mpr ⟨c, s, t⟩).eq_moorePenrose.symm

end Matrix
