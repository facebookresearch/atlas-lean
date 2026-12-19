/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! # Strong linearization by block Kronecker pencils

Complete each bidiagonal wing over the polynomial ring itself, and clear the
remaining border by polynomial block operations. Grade, rather than actual degree,
is essential for the reversed statement.
-/

public noncomputable section
namespace Matrix.BlockKronecker
open Matrix Polynomial Finset
open scoped Polynomial Matrix BigOperators

variable {F : Type*} [Field F]

private abbrev B (k d : ℕ) := Fin k × Fin d

private abbrev M (i j : Type) := Matrix i j F[X]

private def pick {i j : Type} [DecidableEq j] (f : i → j) : M (F := F) i j :=
  of fun a b ↦ if f a = b then 1 else 0

private lemma pick_mul {i j l : Type} [Fintype j] [DecidableEq j] (f : i → j) (A : M (F := F) j l) :
    pick f * A = A.submatrix f id := by ext a b; simp [pick, Matrix.mul_apply, ite_mul, eq_comm]

private abbrev left {k d} (i : B k d) : B (k + 1) d := (i.1.castSucc, i.2)

private abbrev right {k d} (i : B k d) : B (k + 1) d := (i.1.succ, i.2)

private def wing (k d) : M (F := F) (B k d) (B (k + 1) d) := (X : F[X]) • pick (F :=
  F) right - pick (F := F) left

private def revWing (k d) : M (F := F) (B k d) (B (k + 1) d) := pick (F := F) right - (X :
  F[X]) • pick (F := F) left

private def weights (k d) : M (F := F) (B (k + 1) d) (Fin d) :=
  of fun i j ↦ if i.2 = j then X ^ (k - i.1.val) else 0

-- The first k columns of the inverse completion; the weights above are its last column.
private def tailCols (k d) : M (F := F) (B (k + 1) d) (B k d) :=
  of fun i j ↦ if i.2 = j.2 ∧ i.1.val ≤ j.1.val then - X ^ (j.1.val - i.1.val) else 0

private def anchor (k d) : M (F := F) (Fin d) (B (k + 1) d) := pick fun i ↦ (Fin.last k, i)

private lemma wing_mul {k d} {j : Type} (A : M (F := F) (B (k + 1) d) j) (i a) :
    (wing (F := F) k d * A) i a = X * A (right i) a - A (left i) a := by
  simp [wing, Matrix.sub_mul, Matrix.smul_mul, pick_mul, smul_eq_mul]

private lemma wing_weights (k d) : wing (F := F) k d * weights (F := F) k d = 0 := by
  apply Matrix.ext; intro i j; rw [wing_mul]; by_cases e : i.2 = j
  · change X * weights (F := F) k d (right i) j - weights (F := F) k d (left i) j = 0
    simp only [weights, of_apply, left, right, e, ite_true, Fin.val_succ, Fin.val_castSucc]
    rw [show k - i.1.val = (k - (i.1.val + 1)) + 1 by have := i.1.isLt; omega, pow_succ']; ring
  · simp [weights, left, right, e]

private lemma wing_tail (k d) : wing (F := F) k d * tailCols (F := F) k d = 1 := by
  apply Matrix.ext; intro i j; rw [wing_mul, Matrix.one_apply]; obtain ⟨a, u⟩ := i
  obtain ⟨b, v⟩ := j
  by_cases e : u = v
  · subst v; simp only [tailCols, of_apply, left, right, Fin.val_succ, Fin.val_castSucc, true_and,
      Prod.mk.injEq, and_true]
    rcases lt_trichotomy a b with lt | eq | gt
    · rw [ite_eq_left (show a.val + 1 ≤ b.val from lt),
        ite_eq_left (show a.val ≤ b.val from lt.le), ite_eq_right lt.ne]
      rw [show b.val - a.val = (b.val - (a.val + 1)) + 1 by omega, pow_succ']; ring
    · subst b; simp
    · simp [show ¬a.val + 1 ≤ b.val by omega, show ¬a.val ≤ b.val by omega, gt.ne']
  · simp [tailCols, left, right, e]

private lemma anchor_weights (k d) : anchor (F := F) k d * weights (F := F) k d = 1 := by
  unfold anchor; rw [pick_mul]; ext i j; simp [weights, Matrix.one_apply]

private lemma anchor_tail (k d) : anchor (F := F) k d * tailCols (F := F) k d = 0 := by
  unfold anchor; rw [pick_mul]; ext i j
  simp [tailCols, show ¬k ≤ j.1.val by have := j.1.isLt; omega]

-- The full column completion and its inverse. Only the product in this order is needed.
private lemma complete {k d} {L : M (F := F) (B k d) (B (k + 1) d)} {E : M (F := F) (Fin d) (B
  (k + 1) d)}
    {J : M (F := F) (B (k + 1) d) (B k d)} {N : M (F := F) (B (k + 1) d) (Fin d)}
    (j : L * J = 1) (n : L * N = 0) (a : E * J = 0) (b : E * N = 1) :
    fromRows L E * fromCols J N = 1 := by rw [fromRows_mul_fromCols, j, n, a, b, fromBlocks_one]

private def flip (k d : ℕ) : B k d ≃ B k d := Equiv.prodCongr Fin.revPerm (Equiv.refl _)

private lemma flip_wing (k d) : revWing (F := F) k d = -(wing (F := F) k d).submatrix (flip k d)
  (flip (k + 1) d) := by
  apply Matrix.ext; intro ⟨i, a⟩ ⟨j, b⟩; change _ = -(wing (F := F) k d (i.rev, a) (j.rev, b))
  change ((if (i.succ, a) = (j, b) then 1 else 0) - X * (if (i.castSucc, a) = (j,
    b) then 1 else 0) : F[X]) =
    -(X * (if (i.rev.succ, a) = (j.rev, b) then 1 else 0) - (if (i.rev.castSucc, a) = (j.rev,
      b) then 1 else 0))
  simp only [Prod.mk.injEq]
  have e₁ : i.rev.succ = j.rev ↔ i.castSucc = j := by
    simp only [Fin.ext_iff, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
  have e₂ : i.rev.castSucc = j.rev ↔ i.succ = j := by
    simp only [Fin.ext_iff, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
  simp only [e₁, e₂]; ring

private def invWeights (k d) : M (F := F) (B (k + 1) d) (Fin d) := (weights (F := F) k d).submatrix
  (flip (k + 1) d) id

private def invTail (k d) : M (F := F) (B (k + 1) d) (B k d) := -(tailCols (F := F) k d).submatrix
  (flip (k + 1) d) (flip k d)

private def invAnchor (k d) : M (F := F) (Fin d) (B (k + 1) d) := (anchor (F :=
  F) k d).submatrix id (flip (k + 1) d)

private lemma inv_wt (k d) : revWing (F := F) k d * invWeights (F := F) k d = 0 := by
  simp [flip_wing, invWeights, Matrix.neg_mul, submatrix_mul_equiv, wing_weights]

private lemma inv_tc (k d) : revWing (F := F) k d * invTail (F := F) k d = 1 := by
  simp [flip_wing, invTail, Matrix.neg_mul, Matrix.mul_neg, submatrix_mul_equiv, wing_tail]

private lemma inv_aw (k d) : invAnchor (F := F) k d * invWeights (F := F) k d = 1 := by
  simp [invAnchor, invWeights, submatrix_mul_equiv, anchor_weights]

private lemma inv_at (k d) : invAnchor (F := F) k d * invTail (F := F) k d = 0 := by
  simp [invAnchor, invTail, Matrix.mul_neg, submatrix_mul_equiv, anchor_tail]

section Reduction
variable {i j i' j' i'' j'' : Type} [Fintype i] [Fintype j] [Fintype i'] [Fintype j']
  [Fintype i''] [Fintype j''] [DecidableEq i] [DecidableEq j] [DecidableEq i'] [DecidableEq j']
  [DecidableEq i''] [DecidableEq j'']

-- Work with natural block indices, possibly labeled differently on the two sides.
-- The two one-sided inverse identities imply unit determinants after reindexing.
private def Red (A : M (F := F) i j) (D : M (F := F) i' j') :=
  ∃ (U : M (F := F) i' i) (V : M (F := F) j j') (U' : M (F := F) i i') (V' : M (F := F) j' j),
    U * U' = 1 ∧ V' * V = 1 ∧ U * A * V = D
omit [Fintype i''] [Fintype j''] [DecidableEq i] [DecidableEq j] in
private lemma chain {A : M (F := F) i j} {B : M (F := F) i' j'} {D : M (F := F) i'' j''}
    (ab : Red A B) (bd : Red B D) : Red A D := by
  obtain ⟨a, b, c, d, ac, db, rfl⟩ := ab; obtain ⟨p, q, r, s, pr, sq, rfl⟩ := bd
  refine ⟨p * a, b * q, c * r, s * d, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc a c, ac, Matrix.one_mul, pr]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc d b, db, Matrix.one_mul, sq]
  · simp [Matrix.mul_assoc]
omit [Fintype i] [Fintype j'] [DecidableEq i] [DecidableEq j'] in
private lemma mul_pickT (f : j' → j) (A : M (F := F) i j) : A * (pick f)ᵀ = A.submatrix id f := by
  apply Matrix.ext; intro a b; simp [pick, Matrix.mul_apply, mul_ite, eq_comm]
omit [Fintype i'] in
private lemma pick_cancel (e : i' ≃ i) : pick (F := F) e * pick (F := F) e.symm = 1 := by
  rw [pick_mul]; apply Matrix.ext; intro a b; simp [pick, Matrix.one_apply]
omit [Fintype i'] [Fintype j'] [DecidableEq i] [DecidableEq j] in
private lemma relabel (A : M (F := F) i j) (e : i' ≃ i) (f : j' ≃ j) : Red A (A.submatrix e f) := by
  classical
  refine ⟨pick e, (pick f)ᵀ, pick e.symm, (pick f.symm)ᵀ, pick_cancel e, ?_, ?_⟩
  · rw [← transpose_mul, pick_cancel, transpose_one]
  · rw [pick_mul, mul_pickT]; rfl

private lemma squareRed {A D : M (F := F) i j} (red : Red A D) :
    ∃ (U : M (F := F) i i) (V : M (F := F) j j), IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = D := by
  obtain ⟨u, v, ui, vi, eu, ev, eq⟩ := red
  refine ⟨u, v, ?_, ?_, eq⟩
  · have eqd : u.det * ui.det = 1 := by rw [← det_mul, eu, det_one]
    exact isUnit_of_mul_isUnit_left (eqd ▸ isUnit_one : IsUnit (u.det * ui.det))
  · have eqd : vi.det * v.det = 1 := by rw [← det_mul, ev, det_one]
    exact isUnit_of_mul_isUnit_right (eqd ▸ isUnit_one : IsUnit (vi.det * v.det))
end Reduction

private abbrev pad {s u v : Type} [DecidableEq s] (Q : M (F := F) u v) :=
  fromBlocks (1 : M (F := F) s s) 0 0 Q

private abbrev dl {s t u v : Type} (A : M (F := F) s t) (D : M (F := F) u v) := fromBlocks A 0 0 D

private def turnRow (s t u : Type) : ((s ⊕ t) ⊕ u) ≃ ((t ⊕ u) ⊕ s) :=
  (Equiv.sumAssoc s t u).trans (Equiv.sumComm _ _)

private def turnCol (s t v : Type) : ((s ⊕ t) ⊕ v) ≃ ((s ⊕ v) ⊕ t) :=
  (Equiv.sumAssoc s t v).trans ((Equiv.sumCongr (Equiv.refl s) (Equiv.sumComm t v)).trans
    (Equiv.sumAssoc s v t).symm)

-- The completed pencil has identity blocks at top right and bottom left.
-- Two shears clear the border before rows and columns are permuted into diagonal order.
private lemma eliminate {s t u v : Type} [Fintype s] [Fintype t] [Fintype u] [Fintype v]
    [DecidableEq s] [DecidableEq t] [DecidableEq u] [DecidableEq v]
    (Z : M (F := F) t s) (H : M (F := F) t v) (G : M (F := F) u s) (Q : M (F := F) u v) :
    Red (fromBlocks (fromBlocks Z H G Q) (fromRows (1 : M (F := F) t t) 0) (fromCols (1 : M (F :=
      F) s s) 0) 0) (pad (s := s⊕t) Q) := by
  let A := fromBlocks (fromBlocks Z H G Q) (fromRows (1 : M (F := F) t t) 0) (fromCols (1 : M (F :=
    F) s s) 0) 0
  let top (Z : M (F := F) t s) (G : M (F := F) u s) : M (F := F) ((t⊕u)⊕s) ((t⊕u)⊕s) :=
    fromBlocks 1 (fromRows Z G) 0 1
  let bot (H : M (F := F) t v) : M (F := F) ((s⊕v)⊕t) ((s⊕v)⊕t) := fromBlocks 1 0 (fromCols 0 H) 1
  let D : M (F := F) ((t⊕u)⊕s) ((s⊕v)⊕t) := fromBlocks (fromBlocks 0 0 0 Q) (fromRows (1 : M (F :=
    F) t t) 0) (fromCols (1 : M (F := F) s s) 0) 0
  have first : Red A D := by
    refine ⟨top (-Z) (-G), bot (-H), top Z G, bot H, ?_, ?_, ?_⟩
    · simp [top, fromBlocks_multiply, ← fromRows_neg, fromBlocks_one]
    · have negc : fromCols (0 : M (F := F) t s) (-H) = -fromCols (0 : M (F := F) t s) H := by
        rw [fromCols_neg, neg_zero]
      simp only [bot, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_one, add_zero, zero_add]; rw [negc, add_neg_cancel, fromBlocks_one]
    · simp only [fromBlocks_multiply, Matrix.one_mul, mul_fromCols, Matrix.mul_one,
        Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_neg, fromRows_mul,
        fromRows_neg, neg_zero, fromBlocks_inj, and_self, and_true, top, A, bot,
        D]; apply Matrix.ext; intro a b; cases a <;> cases b <;> simp
  apply chain first; have e := relabel D (turnRow s t u) (turnCol s t v)
  convert e using 1; apply Matrix.ext; intro a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [turnRow, turnCol, D, pad, submatrix_apply, Matrix.one_apply]

private lemma core {s t x y u v : Type} [Fintype s] [Fintype t] [Fintype x] [Fintype y]
    [Finite u] [Finite v] [DecidableEq s] [DecidableEq t] [DecidableEq u] [DecidableEq v]
    (A : M (F := F) y x) (L : M (F := F) s x) (D : M (F := F) t y) (E : M (F := F) v x) (C : M
      (F := F) u y)
    (J : M (F := F) x s) (N : M (F := F) x v) (I : M (F := F) y t) (Λ : M (F := F) y u)
    (cl : fromRows L E * fromCols J N = 1) (cr : fromRows D C * fromCols I Λ = 1)
    (j : L * J = 1) (n : L * N = 0) (i : D * I = 1) (l : D * Λ = 0) :
    Red (fromBlocks A Dᵀ L 0) (pad (s := s⊕t) (Λᵀ * A * N)) := by
  classical
  let _ := Fintype.ofFinite u; let _ := Fintype.ofFinite v
  let Q := Λᵀ * A * N; let G := Λᵀ * A * J; let Z := Iᵀ * A * J; let H := Iᵀ * A * N
  apply chain (B := fromBlocks (fromBlocks Z H G Q) (fromRows (1 : M (F := F) t t) 0) (fromCols
    (1 : M (F := F) s s) 0) 0) _ (eliminate Z H G Q)
  refine ⟨dl (fromCols I Λ)ᵀ (1 : M (F := F) s s), dl (fromCols J N) (1 : M (F := F) t t),
    dl (fromRows D C)ᵀ 1, dl (fromRows L E) 1, ?_, ?_, ?_⟩
  · simp [dl, fromBlocks_multiply, ← transpose_mul, cr, fromBlocks_one]
  · simp [dl, fromBlocks_multiply, cl, fromBlocks_one]
  · simp [dl, fromBlocks_multiply, transpose_fromCols, fromRows_mul, mul_fromCols, j, n,
      ← transpose_mul, i, l, Z, H, G, Q]

private abbrev size (e n h m : ℕ) := e * n + h * m

private def rowOrder (e n h m : ℕ) : (B (h + 1) m ⊕ B e n) ≃ (Fin (size e n h m) ⊕ Fin m) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    (finSumFinEquiv.trans ((finCongr (by simp [size, Nat.succ_mul]; omega)).trans
      finSumFinEquiv.symm))

private def colOrder (e n h m : ℕ) : (B (e + 1) n ⊕ B h m) ≃ (Fin (size e n h m) ⊕ Fin n) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    (finSumFinEquiv.trans ((finCongr (by simp [size, Nat.succ_mul]; omega)).trans
      finSumFinEquiv.symm))

private abbrev coeffBody (e n h m : ℕ) := Matrix (B (h + 1) m) (B (e + 1) n) F

private def body {e n h m} (A D : coeffBody (F := F) e n h m) : M (F := F) (B (h + 1) m) (B
  (e + 1) n) :=
  of fun i j ↦ C (A i j) + X * C (D i j)

private abbrev raw {e n h m} (A D : coeffBody (F := F) e n h m) :=
  fromBlocks (body A D) (wing (F := F) h m)ᵀ (wing (F := F) e n) 0

private abbrev revRaw {e n h m} (A D : coeffBody (F := F) e n h m) :=
  fromBlocks (body D A) (revWing (F := F) h m)ᵀ (revWing (F := F) e n) 0

/-- **Block Kronecker pencil.** For a body $M_0+XM_1$ with $(\eta+1)m$ rows and
$(\epsilon+1)n$ columns, put $L_\eta^T\otimes I_m$ to its right, $L_\epsilon\otimes I_n$
below, and zero in the remaining block. Row $i$ of $L_k$ has $-1,X$ at positions $i,i+1$.
The natural block rows and columns are flattened in order, then split after
$\epsilon n+\eta m$ positions so that both sides of the reduction have the same index types.

Source: F. M. Dopico, P. W. Lawrence, J. Pérez and P. Van Dooren, *Block Kronecker
linearizations of matrix polynomials and their backward errors*, Numer. Math. 140 (2018),
no. 2, 373–426, DOI: 10.1007/s00211-018-0969-z, read in
[arXiv:1707.04843v1](https://arxiv.org/pdf/1707.04843v1), Example 2.6, (2.3)–(2.4), p. 6,
and Definition 4.1, (4.1), p. 13. -/
@[expose] def pencil (e n h m : ℕ) (A D : Matrix (Fin (h + 1) × Fin m) (Fin (e + 1) × Fin n) F) :
    Matrix (Fin (e * n + h * m) ⊕ Fin m) (Fin (e * n + h * m) ⊕ Fin n) F[X] :=
  let W (k d : ℕ) : Matrix (Fin k × Fin d) (Fin (k + 1) × Fin d) F[X] := of fun i j ↦
    X * (if (i.1.succ, i.2) = j then 1 else 0) - (if (i.1.castSucc, i.2) = j then 1 else 0)
  let p := fromBlocks (of fun i j ↦ C (A i j) + X * C (D i j)) (W h m)ᵀ (W e n) 0
  let shape (a b c d z w : ℕ) (eq : a * b + c * d = z + w) :=
    (Equiv.sumCongr (@finProdFinEquiv a b) (@finProdFinEquiv c d)).trans
      (finSumFinEquiv.trans ((finCongr eq).trans finSumFinEquiv.symm))
  reindex (shape (h + 1) m e n (e * n + h * m) m (by rw [Nat.succ_mul]; omega))
    (shape (e + 1) n h m (e * n + h * m) n (by rw [Nat.succ_mul]; omega)) p

/-- **Matrix polynomial compressed from a Kronecker body.** With
$\Lambda_k=(X^k,\ldots,1)^T$, this is
$(\Lambda_\eta^T\otimes I_m)(M_0+XM_1)(\Lambda_\epsilon\otimes I_n)$.
In zero-based block coordinates $(a,b)$, the constant and linear body coefficients carry
powers $\eta-a+\epsilon-b$ and $\eta-a+\epsilon-b+1$, respectively. Its assigned grade is
$\epsilon+\eta+1$, even when high-degree coefficients vanish.

Source: F. M. Dopico, P. W. Lawrence, J. Pérez and P. Van Dooren, *Block Kronecker
linearizations of matrix polynomials and their backward errors*, Numer. Math. 140 (2018),
no. 2, 373–426, DOI: 10.1007/s00211-018-0969-z, read in
[arXiv:1707.04843v1](https://arxiv.org/pdf/1707.04843v1), Theorem 4.2, (4.2), p. 13. -/
@[expose] def compressed (e n h m : ℕ)
    (A D : Matrix (Fin (h + 1) × Fin m) (Fin (e + 1) × Fin n) F) :
    Matrix (Fin m) (Fin n) F[X] := of fun i j ↦ ∑ b : Fin (e + 1), ∑ a : Fin (h + 1),
      let v := (h - a.val) + (e - b.val)
      C (A (a, i) (b, j)) * X ^ v + C (D (a, i) (b, j)) * X ^ (v + 1)

private def powers (k d : ℕ) (f : Fin (k + 1) → ℕ) : M (F := F) (B (k + 1) d) (Fin d) :=
  of fun i j ↦ if i.2 = j then X ^ f i.1 else 0

private lemma compress_mul {e n h m} (f : Fin (h + 1) → ℕ) (g : Fin (e + 1) → ℕ)
    (A D : coeffBody (F := F) e n h m) (i j) :
    ((powers (F := F) h m f)ᵀ * body A D * powers (F := F) e n g) i j = ∑ b : Fin (e + 1),
      ∑ a : Fin (h + 1),
      (C (A (a, i) (b, j)) * X ^ (f a + g b) + C (D (a, i) (b, j)) * X ^ ((f a + g b) + 1)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, powers, of_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, body]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true, Finset.sum_mul]
  apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _; rw [pow_add, pow_succ]; ring

private lemma compression {e n h m} (A D : coeffBody (F := F) e n h m) :
    (weights h m)ᵀ * body A D * weights e n = compressed e n h m A D := by
  apply Matrix.ext; intro i j; exact compress_mul (fun a ↦ h - a.val) (fun b ↦ e - b.val) A D i j

private lemma revPower (k d) : invWeights (F := F) k d = powers k d (fun a ↦ a.val) := by
  apply Matrix.ext; intro ⟨a, i⟩ j; change (if i = j then X ^ (k - a.rev.val) else 0 : F[X]) = _
  have exp : k - a.rev.val = a.val := by rw [Fin.val_rev]; have := a.isLt; omega
  rw [exp]; rfl

private def refAdd (k : ℕ) : F[X] →+ F[X] where
  toFun := reflect k
  map_zero' := reflect_zero
  map_add' a b := reflect_add a b k

-- Reflect the two monomials from each body block using the assigned grade, even when
-- the leading coefficient of the compressed polynomial is zero.
private lemma revCompression {e n h m} (A D : coeffBody (F := F) e n h m) :
    (invWeights h m)ᵀ * body D A * invWeights e n = (compressed e n h m A D).map (reflect
      (e + h + 1)) := by
  rw [revPower, revPower]; apply Matrix.ext; intro i j; rw [compress_mul]
  change _ = refAdd (e + h + 1) (∑ b : Fin (e + 1), ∑ a : Fin (h + 1),
    (C (A (a, i) (b, j)) * X ^ ((h - a.val) + (e - b.val)) +
      C (D (a, i) (b, j)) * X ^ (((h - a.val) + (e - b.val)) + 1)))
  simp only [map_sum, map_add]; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _
  let v := (h - a.val) + (e - b.val)
  have ha := a.isLt; have hb := b.isLt
  have e₁ : revAt (e + h + 1) v = a.val + b.val + 1 := by
    rw [revAt_le (by dsimp [v]; omega)]; dsimp [v]; omega
  have e₂ : revAt (e + h + 1) (v + 1) = a.val + b.val := by
    rw [revAt_le (by dsimp [v]; omega)]; dsimp [v]; omega
  simp only [refAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, reflect_C_mul_X_pow]
  rw [e₁, e₂, add_comm]

private lemma rev_body {e n h m} (A D : coeffBody (F := F) e n h m) :
    (body A D).map (reflect 1) = body D A := by
  apply Matrix.ext; intro i j; change reflect 1 (C _ + X * C _) = _
  rw [reflect_add, mul_comm X, reflect_C_mul, reflect_one_X, reflect_C]
  change _ = C (D i j) + X * C (A i j); ring

private lemma rev_wing (k d) : (wing (F := F) k d).map (reflect 1) = revWing k d := by
  apply Matrix.ext; intro i j
  change reflect 1 ((X : F[X]) * (if right i = j then 1 else 0) -
    (if left i = j then (1 : F[X]) else 0)) =
    (if right i = j then (1 : F[X]) else 0) - X * (if left i = j then 1 else 0)
  split_ifs <;> simp [reflect_sub]

private lemma rev_raw {e n h m} (A D : coeffBody (F := F) e n h m) :
    (raw A D).map (reflect 1) = revRaw A D := by
  apply Matrix.ext; intro i j; cases i with
  | inl a => cases j with
             | inl b => exact congrFun (congrFun (rev_body A D) a) b
             | inr b => exact congrFun (congrFun (rev_wing (F := F) h m) b) a
  | inr a => cases j with
             | inl b => exact congrFun (congrFun (rev_wing (F := F) e n) a) b
             | inr b => exact reflect_zero

private lemma normal {e n h m} (A : M (F := F) (B (h + 1) m ⊕ B e n) (B (e + 1) n ⊕ B h m))
    (Q : M (F := F) (Fin m) (Fin n)) (red : Red A (pad (s := B e n ⊕ B h m) Q)) :
    Red (A.reindex (rowOrder e n h m) (colOrder e n h m)) (pad (s := Fin (size e n h m)) Q) := by
  let row := rowOrder e n h m; let col := colOrder e n h m
  have pre := relabel (A.reindex row col) row col
  have same : (A.reindex row col).submatrix row col = A := by ext i j; simp [reindex_apply]
  rw [same] at pre; apply chain (chain pre red)
  let f : B e n ⊕ B h m ≃ Fin (size e n h m) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  have post := relabel (pad (s := B e n ⊕ B h m) Q) (Equiv.sumCongr f.symm (Equiv.refl _))
    (Equiv.sumCongr f.symm (Equiv.refl _))
  convert post using 1; apply Matrix.ext; intro i j
  cases i <;> cases j <;> simp [pad, submatrix_apply, Matrix.one_apply]

/-- **Unimodular equivalence over the polynomial ring.** Two equally shaped matrices over
$F[X]$, for a field $F$, are equivalent if multiplication on the left and right by square
matrices over $F[X]$ with unit determinants takes one to the other.

Source: F. M. Dopico, P. W. Lawrence, J. Pérez and P. Van Dooren, *Block Kronecker
linearizations of matrix polynomials and their backward errors*, Numer. Math. 140 (2018),
no. 2, 373–426, DOI: 10.1007/s00211-018-0969-z, read in
[arXiv:1707.04843v1](https://arxiv.org/pdf/1707.04843v1), Definition 2.12, (2.6), p. 8. -/
@[expose] def UnimodularlyEquivalent {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    [DecidableEq j] (A D : Matrix i j F[X]) : Prop := ∃ (U : Matrix i i F[X]) (V : Matrix j j F[X]),
      IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = D

/-- **Strong linearization by a block Kronecker pencil.** For any constant body coefficients
$M_0,M_1$ over a field (the arguments `A` and `D`, with `e` $=\epsilon$ and `h` $=\eta$), put $K$
equal to the block Kronecker pencil and $Q$ equal to its compressed polynomial. With
$s=\epsilon n+\eta m$ and $d=\epsilon+\eta+1$, every entry of $Q$ has degree at most $d$, and
polynomial unimodular multipliers reduce $K$ to $I_s\oplus Q$ and reduce the grade-one reversal
of $K$ to $I_s\oplus\operatorname{rev}_d Q$. The reversals act entrywise at the specified
grades, not at the actual degrees. No nonsingularity or squareness of $Q$ is required.

Source: F. M. Dopico, P. W. Lawrence, J. Pérez and P. Van Dooren, *Block Kronecker
linearizations of matrix polynomials and their backward errors*, Numer. Math. 140 (2018),
no. 2, 373–426, DOI: 10.1007/s00211-018-0969-z, read in
[arXiv:1707.04843v1](https://arxiv.org/pdf/1707.04843v1), strong-linearization assertion
of Theorem 4.2 and Remark 4.3, (4.1)–(4.3), p. 13. The completion and block elimination
follow Example 2.11, (2.5), p. 8, and Lemma 2.13, p. 9. Remark 3.5, p. 12, discusses empty
wings; the empty row or column dimensions of $Q$ are also proved here. -/
theorem strong_linearization (e n h m : ℕ)
    (A D : Matrix (Fin (h + 1) × Fin m) (Fin (e + 1) × Fin n) F) :
    let K := pencil e n h m A D
    let Q := compressed e n h m A D
    let idBlock : Matrix (Fin (e * n + h * m)) (Fin (e * n + h * m)) F[X] := 1
    UnimodularlyEquivalent K (fromBlocks idBlock 0 0 Q) ∧
      UnimodularlyEquivalent (K.map (reflect 1))
        (fromBlocks idBlock 0 0 (Q.map (reflect (e + h + 1)))) ∧
      ∀ i j, (Q i j).natDegree ≤ e + h + 1 := by
  have iso := core (body A D) (wing e n) (wing h m) (anchor e n) (anchor h m) (tailCols e n)
    (weights e n) (tailCols h m) (weights h m)
    (complete (wing_tail e n) (wing_weights e n) (anchor_tail e n) (anchor_weights e n))
    (complete (wing_tail h m) (wing_weights h m) (anchor_tail h m) (anchor_weights h m))
    (wing_tail e n) (wing_weights e n) (wing_tail h m) (wing_weights h m)
  rw [compression] at iso
  have riso := core (body D A) (revWing e n) (revWing h m) (invAnchor e n) (invAnchor h m)
    (invTail e n) (invWeights e n) (invTail h m) (invWeights h m)
    (complete (inv_tc e n) (inv_wt e n) (inv_at e n) (inv_aw e n))
    (complete (inv_tc h m) (inv_wt h m) (inv_at h m) (inv_aw h m))
    (inv_tc e n) (inv_wt e n) (inv_tc h m) (inv_wt h m)
  rw [revCompression] at riso
  refine ⟨squareRed (normal _ _ iso), ?_, ?_⟩
  · change UnimodularlyEquivalent (((raw A D).map (reflect 1)).reindex (rowOrder e n h m)
      (colOrder e n h m)) _
    rw [rev_raw]; exact squareRed (normal _ _ riso)
  · intro i j; unfold compressed; simp only [of_apply]
    apply natDegree_sum_le_of_forall_le; intro b _
    apply natDegree_sum_le_of_forall_le; intro a _
    apply (natDegree_add_le _ _).trans; apply max_le
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

end Matrix.BlockKronecker
