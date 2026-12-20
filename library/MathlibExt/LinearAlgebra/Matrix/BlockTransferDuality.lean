/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.Composition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Determinant duality for cyclic block tridiagonal matrices

The site recurrence can be read either as an equation on all physical sites or as
one lap of a first-order system on pairs. We compare the determinants by eliminating
the same first-order system twice, so the equality retains algebraic multiplicities.
-/

public noncomputable section
namespace Matrix.BlockTransfer
open Matrix Finset
open scoped Matrix BigOperators Kronecker

private abbrev Sq (v : Type) := Matrix v v ℂ

private abbrev Flat {n : ℕ} {v : Type} (D : Matrix (Fin n) (Fin n) (Sq v)) :=
  Matrix.comp _ _ _ _ ℂ D

private def split (n : ℕ) (v : Type) : (v ⊕ (Fin n × v)) ≃ Fin (n + 1) × v where
  toFun := Sum.elim (fun a ↦ (0, a)) (fun p ↦ (p.1.succ, p.2))
  invFun p := Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
  left_inv := by rintro (a | ⟨i, a⟩) <;> simp
  right_inv := by rintro ⟨i, a⟩; refine Fin.cases ?_ ?_ i <;> simp

private abbrev corner {v : Type} {n} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) (Sq v)) :=
  D.submatrix Fin.succ Fin.succ

private lemma blockSplit {v : Type} [Fintype v] [DecidableEq v] {n} (D : Matrix (Fin (n + 1)) (Fin
  (n + 1)) (Sq v)) :
    (Flat D).det = (fromBlocks (D 0 0) (of fun a (p : Fin n × v) ↦ D 0 p.1.succ a p.2)
      (of fun (p : Fin n × v) a ↦ D p.1.succ 0 p.2 a) (Flat (corner D))).det := by
  rw [← det_submatrix_equiv_self (split n v) (Flat D)]; congr 1; apply Matrix.ext; intro i j
  rcases i with i | ⟨i, a⟩ <;> rcases j with j|⟨j, b⟩ <;> rfl

private lemma detLower {v : Type} [Fintype v] [DecidableEq v] {n} (D : Matrix (Fin n) (Fin n)
  (Sq v))
    (low : ∀ i j, i < j → D i j = 0) : (Flat D).det = ∏ i, (D i i).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [blockSplit, Fin.prod_univ_succ]
    have z : (of fun a (p : Fin n × v) ↦ D 0 p.1.succ a p.2) = 0 := by
      apply Matrix.ext; intro a p; change D 0 p.1.succ a p.2 = 0; rw [low _ _ (Fin.succ_pos _)]; rfl
    rw [z, det_fromBlocks_zero₁₂, ih (corner D) (fun i j h ↦ low _ _
      (Fin.succ_lt_succ_iff.mpr h))]; rfl

private lemma detPivot {v : Type} [Fintype v] [DecidableEq v] {n} (D : Matrix (Fin (n + 1)) (Fin
  (n + 1)) (Sq v))
    (col : ∀ i : Fin n, D i.succ 0 = 0) (low : ∀ i j : Fin n, i < j → D i.succ j.succ = 0)
    (diag : ∀ i : Fin n, D i.succ i.succ = 1) : (Flat D).det = (D 0 0).det := by
  rw [blockSplit]; have z : (of fun (p : Fin n × v) a ↦ D p.1.succ 0 p.2 a) = 0 := by
    apply Matrix.ext; intro p a; change D p.1.succ 0 p.2 a = 0; rw [col]; rfl
  rw [z, det_fromBlocks_zero₂₁, detLower (corner D) low]; simp [corner, diag]

private def lag {v : Type} {n} (a : ℂ) (t : Fin (n + 1) → Sq v) : Matrix (Fin (n + 1)) (Fin
  (n + 1)) (Sq v) :=
  of fun i j ↦ Fin.cases (if j = Fin.last n then a • t (Fin.last n) else 0)
    (fun k ↦ if j = k.castSucc then t k.castSucc else 0) i

private lemma lag0 {v : Type} {n} (a : ℂ) (t : Fin (n + 1) → Sq v) (j) : lag a t 0 j = (if j =
  Fin.last n then a • t (Fin.last n) else 0) := rfl

private lemma lagS {v : Type} {n} (a : ℂ) (t : Fin (n + 1) → Sq v) (i : Fin n) (j) :
  lag a t i.succ j = (if j = i.castSucc then t i.castSucc else 0) := by simp [lag]

private def run {v : Type} [Fintype v] [DecidableEq v] {N} (t : Fin N → Sq v) : ℕ → Sq v
  | 0 => 1
  | j + 1 => if h : j < N then t ⟨j, h⟩ * run t j else run t j

private lemma runFull {v : Type} [Fintype v] [DecidableEq v] {N} (t : Fin N → Sq v) (j : ℕ) (hj :
  j ≤ N) :
    run t j = (List.ofFn (fun i : Fin j ↦ t (i.castLE hj))).reverse.prod := by
  induction j with
  | zero => simp [run]
  | succ j ih => rw [run, dite_eq_left (show j < N from hj), List.ofFn_succ',
    List.concat_eq_append, List.reverse_append,
    List.prod_append]; simp [ih (j.le_succ.trans hj)]; rfl

-- This unit lower triangular change of columns propagates the first state through
-- the interior sites. Only the corner equation survives in its first column.
private def W {v : Type} [Fintype v] [DecidableEq v] {n} (t : Fin (n + 1) → Sq v) : Matrix (Fin
  (n + 1)) (Fin (n + 1)) (Sq v) :=
  of fun i j ↦ if j = 0 then run t i.val else (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Sq v)) i j

private lemma detLag {v : Type} [Fintype v] [DecidableEq v] {n} (a : ℂ) (t : Fin (n + 1) → Sq v) :
    (Flat (1 - lag a t)).det = ((1 : Sq v) - a • (List.ofFn t).reverse.prod).det := by
  let P := W t; let D := (1 - lag a t) * P
  have p0 (i : Fin (n + 1)) : P i 0 = run t i.val := by simp [P, W]
  have ps (i : Fin (n + 1)) (j : Fin n) : P i j.succ = if i = j.succ then 1 else 0 := by
    simp [P, W, Matrix.one_apply, Fin.succ_ne_zero]
  have dp : (Flat P).det = 1 := by
    rw [detLower]
    · apply prod_eq_one; intro i _; refine Fin.cases ?_ ?_ i
      · simp [p0, run]
      · intro j; rw [ps, ite_eq_left rfl, det_one]
    · intro i j lt; have nz : j ≠ 0 := fun eq ↦ by subst j; exact Fin.not_lt_zero _ lt
      simp [P, W, nz, Matrix.one_apply, lt.ne]
  have ds (i : Fin n) (j : Fin (n + 1)) : D i.succ j =
    P i.succ j - t i.castSucc * P i.castSucc j := by
    change ((1 - lag a t) * P) i.succ j = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]; simp [lagS, ite_mul]
  have dz (j : Fin (n + 1)) : D 0 j = P 0 j - a • (t (Fin.last n) * P (Fin.last n) j) := by
    change ((1 - lag a t) * P) 0 j = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]; simp [lag0, ite_mul]
  have d00 : D 0 0 = (1 : Sq v) - a • (List.ofFn t).reverse.prod := by
    rw [dz, p0, p0]; change 1 - a • (t (Fin.last n) * run t n) = _
    have e := runFull t (n + 1) le_rfl
    rw [run, dite_eq_left (Nat.lt_succ_self n)] at e; exact congrArg (fun x ↦ (1 : Sq v) - a • x) e
  have col (i : Fin n) : D i.succ 0 = 0 := by
    rw [ds, p0, p0]; change run t (i.val + 1) - _ = _
    rw [run, dite_eq_left (by omega : i.val < n + 1)]; exact sub_self _
  have low (i j : Fin n) (lt : i < j) : D i.succ j.succ = 0 := by
    rw [ds, ps, ps]; simp [show i.succ ≠ j.succ from Fin.succ_injective _ |>.ne lt.ne,
    show i.castSucc ≠ j.succ by intro e; have := congrArg Fin.val e; dsimp at this; omega]
  have diag (i : Fin n) : D i.succ i.succ = 1 := by
    have ne : i.castSucc ≠ i.succ := by
      intro e; have := congrArg Fin.val e; dsimp at this; omega
    rw [ds, ps, ps]; simp [ne]
  have prod := detPivot D col low diag
  have eq : Flat D = Flat (1 - lag a t) * Flat P := (compRingEquiv (Fin (n + 1)) v ℂ).map_mul _ _
  rw [eq, det_mul, dp, mul_one, d00] at prod; exact prod

private abbrev rot (n : ℕ) := finRotate (n + 1)

private def tw {n} (z : ℂ) (j : Fin (n + 1)) := if j = Fin.last n then z else 1

private def forward {n} (z : ℂ) : Sq (Fin (n + 1)) := of fun i j ↦ if j = rot n i then tw z i else 0

private def back {n} (z : ℂ) : Sq (Fin (n + 1)) := of fun i j ↦ if i = rot n j then tw z j else 0

private abbrev liftS {n} (v : Type) [DecidableEq v] (M : Sq (Fin n)) := M ⊗ₖ (1 : Sq v)

private abbrev blocks {n} {v : Type} (A : Fin n → Sq v) := Flat (diagonal A)

private lemma detBlocks {n} {v : Type} [DecidableEq v] [Fintype v] (A : Fin n → Sq v) :
    (blocks A).det = ∏ j, (A j).det := by
  unfold blocks Flat; rw [comp_diagonal, det_reindex_self, det_blockDiagonal]

private lemma prodBlocks {n} {v : Type} [Fintype v] (A B : Fin n → Sq v) :
    blocks A * blocks B = blocks (fun i ↦ A i * B i) := by
  change compRingEquiv _ _ ℂ _ * compRingEquiv _ _ ℂ _ = _; rw [← map_mul, diagonal_mul_diagonal]
  rfl

private lemma subBlocks {n} {v : Type} (A B : Fin n → Sq v) : blocks (fun i ↦ A i - B i) =
  blocks A - blocks B := by
  apply Matrix.ext; intro ⟨i, a⟩ ⟨j, b⟩; change (diagonal (fun t ↦ A t - B t) i j) a b = _
  by_cases eq : i = j <;> simp [blocks, Flat, comp_apply, eq, Matrix.sub_apply]

private lemma massBlocks {n} (v : Type) [DecidableEq v] (x : ℂ) :
    blocks (fun _ : Fin n ↦ x • (1 : Sq v)) = x • (1 : Sq (Fin n × v)) := by
  apply Matrix.ext; intro ⟨i, a⟩ ⟨j, b⟩
  change (diagonal (fun _ : Fin n ↦ x • (1 : Sq v)) i j) a b =
    x * ((1 : Sq (Fin n × v)) (i, a) (j, b))
  by_cases e : i = j <;> simp [Matrix.one_apply, Prod.mk.injEq, e, smul_eq_mul]

private lemma f_cancel {n} (v : Type) [Fintype v] [DecidableEq v] (z : ℂ) (hz : z ≠ 0) :
    liftS v (forward (n := n) z) * liftS v (back z⁻¹) = 1 := by
  have eq : forward (n := n) z * back z⁻¹ = 1 := by
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply, sum_eq_single (rot n i)]
    · by_cases e : i = j <;> simp [forward, back, tw, Matrix.one_apply, e, hz,
        (rot n).injective.eq_iff, -finRotate_apply]; split_ifs <;> simp_all
    · intro b _ ne; simp only [forward, of_apply, ite_eq_right ne, zero_mul]
    · simp
  unfold liftS; rw [← mul_kronecker_mul, eq, Matrix.one_mul, one_kronecker_one]

private lemma detF {n} (v : Type) [Fintype v] [DecidableEq v] (z : ℂ) :
    (liftS v (forward (n := n) z)).det = ((-1 : ℂ) ^ n * z) ^ Fintype.card v := by
  let P := (1 : Sq (Fin (n + 1))).submatrix (rot n) id
  have eq : forward (n := n) z = diagonal (tw z) * P := by
    apply Matrix.ext; intro i j; rw [diagonal_mul]
    by_cases e : j = rot n i <;> simp [P, forward, Matrix.one_apply, e, eq_comm]
  rw [det_kronecker, det_one, one_pow, mul_one, eq, det_mul, det_diagonal,
    show P.det = _ from det_permute .., sign_finRotate, det_one, mul_one]; simp [tw, mul_comm]

private lemma rot_s {n} (i : Fin n) : rot n i.castSucc = i.succ := finRotate_of_lt i.isLt

private lemma lag_apply {v : Type} {n} (a : ℂ) (t : Fin (n + 1) → Sq v) (i j) :
    lag a t i j = (back a i j) • t j := by
  refine Fin.cases ?_ ?_ i
  · rw [lag0]; have e : (0 : Fin (n + 1)) = rot n j ↔ j = Fin.last n := by
      rw [← finRotate_last]; exact (rot n).injective.eq_iff.trans eq_comm
    simp only [back, of_apply, e]; by_cases eq : j = Fin.last n <;> simp [eq, tw]
  · intro k; rw [lagS]; have e : k.succ = rot n j ↔ j = k.castSucc := by
      rw [← rot_s k]; exact (rot n).injective.eq_iff.trans eq_comm
    by_cases eq : j = k.castSucc <;> simp [back, e, eq, tw, Fin.castSucc_ne_last, rot_s,
      -finRotate_apply]

private lemma lagFactor {v : Type} [Fintype v] [DecidableEq v] {n} (a : ℂ) (t : Fin (n + 1)
  → Sq v) :
    Flat (lag a t) = liftS v (back a) * blocks t := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) (Sq v) := of fun i j ↦ back a i j • (1 : Sq v)
  have p : Flat P = liftS v (back a) := by apply Matrix.ext; intro ⟨i, c⟩ ⟨j, d⟩; rfl
  rw [← p]; change _ = compRingEquiv _ _ ℂ P * compRingEquiv _ _ ℂ (diagonal t); rw [← map_mul]
  apply (compRingEquiv _ _ ℂ).congr_arg
  apply Matrix.ext; intro i j; rw [lag_apply, mul_diagonal]; simp [P]

private def factor {v : Type} [Fintype v] [DecidableEq v] (A B C : Sq v) (x : ℂ) : Sq (v ⊕ v) :=
  fromBlocks (B⁻¹ * (x • (1 : Sq v) - A)) (-(B⁻¹ * C)) 1 0

private def cyclic {v : Type} [Fintype v] [DecidableEq v] {n} (A B C : Fin (n + 1) → Sq v) (z :
  ℂ) :=
  blocks A + blocks B * liftS v (forward z) + blocks C * liftS v (back z⁻¹)

private def swapIndex {v : Type} (N : ℕ) : ((Fin N × v) ⊕ (Fin N × v)) ≃ Fin N × (v ⊕ v) where
  toFun := Sum.elim (fun p ↦ (p.1, Sum.inl p.2)) (fun p ↦ (p.1, Sum.inr p.2))
  invFun p := Sum.elim (fun c ↦ Sum.inl (p.1, c)) (fun c ↦ Sum.inr (p.1, c)) p.2
  left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro ⟨i, c | c⟩ <;> rfl

-- Regroup the first and second components of every site into two large blocks.
-- The lower-right block is the identity, so its Schur complement uses no pivot inverse.
private lemma grouped {v : Type} [Fintype v] [DecidableEq v] {n} (a : ℂ) (p q : Fin (n + 1)
  → Sq v) :
    let S := liftS v (back (n := n) a)
    let ts (i) := fromBlocks (p i) (q i) (1 : Sq v) 0
    (Flat (1 - lag a ts)).det = (1 - S * blocks p - S * blocks q * S).det := by
  intro S ts
  let e := swapIndex (v := v) (n + 1)
  have eq : (Flat (1 - lag a ts)).submatrix e e = fromBlocks (1 - Flat (lag a p)) (-Flat (lag a q))
    (-S) 1 := by
    apply Matrix.ext; rintro (⟨i, c⟩ | ⟨i, c⟩) (⟨j, d⟩ | ⟨j, d⟩) <;>
      change ((1 : Matrix _ _ (Sq (v ⊕ v))) i j - lag a ts i j) _ _ = _ <;>
      rw [lag_apply] <;> by_cases h : i = j <;> simp [e, swapIndex, Matrix.one_apply, h, ts,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, lag_apply, Flat, comp_apply, S, liftS,
      Prod.mk.injEq]
  rw [← det_submatrix_equiv_self e, eq, det_fromBlocks_one₂₂, lagFactor, lagFactor]
  simp [S, Matrix.mul_assoc]

private abbrev trans {n m} (A B C : Fin n → Sq (Fin m)) (x : ℂ) :=
  (List.ofFn fun i ↦ factor (A i) (B i) (C i) x).reverse.prod

private lemma rawDual {n m} (A B C : Fin (n + 1) → Sq (Fin m)) (bunit : ∀ i, IsUnit (B i).det)
    (x z : ℂ) (hz : z ≠ 0) :
    (-z) ^ m * (x • (1 : Sq (Fin (n + 1) × Fin m)) - cyclic A B C z).det =
      (∏ i, (B i).det) * ((trans A B C x) - z • 1).det := by
  let P (i) := (B i)⁻¹ * (x • (1 : Sq (Fin m)) - A i); let Q (i) := -((B i)⁻¹ * C i)
  let F := liftS (Fin m) (forward (n := n) z); let S := liftS (Fin m) (back (n := n) z⁻¹)
  let H := 1 - S * blocks P - S * blocks Q * S
  have cancel : F * S = 1 := f_cancel _ z hz
  have fc : (blocks B * F) * S = blocks B := by rw [Matrix.mul_assoc, cancel, Matrix.mul_one]
  have bp : blocks B * blocks P = x • (1 : Sq (Fin (n + 1) × Fin m)) - blocks A := by
    rw [prodBlocks, ← massBlocks, ← subBlocks]; congr 1; funext i; dsimp [P]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (bunit _), Matrix.one_mul]
  have bq : blocks B * blocks Q = -blocks C := by
    rw [prodBlocks]; change compAddEquiv _ _ _ _ ℂ _ = -compAddEquiv _ _ _ _ ℂ _; rw [← map_neg]
    congr 1
    apply Matrix.ext; intro i j; by_cases eq : i = j
    · subst j; simp only [diagonal_apply_eq, Matrix.neg_apply, Q, Matrix.mul_neg,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (bunit _), Matrix.one_mul]
    · simp [eq]
  -- Restoring the upper diagonal blocks and the forward twist recovers xI - M(z).
  have phys : -(blocks B * F) * H = x • (1 : Sq (Fin (n + 1) × Fin m)) - cyclic A B C z := by
    unfold H; rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc _ S, fc, bp, ← Matrix.mul_assoc _ _ S, ← Matrix.mul_assoc _ S, fc, bq,
      Matrix.neg_mul]; unfold cyclic; change _ = x • 1 -
      (blocks A + blocks B * F + blocks C * S); abel
  have dh : H.det = ((1 : Sq (Fin m ⊕ Fin m)) - z⁻¹ • trans A B C x).det :=
    (grouped z⁻¹ P Q).symm.trans (detLag z⁻¹ (fun i ↦ factor (A i) (B i) (C i) x))
  have detF' : F.det = ((-1 : ℂ) ^ n * z) ^ m := by simpa [F] using detF (n := n) (Fin m) z
  have scale : (-z) • ((1 : Sq (Fin m ⊕ Fin m)) - z⁻¹ • trans A B C x) = trans A B C x - z • 1 :=
    by rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz, neg_one_smul, neg_smul]; abel
  have sc := congrArg Matrix.det scale; rw [det_smul] at sc
  simp only [Fintype.card_sum, Fintype.card_fin, pow_add] at sc
  have signs : (-1 : ℂ) ^ ((n + 1) * m) * ((-1 : ℂ) ^ n * z) ^ m = (-z) ^ m := by
    rw [pow_mul, ← mul_pow, pow_succ]; congr 1
    have sq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; simp
    linear_combination -z * sq
  rw [← phys, det_mul, det_neg, det_mul, detBlocks, detF', dh, ← sc]
  simp only [Fintype.card_prod, Fintype.card_fin]
  linear_combination ((-z) ^ m * (∏ i,
    (B i).det) * ((1 : Sq (Fin m ⊕ Fin m)) - z⁻¹ • trans A B C x).det) * signs

/-- **Cyclic block tridiagonal matrix with a boundary twist.** Row site $j$ acts by
$A_j u_j+B_j u_{j+1}+C_j u_{j-1}$, with the out-of-range values $u_N=z u_0$ and
$u_{-1}=z^{-1}u_{N-1}$. The argument $C_j$ is the lower block in *row* $j$. For at
least three sites these are distinct positions; the top-right corner is $z^{-1}C_0$
and the bottom-left corner is $z B_{N-1}$. At $z=0$ the convention $0^{-1}=0$ applies, so
both corner blocks are zero.

Source: L. G. Molinari, *Determinants of block tridiagonal matrices*, Linear Algebra Appl.
429 (2008), nos. 8–9, 2221–2226, DOI: 10.1016/j.laa.2008.06.015, read in
[arXiv:0712.0681v3](https://arxiv.org/pdf/0712.0681v3), (3), p. 2 and (6)–(8), p. 3.
The additive convention for overlapping positions at one or two sites is defined here. -/
@[expose] def cyclicMatrix {n m : ℕ} (A B C : Fin (n + 1) → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix (Fin (n + 1) × Fin m) (Fin (n + 1) × Fin m) ℂ :=
  let D (f : Fin (n + 1) → Matrix (Fin m) (Fin m) ℂ) := Matrix.comp _ _ _ _ ℂ (diagonal f)
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j ↦
    if j = finRotate _ i then (if i = Fin.last n then z else 1) else 0
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j ↦
    if i = finRotate _ j then (if j = Fin.last n then z⁻¹ else 1) else 0
  D A + D B * (F ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) +
    D C * (S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))

/-- **Transfer matrix around one period.** From $(u_j,u_{j-1})$ to $(u_{j+1},u_j)$,
the upper blocks of the one-step transfer are $B_j^{-1}(xI-A_j)$ and $-B_j^{-1}C_j$;
the bottom blocks are $I$ and zero. The factors act in increasing site order, so the
last site is the leftmost factor in the product. For a singular $B_j$ the inverse is taken
to be $0$, so that factor has zero upper blocks.

Source: L. G. Molinari, *Determinants of block tridiagonal matrices*, Linear Algebra Appl.
429 (2008), nos. 8–9, 2221–2226, DOI: 10.1016/j.laa.2008.06.015, read in
[arXiv:0712.0681v3](https://arxiv.org/pdf/0712.0681v3), (4) and (6)–(9), p. 3. -/
@[expose] def periodTransfer {n m : ℕ} (A B C : Fin n → Matrix (Fin m) (Fin m) ℂ) (x : ℂ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  (List.ofFn fun j ↦ fromBlocks ((B j)⁻¹ * (x • (1 : Matrix (Fin m) (Fin m) ℂ) - A j))
    (-((B j)⁻¹ * C j)) 1 0).reverse.prod

/-- **Determinant duality for cyclic block tridiagonal matrices.** Take $N\ge3$ sites
with complex $m\times m$ blocks $A_j,B_j,C_j$, every $B_j$ invertible, and a nonzero
boundary twist $z$. Let $M(z)$ be the cyclic block tridiagonal matrix with boundary twist
$z$ (`cyclicMatrix A B C z`), and let $T(x)$ be the ordered product of the one-step
transfer matrices (`periodTransfer A B C x`). Then for every complex $x$, the determinant
of $xI-M(z)$ multiplied by $(-z)^m$ equals $\prod_j\det B_j$ times the determinant of
$T(x)-zI$. The lower blocks $C_j$ need not be invertible.

Source: L. G. Molinari, *Determinants of block tridiagonal matrices*, Linear Algebra Appl.
429 (2008), nos. 8–9, 2221–2226, DOI: 10.1016/j.laa.2008.06.015, read in
[arXiv:0712.0681v3](https://arxiv.org/pdf/0712.0681v3), Theorem 1, p. 5, from (3)–(4)
and Lemma 1, pp. 2–4. Molinari assumes every $C_j$ is invertible (p. 3); the extension to
singular lower blocks is proved here. -/
theorem determinant_duality {n m : ℕ} (A B C : Fin (n + 3) → Matrix (Fin m) (Fin m) ℂ)
    (hB : ∀ j, IsUnit (B j).det) (x z : ℂ) (hz : z ≠ 0) :
    (-z) ^ m * (x • 1 - cyclicMatrix A B C z).det =
      (∏ j, (B j).det) * (periodTransfer A B C x - z • 1).det := rawDual A B C hB x z hz

end Matrix.BlockTransfer
