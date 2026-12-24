/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic

/-!
# Encoding simultaneous unitary similarity by one nilpotent matrix

Identity blocks on the first superdiagonal determine a flag which is independent of the
encoded tuple. This forces every unitary intertwiner to act in the same way on every block.
-/

open Finset

namespace Matrix.TupleEncoding

/-- **Encode a tuple as a single matrix with identity blocks on its first superdiagonal.**

For $m$ square complex matrices, use $m+2$ block rows and columns. Place the tuple in
positions $(1,3),\ldots,(1,m+2)$ in the first block row, place identities in every
position $(i,i+1)$, and set the remaining blocks to zero. Positions here are one-based.

Source: T. G. Gerasimova, R. A. Horn and V. V. Sergeichuk, *Simultaneous unitary
equivalences*, Linear Algebra and its Applications 438 (2013), no. 10, 3829–3835,
[DOI](https://doi.org/10.1016/j.laa.2011.09.031), read in
[arXiv:1112.4446v1](https://arxiv.org/pdf/1112.4446v1#page=3), (3)–(4), pp. 3–4,
and the first-row placement following Theorem 3, p. 5. -/
@[expose] public def encode {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (m + 2) × Fin n) (Fin (m + 2) × Fin n) ℂ :=
  comp (Fin (m + 2)) (Fin (m + 2)) (Fin n) (Fin n) ℂ <| of fun i j ↦
    if i.val + 1 = j.val then 1 else if i = 0 then
      (if h : 2 ≤ j.val then A ⟨j.val - 2, by omega⟩ else 0) else 0

variable {m n : ℕ}

private abbrev I (m : ℕ) := Fin (m + 2)

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev Blocks (m n : ℕ) := Matrix (I m) (I m) (M n)

private abbrev flat := compRingEquiv (I m) (Fin n) ℂ

private def blk (A : Fin m → M n) : Blocks m n := of fun i j ↦
  if i.val + 1 = j.val then 1 else if i = 0 then
    (if h : 2 ≤ j.val then A ⟨j.val - 2, by omega⟩ else 0) else 0

private lemma below (A : Fin m → M n) (i j : I m) (h : j.val ≤ i.val) : blk A i j = 0 := by
  have hn : i.val + 1 ≠ j.val := by omega
  simp only [blk, of_apply, ite_eq_right hn]; split_ifs with e f
  · subst i; simp only [Fin.val_zero] at h; omega
  all_goals rfl

private lemma step (A : Fin m → M n) (i j : I m) (h : i.val + 1 = j.val) : blk A i j = 1 := by
  simp [blk, h]

private lemma tuple (A : Fin m → M n) (i : Fin m) : blk A 0 i.succ.succ = A i := by
  change (if 0 + 1 = i.val + 1 + 1 then (1 : M n) else _) = _
  simp [Fin.val_succ, Nat.add_assoc]

private lemma band (A : Fin m → M n) (t : ℕ) (i j : I m) (h : j.val ≤ i.val + t) :
    (blk A ^ t) i j = if j.val = i.val + t then 1 else 0 := by
  induction t generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]; by_cases e : i = j
    · subst j; simp
    · rw [ite_eq_right e, ite_eq_right (fun h ↦ e (Fin.ext h.symm))]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases e : j.val = i.val + (t + 1)
    · let k : I m := ⟨i.val + t, by omega⟩
      rw [sum_eq_single k]
      · rw [ih i k le_rfl, step A k j (by dsimp [k]; omega)]; simp [k, e]
      · intro l _ ne; by_cases hl : l.val < i.val + t
        · rw [ih i l hl.le, ite_eq_right hl.ne, zero_mul]
        · have lk : l.val ≠ k.val := fun v ↦ ne (Fin.ext v)
          rw [below A l j (by dsimp [k] at lk; omega), mul_zero]
      · simp
    · rw [ite_eq_right e]; apply sum_eq_zero; intro l _
      by_cases hl : l.val < i.val + t
      · rw [ih i l hl.le, ite_eq_right hl.ne, zero_mul]
      · rw [below A l j (by omega), mul_zero]

private lemma nil (A : Fin m → M n) : encode A ^ (m + 2) = 0 := by
  have e : blk A ^ (m + 2) = 0 := by
    ext1 i j; rw [band A _ _ _ (by omega), ite_eq_right (by omega)]; rfl
  change (flat (blk A)) ^ _ = 0; rw [← map_pow, e, map_zero]

private lemma triangular {A B : Fin m → M n} {W : Blocks m n}
    (eq : W * blk A = blk B * W)
    (i j : I m) (lt : j < i) : W i j = 0 := by
  have comm (t : ℕ) : W * blk A ^ t = blk B ^ t * W := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, eq, ← Matrix.mul_assoc]
  suffices ∀ p : ℕ, ∀ i : I m, m + 2 - i.val = p → j < i → W i j = 0 from this _ i rfl lt
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro u hu hj
    let t := j.val + 1; let a : I m := ⟨u.val - t, by omega⟩
    have atU : a.val + t = u.val := by dsimp [a, t]; change j.val < u.val at hj; omega
    -- Power t kills block column j; in row a its first nonzero block is the identity at u.
    have e := congrArg (fun C : Blocks m n ↦ C a j) (comm t)
    simp only [Matrix.mul_apply] at e
    have lhs : (∑ l, W a l * (blk A ^ t) l j) = 0 := by
      apply sum_eq_zero; intro l _
      rw [band A t l j (by dsimp [t]; omega), ite_eq_right (by dsimp [t]; omega), mul_zero]
    rw [lhs, sum_eq_single u] at e
    · rw [band B t a u atU.ge, ite_eq_left atU.symm, one_mul] at e; exact e.symm
    · intro l _ ne; by_cases hl : l < u
      · rw [band B t a l (by rw [atU]; exact hl.le),
          ite_eq_right (by rw [atU]; exact ne ∘ Fin.ext), zero_mul]
      · have ul := lt_of_le_of_ne (not_lt.mp hl) ne.symm
        have smaller : m + 2 - l.val < p := by change u.val < l.val at ul; have := l.isLt; omega
        rw [ih _ smaller l rfl (lt_trans hj ul), mul_zero]
    · simp

private lemma rigid {A B : Fin m → M n} (W : unitaryGroup (I m × Fin n) ℂ)
    (eq : W.val * encode A = encode B * W.val) :
    ∃ U : unitaryGroup (Fin n) ℂ, W.val = flat (diagonal (fun _ ↦ U.val)) ∧
      ∀ l, U.val * A l = B l * U.val := by
  let V : Blocks m n := flat.symm W.val
  change W.val * flat (blk A) = flat (blk B) * W.val at eq
  have e : V * blk A = blk B * V := by
    apply flat.injective
    simpa only [map_mul, V, RingEquiv.apply_symm_apply] using eq
  -- The inverse unitary intertwines in the reverse direction. Both triangularities force
  -- the off-diagonal blocks to vanish.
  have back : W.valᴴ * flat (blk B) = flat (blk A) * W.valᴴ := by
    have d := congrArg (fun X ↦ W.valᴴ * X * W.valᴴ) eq
    have u : W.valᴴ * W.val = 1 := W.property.1
    have v : W.val * W.valᴴ = 1 := W.property.2
    simpa only [← Matrix.mul_assoc W.valᴴ W.val, u, Matrix.one_mul, Matrix.mul_assoc, v,
      Matrix.mul_one] using d.symm
  have e' : Vᴴ * blk B = blk A * Vᴴ := by
    apply flat.injective; rw [map_mul, map_mul]; exact back
  let f := fun i ↦ V i i
  have diag : V = diagonal f := by
    ext1 i j; by_cases h : i = j
    · subst j; rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ h]; rcases lt_or_gt_of_ne h with lt | lt
    · have z := triangular e' j i lt; change (V i j)ᴴ = 0 at z
      simpa using congrArg conjTranspose z
    · exact triangular e i j lt
  have ent i j := congrArg (fun T : Blocks m n ↦ T i j) e
  have elt (i j : I m) : f i * blk A i j = blk B i j * f j := by
    have entry := ent i j; rw [diag] at entry; simpa only [diagonal_mul, mul_diagonal] using entry
  -- Adjacent diagonal blocks agree by the identity superdiagonal.
  have same (i : I m) : f i = f 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have ee := elt i.castSucc i.succ
      rw [step A _ _ rfl, step B _ _ rfl, mul_one, one_mul] at ee
      exact ee.symm.trans ih
  let U := f 0
  have diag' : V = diagonal (fun _ ↦ U) := diag.trans (congrArg diagonal (_root_.funext same))
  have un : U ∈ unitaryGroup (Fin n) ℂ := by
    have ee : Vᴴ * V = 1 := flat.injective (by rw [map_mul, map_one]; exact W.property.1)
    rw [diag', diagonal_conjTranspose, diagonal_mul_diagonal] at ee
    have zz := congrArg (fun T : Blocks m n ↦ T 0 0) ee
    apply mem_unitaryGroup_iff'.mpr
    simpa only [diagonal_apply_eq, Pi.star_apply, one_apply_eq] using zz
  refine ⟨⟨U, un⟩, flat.symm_apply_eq.mp diag', ?_⟩
  intro i; have ee := elt 0 i.succ.succ; rw [tuple, tuple, same i.succ.succ] at ee; exact ee

private lemma forward {A B : Fin m → M n} (U : unitaryGroup (Fin n) ℂ)
    (e : ∀ i, U.val * A i = B i * U.val) :
    ∃ W : unitaryGroup (I m × Fin n) ℂ, W.val * encode A = encode B * W.val := by
  let D : Blocks m n := diagonal (fun _ ↦ U.val)
  have u : Dᴴ * D = 1 := by simp [D, diagonal_conjTranspose, diagonal_mul_diagonal, U.property.1]
  have un : flat D ∈ unitaryGroup (I m × Fin n) ℂ := mem_unitaryGroup_iff'.mpr (by
    change flat (Dᴴ) * flat D = 1; rw [← map_mul, u, map_one])
  refine ⟨⟨flat D, un⟩, ?_⟩; change flat D * flat (blk A) = flat (blk B) * flat D
  rw [← map_mul, ← map_mul]; congr 1; ext1 i j
  dsimp only [D]; rw [diagonal_mul, mul_diagonal]; dsimp only [blk, of_apply]
  split_ifs <;> simp_all

/-- **One nilpotent matrix detects simultaneous unitary similarity of a tuple.**

Given two $m$-tuples $A$ and $B$ of complex $n$-by-$n$ matrices, form the matrices
$N(A)$ and $N(B)$ with $m+2$ block rows, identities on the first superdiagonal, and
the tuple entries in positions $(1,3),\ldots,(1,m+2)$. Their $(m+2)$-nd powers vanish.
The two encodings are unitarily similar if and only if there is a single unitary $U$
such that $UA_i=B_iU$ for every $i$.

In fact every unitary satisfying $WN(A)=N(B)W$ is the direct sum of $m+2$ copies
of such a $U$. Thus adjoining the zero and identity blocks introduces no additional
unitary changes of basis.

Source: T. G. Gerasimova, R. A. Horn and V. V. Sergeichuk, *Simultaneous unitary
equivalences*, Linear Algebra and its Applications 438 (2013), no. 10, 3829–3835,
[DOI](https://doi.org/10.1016/j.laa.2011.09.031), read in
[arXiv:1112.4446v1](https://arxiv.org/pdf/1112.4446v1#page=3), Lemma 2(a,b), (3)–(4),
pp. 3–4, and Theorem 3 and its first-row example, p. 5. This is the explicit first-row
encoding; the power bound and the empty-tuple and zero-size cases are proved here. -/
public theorem unitary_iff_and_all_intertwiners (A B : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    encode A ^ (m + 2) = 0 ∧ encode B ^ (m + 2) = 0 ∧
      ((∃ W : unitaryGroup (Fin (m + 2) × Fin n) ℂ, W.val * encode A = encode B * W.val) ↔
        ∃ U : unitaryGroup (Fin n) ℂ, ∀ i, U.val * A i = B i * U.val) ∧
      ∀ W : unitaryGroup (Fin (m + 2) × Fin n) ℂ, W.val * encode A = encode B * W.val →
        ∃ U : unitaryGroup (Fin n) ℂ,
          W.val = comp (Fin (m + 2)) (Fin (m + 2)) (Fin n) (Fin n) ℂ (diagonal fun _ ↦ U.val) ∧
          ∀ i, U.val * A i = B i * U.val := by
  refine ⟨nil A, nil B, ⟨?_, ?_⟩, fun W e ↦ rigid W e⟩
  · rintro ⟨W, e⟩; obtain ⟨U, _, h⟩ := rigid W e; exact ⟨U, h⟩
  · rintro ⟨U, e⟩; exact forward U e

end Matrix.TupleEncoding
