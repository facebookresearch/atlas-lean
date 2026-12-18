/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# The square and parity law of the Clifford volume element

The product is ordered by the given orthogonal basis. No choice of orientation or square
root of a discriminant is needed. We compute its square and describe how it passes through
any Clifford algebra element. These identities do not require a nondegenerate form.
-/

namespace CliffordAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (Q : QuadraticForm R V)

private def word {n : ℕ} (f : Fin n → V) : CliffordAlgebra Q :=
  (List.ofFn fun i => ι Q (f i)).prod

private lemma word_succ {n : ℕ} (f : Fin (n + 1) → V) :
    word Q f = ι Q (f 0) * word Q (fun i => f i.succ) := by simp [word, List.ofFn_succ]

-- Moving a vector across a word gives one minus sign for each orthogonal factor.
private lemma word_mul_orthogonal {n : ℕ} (f : Fin n → V) (x : V)
    (hx : ∀ i, Q.IsOrtho (f i) x) :
    word Q f * ι Q x = (-1 : R) ^ n • (ι Q x * word Q f) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ, mul_assoc, ih (fun i => f i.succ) (fun i => hx i.succ), mul_smul_comm,
      ← mul_assoc, ι_mul_ι_comm_of_isOrtho (hx 0), neg_mul, mul_assoc, smul_neg, pow_succ,
      mul_neg_one, neg_smul]

private lemma word_square {n : ℕ} (f : Fin n → V) (hf : Pairwise fun i j => Q.IsOrtho (f i) (f j)) :
    word Q f ^ 2 = algebraMap R _ ((-1 : R) ^ n.choose 2 * ∏ i, Q (f i)) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    have hg : Pairwise fun i j => Q.IsOrtho (g i) (g j) :=
      fun _ _ hij => hf (Fin.succ_injective _ |>.ne hij)
    have hx (i : Fin n) : Q.IsOrtho (g i) (f 0) := hf (Fin.succ_ne_zero i)
    calc
      word Q f ^ 2 = ι Q (f 0) * (word Q g * ι Q (f 0)) * word Q g := by
        rw [word_succ, pow_two]; simp only [g, mul_assoc]
      _ = (-1 : R) ^ n • (algebraMap R _ (Q (f 0)) * word Q g ^ 2) := by
        rw [word_mul_orthogonal Q g _ hx, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
          ι_sq_scalar, mul_assoc, pow_two]
      _ = _ := by
        rw [ih g hg, ← map_mul, Algebra.smul_def, ← map_mul]
        congr 1
        simp [Fin.prod_univ_succ, Nat.choose_succ_succ, pow_add, g, mul_left_comm, mul_assoc]

/-- **The square of the Clifford volume element is the signed discriminant.**
For an ordered orthogonal basis $e_1,\ldots,e_n$, let $I=e_1\cdots e_n$ in the Clifford
algebra with $v^2=Q(v)$. Then $I^2$ is the scalar $(-1)^{\binom n2}\det(B_Q(e_i,e_j))$,
where $B_Q(v,v)=Q(v)$.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
[arXiv:0907.5356v1](https://arxiv.org/pdf/0907.5356v1), §2.1, p. 11, (2.6)–(2.7), for a
normalized real signature basis. The signed-discriminant formula for an arbitrary orthogonal
basis over a commutative ring with $2$ invertible, including rank zero, is derived here. -/
public theorem volumeElement_sq_eq_signed_discr [Invertible (2 : R)] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (h : Pairwise fun i j => Q.IsOrtho (b i) (b j)) :
    (List.ofFn fun i => ι Q (b i)).prod ^ 2 =
      algebraMap R _ ((-1 : R) ^ n.choose 2 * Q.discr b) := by
  have hd : Q.toMatrix b = Matrix.diagonal (fun i => Q (b i)) := by
    ext i j
    rw [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply]
    by_cases hij : i = j
    · subst j
      simpa using Q.associated_eq_self_apply R (b i)
    · simpa [Matrix.diagonal_apply, hij] using (QuadraticMap.associated_isOrtho.mpr (h hij))
  simpa only [word, QuadraticForm.discr, hd, Matrix.det_diagonal] using word_square Q b h

-- A basis vector moves past all the factors except itself.
private lemma word_mul_member {n : ℕ} (f : Fin (n + 1) → V)
    (hf : Pairwise fun i j => Q.IsOrtho (f i) (f j)) (i : Fin (n + 1)) :
    word Q f * ι Q (f i) = (-1 : R) ^ n • (ι Q (f i) * word Q f) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; change (i : ℕ) = 0; omega)
    simp [hi, word, List.ofFn_succ]
  | succ n ih =>
    let g := fun j : Fin (n + 1) => f j.succ
    have hg : Pairwise fun i j => Q.IsOrtho (g i) (g j) :=
      fun _ _ hij => hf (Fin.succ_injective _ |>.ne hij)
    rw [word_succ]
    change ι Q (f 0) * word Q g * ι Q (f i) = (-1 : R) ^ (n + 1) • (ι Q (f i) * _)
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [mul_assoc, word_mul_orthogonal Q g (f 0) (fun j => hf (Fin.succ_ne_zero j)),
        mul_smul_comm]
    · change ι Q (f 0) * word Q g * ι Q (g j) =
        (-1 : R) ^ (n + 1) • (ι Q (g j) * (ι Q (f 0) * word Q g))
      rw [mul_assoc, ih g hg j, mul_smul_comm, ← mul_assoc,
        ι_mul_ι_comm_of_isOrtho (hf (Fin.succ_ne_zero j).symm), neg_mul, mul_assoc,
        smul_neg, pow_succ, mul_neg_one, neg_smul]

/-- **Parity law for the Clifford volume element.**
Let $I$ be the ordered product of an orthogonal basis of positive rank. In odd rank $I$
commutes with every element of the Clifford algebra. In even rank it satisfies $Ia=\alpha(a)I$
for every element $a$, where $\alpha$ is the grade involution. In particular it anticommutes
with each vector in even rank.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
[arXiv:0907.5356v1](https://arxiv.org/pdf/0907.5356v1), §2.1, p. 11, following (2.7), for
odd-dimensional centrality and even-dimensional anticommutation with vectors in real signature
spaces. The identity for arbitrary elements over a commutative ring is derived here. -/
public theorem volumeElement_mul_eq_of_parity {n : ℕ} (b : Module.Basis (Fin (n + 1)) R V)
    (h : Pairwise fun i j => Q.IsOrtho (b i) (b j)) (a : CliffordAlgebra Q) :
    (List.ofFn fun i => ι Q (b i)).prod * a =
      (if Even n then a else involute a) * (List.ofFn fun i => ι Q (b i)).prod := by
  let I := word Q b
  let σ : CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q := if Even n then AlgHom.id R _ else involute
  have hσ (x : V) : σ (ι Q x) = (-1 : R) ^ n • ι Q x := by
    by_cases hn : Even n
    · simp [σ, hn, hn.neg_one_pow]
    · simp [σ, hn, (Nat.not_even_iff_odd.mp hn).neg_one_pow]
  have hv (x : V) : I * ι Q x = σ (ι Q x) * I := by
    rw [hσ, ← b.sum_repr x, map_sum, Finset.mul_sum, Finset.smul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, mul_smul_comm, smul_mul_assoc]
    rw [show I * ι Q (b i) = _ from word_mul_member Q b h i, smul_comm]
  have ha (z : CliffordAlgebra Q) : I * z = σ z * I := by
    induction z using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
    | ι x => exact hv x
    | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  by_cases hn : Even n <;> simpa [I, σ, hn, word] using ha a

end CliffordAlgebra
