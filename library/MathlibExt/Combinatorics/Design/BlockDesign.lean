/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced incomplete block designs

We prove the parameter relations and Fisher's inequality for indexed families of blocks.
For symmetric designs we prove the block intersection theorem and Schützenberger's square
condition.
-/

public section

open Finset Matrix

namespace Combinatorics

variable {v b k ℓ r : ℕ}

/-- **Balanced incomplete block designs.** Let $v,b,k,\lambda$ be natural numbers. An indexed
family of $b$ subsets of a set of $v$ points is a $2$-$(v,k,\lambda)$ design if
$2 \le k < v$, $\lambda \ge 1$, every block has size $k$ and each pair of distinct points
lies in exactly $\lambda$ blocks. Repeated blocks are allowed and counted by index.

Source: D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004;
J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University
Press, 2001. -/
structure IsBlockDesign (B : Fin b → Finset (Fin v)) (k ℓ : ℕ) : Prop where
  two_le : 2 ≤ k
  lt_v : k < v
  pos : 0 < ℓ
  block_card : ∀ i, (B i).card = k
  pair_card : ∀ x y, x ≠ y → #{i | x ∈ B i ∧ y ∈ B i} = ℓ

namespace IsBlockDesign

variable {B : Fin b → Finset (Fin v)}

-- Count pairs (i, y) with x and y distinct points of the block indexed by i.
private lemma count_through (h : IsBlockDesign B k ℓ) (x : Fin v) :
    #{i | x ∈ B i} * (k - 1) = ℓ * (v - 1) := by
  calc
    _ = ∑ i, ∑ y ∈ univ.erase x, if x ∈ B i ∧ y ∈ B i then 1 else 0 := by
      rw [← Nat.cast_id #{i | x ∈ B i}, ← sum_boole, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hx : x ∈ B i
      · simp [hx, card_erase_of_mem, h.block_card]
      · simp [hx]
    _ = ∑ _y ∈ univ.erase x, ℓ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy ↦ ?_
      simp only [sum_boole, Nat.cast_id, h.pair_card x y (mem_erase.mp hy).1.symm]
    _ = _ := by simp [card_erase_of_mem, Nat.mul_comm]

/-- **Parameter relations.** Let $v,b,k,\lambda$ be natural numbers with $2 \le k < v$ and
$\lambda \ge 1$. Suppose $b$ indexed blocks of size $k$ on $v$ points cover every pair of
distinct points exactly $\lambda$ times, counting repetitions. There is a natural number $r$
such that every point lies in exactly $r$ blocks, $bk = vr$ and
$r(k-1) = \lambda(v-1)$.

Source: D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004;
J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University
Press, 2001. -/
theorem parameter_relations (h : IsBlockDesign B k ℓ) :
    ∃ r : ℕ, (∀ x, #{i | x ∈ B i} = r) ∧ b * k = v * r ∧ r * (k - 1) = ℓ * (v - 1) := by
  have hk := h.two_le
  have hv := h.lt_v
  let x₀ : Fin v := ⟨0, by omega⟩
  let r := #{i | x₀ ∈ B i}
  have hr (x : Fin v) : #{i | x ∈ B i} = r :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1)
      ((h.count_through x).trans (h.count_through x₀).symm)
  refine ⟨r, hr, ?_, h.count_through x₀⟩
  calc
    b * k = ∑ i, ∑ x, if x ∈ B i then 1 else 0 := by
      simp [h.block_card]
    _ = v * r := by rw [sum_comm]; simp [sum_boole, hr]

private lemma lt_replication (h : IsBlockDesign B k ℓ) (he : r * (k - 1) = ℓ * (v - 1)) :
    ℓ < r := by
  have hk := h.two_le
  have hv := h.lt_v
  apply Nat.lt_of_mul_lt_mul_right (a := k - 1)
  rw [he]
  exact Nat.mul_lt_mul_of_pos_left (by omega) h.pos

private def incidence (B : Fin b → Finset (Fin v)) : Matrix (Fin v) (Fin b) ℚ :=
  of fun x i ↦ if x ∈ B i then 1 else 0

private lemma gram (h : IsBlockDesign B k ℓ) (hr : ∀ x, #{i | x ∈ B i} = r) :
    incidence B * (incidence B)ᵀ = ((r : ℚ) - ℓ) • 1 + of (fun _ _ ↦ (ℓ : ℚ)) := by
  ext x y
  have entry : (incidence B * (incidence B)ᵀ) x y = (#{i | x ∈ B i ∧ y ∈ B i} : ℚ) := by
    rw [Matrix.mul_apply, ← sum_boole]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ B i <;> simp [incidence, hx]
  rw [entry]
  by_cases hxy : x = y
  · subst y
    simp [hr]
  · simp [h.pair_card x y hxy, hxy]

-- Factor out the diagonal scalar and use the rank-one determinant lemma.
private lemma gram_det (h : IsBlockDesign B k ℓ) (hr : ∀ x, #{i | x ∈ B i} = r)
    (hl : ℓ < r) :
    (incidence B * (incidence B)ᵀ).det =
      ((r : ℚ) - ℓ) ^ (v - 1) * ((r : ℚ) - ℓ + v * (ℓ : ℚ)) := by
  let d := (r : ℚ) - ℓ
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  have hv : 0 < v := Nat.zero_lt_of_lt h.lt_v
  have hc : of (fun _ _ : Fin v ↦ (ℓ : ℚ)) =
      d • (replicateCol Unit (fun _ : Fin v ↦ (ℓ : ℚ) / d) *
        replicateRow Unit (fun _ : Fin v ↦ (1 : ℚ))) := by
    ext
    simp [Matrix.mul_apply]
    field_simp
  rw [h.gram hr, hc, ← smul_add, det_smul, det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change d ^ v * (1 + (v : ℚ) * (ℓ / d)) = d ^ (v - 1) * (d + v * (ℓ : ℚ))
  rw [← pow_sub_one_mul hv.ne' d, mul_assoc]
  field_simp

private lemma gram_det_ne_zero (h : IsBlockDesign B k ℓ) :
    (incidence B * (incidence B)ᵀ).det ≠ 0 := by
  obtain ⟨r, hr, -, he⟩ := h.parameter_relations
  have hl := h.lt_replication he
  have hd : 0 < (r : ℚ) - ℓ := sub_pos.mpr (by exact_mod_cast hl)
  rw [h.gram_det hr hl]
  positivity

/-- **Fisher's inequality.** Let $v,b,k,\lambda$ be natural numbers with $2 \le k < v$ and
$\lambda \ge 1$. If $b$ indexed blocks of size $k$ on $v$ points cover every pair of distinct
points exactly $\lambda$ times, counting repetitions, then $v \le b$.

Source: R. A. Fisher, *An examination of the different possible solutions of a problem in
incomplete blocks*, Annals of Eugenics 10 (1940), 52–75. -/
theorem fisher_inequality (h : IsBlockDesign B k ℓ) : v ≤ b := by
  have hle := (rank_mul_le_left (incidence B) (incidence B)ᵀ).trans (rank_le_card_width _)
  simpa only [rank_of_det_ne_zero h.gram_det_ne_zero, Fintype.card_fin] using hle

section Symmetric

variable {A : Fin v → Finset (Fin v)}

private lemma symmetric_parameters (h : IsBlockDesign A k ℓ) :
    (∀ x, #{i | x ∈ A i} = k) ∧ k * (k - 1) = ℓ * (v - 1) := by
  obtain ⟨r, hr, hb, he⟩ := h.parameter_relations
  have hk : k = r := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt h.lt_v) hb
  subst r
  exact ⟨hr, he⟩

-- The row and column sums are both k, so the incidence matrix commutes with its Gram matrix.
private lemma transpose_mul (h : IsBlockDesign A k ℓ) :
    (incidence A)ᵀ * incidence A = incidence A * (incidence A)ᵀ := by
  have hr := h.symmetric_parameters.1
  have hu : IsUnit (incidence A) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hd := h.gram_det_ne_zero
    rw [det_mul] at hd
    exact left_ne_zero_of_mul hd
  have hc : of (fun _ _ : Fin v ↦ (ℓ : ℚ)) * incidence A =
      incidence A * of (fun _ _ : Fin v ↦ (ℓ : ℚ)) := by
    ext x i
    simp only [Matrix.mul_apply, of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    simp [incidence, sum_boole, hr, h.block_card, mul_comm]
  apply hu.mul_right_inj.mp
  rw [← Matrix.mul_assoc, h.gram hr, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hc]

/-- **Block intersections in symmetric designs.** Let $v,k,\lambda$ be natural numbers with
$2 \le k < v$ and $\lambda \ge 1$. Suppose $v$ indexed blocks of size $k$ on $v$ points
cover every pair of distinct points exactly $\lambda$ times, counting repetitions. Then the
blocks at any two distinct indices have exactly $\lambda$ points in common.

Source: H. J. Ryser, *A note on a combinatorial problem*, Proc. Amer. Math. Soc. 1 (1950),
422–424. -/
theorem card_inter_of_symmetric (h : IsBlockDesign A k ℓ) {i j : Fin v} (hij : i ≠ j) :
    (A i ∩ A j).card = ℓ := by
  have he : ((incidence A)ᵀ * incidence A) i j = ((A i ∩ A j).card : ℚ) := by
    rw [Matrix.mul_apply, ← univ_inter (A i ∩ A j), ← filter_mem_eq_inter, ← sum_boole]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A i <;> simp [incidence, hx]
  have e : ((A i ∩ A j).card : ℚ) = ℓ := by
    rw [← he, h.transpose_mul, h.gram h.symmetric_parameters.1]
    simp [hij]
  exact_mod_cast e

/-- **Schützenberger's square condition.** Let $v,k,\lambda$ be natural numbers with $v$ even,
$2 \le k < v$ and $\lambda \ge 1$. If $v$ indexed blocks of size $k$ on $v$ points cover every
pair of distinct points exactly $\lambda$ times, counting repetitions, then $k-\lambda$
(natural number subtraction) is a perfect square.

Source: M.-P. Schützenberger, *A non-existence theorem for an infinite family of symmetrical
block designs*, Annals of Eugenics 14 (1949), 286–287. -/
theorem schutzenberger (h : IsBlockDesign A k ℓ) (hv : Even v) : IsSquare (k - ℓ) := by
  obtain ⟨hr, he⟩ := h.symmetric_parameters
  have hl := h.lt_replication he
  have hk := h.two_le
  have hkv := h.lt_v
  have he' : (k : ℚ) * (k - 1) = ℓ * ((v : ℚ) - 1) := by
    have e := congrArg Nat.cast (α := ℕ) (β := ℚ) he
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ v by omega), Nat.cast_one] using e
  have heig : (k : ℚ) - ℓ + v * (ℓ : ℚ) = (k : ℚ) ^ 2 := by linarith
  have hdet := h.gram_det hr hl
  rw [det_mul, det_transpose, ← sq, heig] at hdet
  -- The odd power leaves one factor after division by a nonzero square over the rationals.
  obtain ⟨m, hm⟩ : Odd (v - 1) := by rw [Nat.odd_iff]; obtain ⟨n, hn⟩ := hv; omega
  let d := (k : ℚ) - ℓ
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [← Rat.isSquare_natCast_iff, Nat.cast_sub hl.le]
  refine ⟨(incidence A).det / (d ^ m * k), ?_⟩
  rw [← sq, div_pow, hdet, hm, pow_succ, pow_mul, mul_pow]
  change d = (d ^ 2) ^ m * d * k ^ 2 / ((d ^ m) ^ 2 * k ^ 2)
  rw [← pow_mul, Nat.mul_comm 2 m, pow_mul]
  field_simp

end Symmetric

end IsBlockDesign

end Combinatorics
