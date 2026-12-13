/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orthostochastic segments between permutation matrices

After permuting the rows, one endpoint is the identity. Fixed points and two-cycles have a
real orthogonal lift. At an interior parameter `0 < t < 1`, a longer relative cycle gives two
different rows whose supports meet in just one column; their inner product cannot vanish even
when complex phases are allowed.
-/

open Finset Equiv

namespace Matrix.PermutationSegment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private def uni (M : Matrix ι ι ℝ) :=
  ∃ U : Matrix ι ι ℂ, U * Uᴴ = 1 ∧ ∀ i j, Complex.normSq (U i j) = M i j
private def ortho (M : Matrix ι ι ℝ) := ∃ O : Matrix ι ι ℝ, O * Oᵀ = 1 ∧ ∀ i j, O i j ^ 2 = M i j
omit [Fintype ι] in
private theorem perm_entry (p : Perm ι) (i j : ι) :
    p.permMatrix ℝ i j = if j = p i then 1 else 0 := by
  change p.toPEquiv.toMatrix i j = _
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
private def mix (p q : Perm ι) (t : ℝ) : Matrix ι ι ℝ :=
  t • p.permMatrix ℝ + (1 - t) • q.permMatrix ℝ
private def normMix (s : Perm ι) (t : ℝ) (i j : ι) : ℝ :=
  (if j = i then t else 0) + (if j = s i then 1 - t else 0)
omit [Fintype ι] in
private theorem mix_entry (p q : Perm ι) (t : ℝ) (i j : ι) :
    mix p q t i j = normMix (q * p⁻¹) t (p i) j := by
  simp [mix, normMix, mul_ite, eq_comm]
private theorem sq_rel (p q : Perm ι) : ((p.permMatrix ℝ)ᵀ * q.permMatrix ℝ) ^ 2 = 1 ↔
    Function.Involutive (q * p⁻¹) := by
  let s := q * p⁻¹
  have hM : (p.permMatrix ℝ)ᵀ * q.permMatrix ℝ = s.permMatrix ℝ := by
    rw [transpose_permMatrix, ← permMatrix_mul]
  rw [hM, pow_two, ← permMatrix_mul]
  constructor
  · intro h i
    have he := congrArg (fun M : Matrix ι ι ℝ ↦ M i i) h
    simp only [perm_entry, Perm.mul_apply, Matrix.one_apply_eq] at he
    change s (s i) = i
    by_contra hn
    exact zero_ne_one (α := ℝ) (by simpa only [Ne.symm hn, ite_false] using he)
  · intro h
    have he : s * s = 1 := Equiv.ext h
    rw [he, permMatrix_one]

private theorem real_to_complex {M : Matrix ι ι ℝ} (h : ortho M) : uni M := by
  obtain ⟨O, ho, hm⟩ := h
  let U := O.map Complex.ofRealHom
  refine ⟨U, ?_, ?_⟩
  · have ht : Uᴴ = Oᵀ.map Complex.ofRealHom := by ext i j; simp [U, Matrix.conjTranspose_apply]
    rw [ht]; change O.map _ * Oᵀ.map _ = _
    rw [← Matrix.map_mul, ho]; exact map_one Complex.ofRealHom.mapMatrix
  · intro i j
    change Complex.normSq ((O i j : ℝ) : ℂ) = M i j
    simpa only [Complex.normSq_ofReal, ← sq] using hm i j

private theorem obstruction (p q : Perm ι) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : uni (mix p q t)) : Function.Involutive (q * p⁻¹) := by
  obtain ⟨U, hu, hm⟩ := h
  let s := q * p⁻¹
  let V : Matrix ι ι ℂ := fun i j ↦ U (p.symm i) j
  have hv (i j : ι) : Complex.normSq (V i j) = normMix s t i j := by
    simpa [V, mix_entry, s] using hm (p.symm i) j
  have hz {i j : ι} (a : j ≠ i) (b : j ≠ s i) : V i j = 0 := by
    apply Complex.normSq_eq_zero.mp; simp [hv, normMix, a, b]
  intro i
  change s (s i) = i
  by_contra bad
  have hi : s i ≠ i := fun e ↦ bad (by rw [e, e])
  have hj : s (s i) ≠ s i := fun e ↦ hi (s.injective e)
  -- Rows i and s(i) have exactly one common nonzero entry when s²(i) differs from i.
  have hrow : ∑ j, V i j * star (V (s i) j) = 0 := by
    have he := congrArg (fun A : Matrix ι ι ℂ ↦ A (p.symm i) (p.symm (s i))) hu
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_ne (p.symm.injective.ne (Ne.symm hi))] using he
  rw [Finset.sum_eq_single (s i)] at hrow
  · have hn₁ : V i (s i) ≠ 0 := by
      apply Complex.normSq_pos.mp; simp [hv, normMix, hi, sub_pos.mpr ht']
    have hn₂ : V (s i) (s i) ≠ 0 := by
      apply Complex.normSq_pos.mp; simp [hv, normMix, Ne.symm hj, ht]
    exact (mul_ne_zero hn₁ (star_ne_zero.mpr hn₂)) hrow
  · intro j _ hji
    by_cases eji : j = i
    · subst j; rw [hz (Ne.symm hi) (Ne.symm bad), star_zero, mul_zero]
    · rw [hz eji hji, zero_mul]
  · simp

private theorem rotations (p q : Perm ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : Function.Involutive (q * p⁻¹)) : ortho (mix p q t) := by
  -- Give the two members of each transposition opposite signs.
  let s := q * p⁻¹
  let rank := Fintype.equivFin ι
  let a := Real.sqrt t
  let b := Real.sqrt (1 - t)
  let d := fun i ↦ if s i = i then 1 else a
  let e := fun i ↦ if s i = i then 0 else if rank i < rank (s i) then b else -b
  let V : Matrix ι ι ℝ := fun i j ↦ (if j = i then d i else 0) + (if j = s i then e i else 0)
  have hs (i : ι) : s (s i) = i := h i
  have ha : a ^ 2 = t := Real.sq_sqrt ht
  have hb : b ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht')
  have hd (i : ι) : d (s i) = d i := by simp [d, hs, eq_comm]
  have he (i : ι) : e (s i) = - e i := by
    by_cases hi : s i = i
    · simp [e, hi]
    · have hn : rank (s i) ≠ rank i := rank.injective.ne hi
      rcases lt_or_gt_of_ne hn with hh | hh <;> simp [e, hs, hi, Ne.symm hi, hh, not_lt_of_gt hh]
  have hsquare (i j : ι) : V i j ^ 2 = normMix s t i j := by
    by_cases hi : s i = i <;> by_cases hj : j = i <;> by_cases hk : j = s i <;>
      simp_all [V, normMix, d, e, apply_ite (fun z : ℝ ↦ z ^ 2)]
  have horth (i j : ι) : ∑ k, V i k * V j k = if i = j then 1 else 0 := by
    calc
      _ = d i * V j i + e i * V j (s i) := by
        simp only [V, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
        simp
      _ = _ := by
        by_cases hij : i = j
        · subst j
          by_cases hi : s i = i
          · simp [V, e, d, hi]
          · simp [V, e, d, hi, Ne.symm hi]
            split_ifs <;> nlinarith [ha, hb]
        · by_cases hij' : j = s i
          · subst j
            simp [V, hs, hij, Ne.symm hij, hd, he]; ring
          · have hji : i ≠ s j := fun e ↦ hij' (by rw [e, hs])
            have hss : s i ≠ s j := s.injective.ne hij
            simp [V, hij, Ne.symm hij', hji, hss]
  refine ⟨fun i j ↦ V (p i) j, ?_, ?_⟩
  · ext i j
    change (∑ k, V (p i) k * V (p j) k) = (1 : Matrix ι ι ℝ) i j
    rw [horth, Matrix.one_apply]; simp
  · intro i j; rw [mix_entry]; exact hsquare _ _

omit [Fintype ι] in
private theorem perm_one (p : Perm ι) (i j : ι) : p.permMatrix ℝ i j = 1 ↔ j = p i := by
  rw [perm_entry]; split_ifs <;> simp_all

omit [Fintype ι] in
private theorem complementary (p q : Perm ι) : Function.Involutive (q * p⁻¹) ↔
    ∀ i j h k, p.permMatrix ℝ i j = 1 → p.permMatrix ℝ h k = 1 →
      q.permMatrix ℝ i k = 1 → q.permMatrix ℝ h j = 1 := by
  simp only [perm_one]
  constructor
  · intro hs i j h k hj hk hi
    have he : q (p.symm (q i)) = p i := by simpa using hs (p i)
    have hh : h = p.symm (q i) := p.injective (by simp [← hk, hi])
    rw [hh, he, hj]
  · intro hc j
    have h := hc (p.symm j) j (p.symm (q (p.symm j))) (q (p.symm j)) (by simp) (by simp) rfl
    exact h.symm

private theorem corner (p : Perm ι) : ortho (p.permMatrix ℝ) := by
  refine ⟨p.permMatrix ℝ, ?_, ?_⟩
  · rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  · intro i j; rw [perm_entry]; split_ifs <;> norm_num


/-- **Which segments between permutation matrices have unistochastic interior points?**

Let $P,Q$ be two permutation matrices of the same size, let $0<t<1$, and set
$B=tP+(1-t)Q$. A matrix is unistochastic if its entries are squared moduli of the entries of
a unitary matrix; it is orthostochastic if they are squares of entries of a real orthogonal
matrix. For $B$ the two conditions are equivalent, and hold exactly when $(P^\top Q)^2=I$.
This is equivalent to complementarity: $P_{ij}=P_{hk}=Q_{ik}=1$ implies $Q_{hj}=1$.
The two endpoints themselves are always orthostochastic, with no complementarity hypothesis.

Source: G. Rajchel, A. Gąsiorowski and K. Życzkowski, *Robust Hadamard matrices, unistochastic
rays in Birkhoff polytope and equi-entangled bases in composite spaces*, Mathematics in Computer
Science 12 (2018), 473–490, [DOI](https://doi.org/10.1007/s11786-018-0384-y), read in
[arXiv:1804.10715v2](https://arxiv.org/pdf/1804.10715v2#page=8), Definition 3.2, p. 5, and
Definition 4.1 and Proposition 4.2, p. 8. Rajchel, Gąsiorowski and Życzkowski attribute
Definition 4.1 and Proposition 4.2 to Y. H. Au-Yeung and C. M. Cheng [2]. After Definition 4.3
they identify strong complementarity, with $P=I$, as $Q^2=I$ with zero diagonal. Here ordinary
complementarity is expressed as $(P^\top Q)^2=I$, allowing fixed points. -/
public theorem segment_iff (p q : Perm ι) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    let P := p.permMatrix ℝ
    let Q := q.permMatrix ℝ
    let B := t • P + (1 - t) • Q
    let isU := fun A : Matrix ι ι ℝ ↦ ∃ U : Matrix ι ι ℂ,
      U * Uᴴ = 1 ∧ ∀ i j, Complex.normSq (U i j) = A i j
    let isO := fun A : Matrix ι ι ℝ ↦ ∃ O : Matrix ι ι ℝ,
      O * Oᵀ = 1 ∧ ∀ i j, O i j ^ 2 = A i j
    (isU B ↔ isO B) ∧ (isO B ↔ (Pᵀ * Q) ^ 2 = 1) ∧
      ((Pᵀ * Q) ^ 2 = 1 ↔ ∀ i j h k, P i j = 1 → P h k = 1 → Q i k = 1 → Q h j = 1) ∧
      isO P ∧ isO Q := by
  have h₁ := obstruction p q ht ht'
  have h₂ := rotations p q ht.le ht'.le
  refine ⟨⟨fun h ↦ h₂ (h₁ h), real_to_complex⟩, ?_, (sq_rel p q).trans (complementary p q),
    corner p, corner q⟩
  exact ⟨fun h ↦ (sq_rel p q).2 (h₁ (real_to_complex h)), fun h ↦ h₂ ((sq_rel p q).1 h)⟩

end Matrix.PermutationSegment
