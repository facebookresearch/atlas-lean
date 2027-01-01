/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Real.Sqrt
import Mathlib

/-! # The quaternion algebra for a level-243 inner twist -/

namespace MetaMathlibExt

open HilbertSymbol Matrix

private theorem unitInt {p : ℕ} [Fact p.Prime] (a : ℤ) (h : (a : ZMod p) ≠ 0) :
    IsUnit (a : ℤ_[p]) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast];
  exact h

private local instance innerPrime3 : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private theorem atTwo (a b : ℚ_[2]ˣ) (ha : (a : ℚ_[2]) = -3) (hb : (b : ℚ_[2]) = 6) :
    padicHilbertSymbol 2 a b = -1 := by
  have U := @unitInt 2 _ (-3) (by decide); have V := @unitInt 2 _ 3 (by decide)
  have eq :=
    padicHilbertSymbol.eq_formula_two a b 0 1 U.unit V.unit
      (by rw [U.unit_spec, PadicInt.coe_intCast, ha]; norm_num)
      (by rw [V.unit_spec, PadicInt.coe_intCast, hb]; norm_num)
  rw [U.unit_spec, V.unit_spec, map_intCast, map_intCast] at eq
  exact eq.trans (by decide +kernel)

private theorem atThree (a b : ℚ_[3]ˣ) (ha : (a : ℚ_[3]) = -3) (hb : (b : ℚ_[3]) = 6) :
    padicHilbertSymbol 3 a b = -1 := by
  have V := @unitInt 3 _ 2 (by decide)
  have eq :=
    padicHilbertSymbol.eq_formula_of_ne_two (p := 3) (by decide) a b 1 1 (-1) V.unit
      (by simp [ha]) (by rw [V.unit_spec, PadicInt.coe_intCast, hb]; norm_num)
  rw [V.unit_spec, Units.val_neg, Units.val_one, map_neg, map_one, map_intCast,
    show (-1 : ZMod 3).val = 2 by decide, show (((2 : ℤ) : ZMod 3)).val = 2 by decide] at eq
  have L : legendreSym 3 2 = -1 := (legendreSym.eq_neg_one_iff _).mpr (by decide +kernel)
  exact eq.trans (by norm_num [L])

private theorem localSymbol (p : ℕ) [Fact p.Prime] (a b : ℚ_[p]ˣ) (ha : (a : ℚ_[p]) = -3)
    (hb : (b : ℚ_[p]) = 6) : padicHilbertSymbol p a b = if p = 2 ∨ p = 3 then -1 else 1 := by
  by_cases h2 : p = 2
  · subst p; rw [ite_eq_left (Or.inl rfl)]; exact atTwo a b ha hb
  · by_cases h3 : p = 3
    · subst p; rw [ite_eq_left (Or.inr rfl)]; exact atThree a b ha hb
    · rw [ite_eq_right (not_or.mpr ⟨h2, h3⟩)]
      have n3 : (3 : ZMod p) ≠ 0 :=
        (ZMod.natCast_eq_zero_iff 3 p).not.mpr
          ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).not.mpr h3)
      have n2 : (2 : ZMod p) ≠ 0 :=
        (ZMod.natCast_eq_zero_iff 2 p).not.mpr
          ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).not.mpr h2)
      have U := unitInt (-3) (by push_cast; exact neg_ne_zero.mpr n3)
      have V :=
        unitInt 6
          (by push_cast; rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero n2 n3)
      rw [padicHilbertSymbol.eq_formula_of_ne_two h2 a b 0 0 U.unit V.unit
          (by rw [U.unit_spec, PadicInt.coe_intCast, ha]; norm_num)
          (by rw [V.unit_spec, PadicInt.coe_intCast, hb]; norm_num)];
      simp

private abbrev Q (F : Type*) [Field F] :=
  QuaternionAlgebra F (-3) 0 6

private def rep {F : Type*} [Field F] (s : F) (q : Q F) : Matrix (Fin 2) (Fin 2) F :=
  !![q.re + s * q.imJ, -3 * q.imI + 3 * s * q.imK; q.imI + s * q.imK, q.re - s * q.imJ]

private def hom {F : Type*} [Field F] (s : F) (hs : s ^ 2 = 6) :
    Q F →ₐ[F] Matrix (Fin 2) (Fin 2) F
    where
  toFun := rep s
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [rep]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [rep]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [rep] <;> ring
  map_mul' x
    y := by
    rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
    ext i j;
    fin_cases i <;> fin_cases j <;>
            simp [rep, Matrix.mul_apply, Fin.sum_univ_two, QuaternionAlgebra.mk_mul_mk] <;>
          ring_nf <;>
        rw [hs] <;>
      ring
  commutes'
    t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rep, Algebra.algebraMap_eq_smul_one]

private theorem split {F : Type*} [Field F] [CharZero F] (s : F) (hs : s ^ 2 = 6) :
    ∃ e : Q F ≃ₐ[F] Matrix (Fin 2) (Fin 2) F, ∀ q, e q = rep s q := by
  let f := hom s hs
  have sn : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  let inv (A : Matrix (Fin 2) (Fin 2) F) : Q F :=
    ⟨(A 0 0 + A 1 1) / 2, (3 * A 1 0 - A 0 1) / 6, (A 0 0 - A 1 1) / (2 * s),
      (A 0 1 + 3 * A 1 0) / (6 * s)⟩
  have L : Function.LeftInverse inv f := by
    rintro ⟨a, b, c, d⟩
    ext <;> dsimp [f, hom, rep, inv] <;> field_simp [sn] <;> ring
  have R : Function.RightInverse inv f := by
    intro A; ext i j
    fin_cases i <;> fin_cases j <;> dsimp [f, hom, rep, inv] <;> field_simp [sn] <;> ring
  exact ⟨AlgEquiv.ofBijective f ⟨L.injective, R.surjective⟩, fun _ ↦ rfl⟩

/-- **The ramification set of the quaternion algebra of the level-243 inner twist**

For the weight-two form with coefficient field $\mathbb Q(\sqrt6)$, use the identification
of the endomorphism algebra with $(-3,6)$. Its norm conic is $A^2+3B^2=6C^2$. There is no
primitive solution modulo eight or nine. The finite Hilbert symbol is $-1$ exactly at two
and three, and over the reals the conic contains $(\sqrt6,0,1)$.
Over a characteristic-zero field containing
$s=\sqrt6$ the algebra has a matrix model with $i=\begin{pmatrix}0&-3\\1&0\end{pmatrix}$
and $j=\begin{pmatrix}s&0\\0&-s\end{pmatrix}$.
Integrality of traces of Frobenius squared is a different matter: at an inert prime with
$\alpha+\beta=m\sqrt6$ and $\alpha\beta=p$, the trace of the square is
$\alpha^2+\beta^2=6m^2-2p$.

Source: Kevin Buzzard, [Notes on inner twists](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/inner_twists.pdf#page=1),
p. 1. The exact local symbols and the matrix isomorphism are computed for the algebra there.
No Mumford–Tate or residual image conjecture is needed. -/
public theorem quaternion_obstructions_for_the_level_two_forty_three_inner_twist (p : ℕ)
    [Fact p.Prime] (a b : ℚ_[p]ˣ) (ha : (a : ℚ_[p]) = -3) (hb : (b : ℚ_[p]) = 6) :
    padicHilbertSymbol p a b = (if p = 2 ∨ p = 3 then -1 else 1) ∧
      (∀ A B C : ZMod 8, A ^ 2 + 3 * B ^ 2 = 6 * C ^ 2 → 2 ∣ A.val ∧ 2 ∣ B.val ∧ 2 ∣ C.val) ∧
        (∀ A B C : ZMod 9,
            A ^ 2 + 3 * B ^ 2 = 6 * C ^ 2 → 3 ∣ A.val ∧ 3 ∣ B.val ∧ 3 ∣ C.val) ∧
          (Real.sqrt 6) ^ 2 + 3 * (0 : ℝ) ^ 2 = 6 * (1 : ℝ) ^ 2 ∧
            ∀ {F : Type*} [Field F] [CharZero F] (s : F),
              s ^ 2 = 6 →
                (∃ e : QuaternionAlgebra F (-3) 0 6 ≃ₐ[F] Matrix (Fin 2) (Fin 2) F,
                    ∀ q,
                      e q =
                        !![q.re + s * q.imJ, -3 * q.imI + 3 * s * q.imK;
                          q.imI + s * q.imK, q.re - s * q.imJ]) ∧
                  ∀ (α β : F) (m : ℤ),
                    α + β = m * s → α * β = p → α ^ 2 + β ^ 2 = (6 * m ^ 2 - 2 * p : ℤ) := by
  refine ⟨localSymbol p a b ha hb, by decide +kernel, by decide +kernel, by norm_num, ?_⟩
  intro F inst ch s hs; refine ⟨split s hs, ?_⟩
  intro α β m h b; push_cast;
  linear_combination (α + β + (m : F) * s) * h + (m : F) ^ 2 * hs - 2 * b

end MetaMathlibExt
