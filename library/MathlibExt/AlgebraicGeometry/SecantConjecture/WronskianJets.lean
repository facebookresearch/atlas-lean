/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Determinants of jets of a tuple of functions

Let `J : Fin p → ℕ → ℂ` be a family of `p` sequences, to be thought of as the derivatives of `p`
functions at a point. We write `jetDet J` for the determinant of its columns `0, …, p - 1`,
`jetDetDeriv J` for the determinant of its columns `0, …, p - 2, p`, and `jetShift b J` for the
family of sequences `J a c - b * J a (c + 1)`, the derivatives of `f - b f'`.

* `jetDet_jacobi`: if `jetDet J ≠ 0`, the determinants of `jetShift b₁ (jetShift b₂ J)`,
  `jetShift b₁ J`, `jetShift b₂ J` and `J` satisfy a quadratic identity.
* `exists_jetDetDeriv_of_jetDet_eq_zero`: if `jetDet J = 0` and `jetDetDeriv J ≠ 0`, there is `μ`
  with `jetDet (jetShift b J) + b * jetDetDeriv (jetShift b J) = b * μ * jetDet (jetShift b J)`
  for all `b`.
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p : ℕ}

/-- The determinant of the first `p` columns of `J`. -/
@[expose] public def jetDet (J : Fin p → ℕ → ℂ) : ℂ := (Matrix.of fun a c : Fin p => J a c).det

/-- The determinant of the columns `0, …, p - 2, p` of `J`. -/
@[expose] public def jetDetDeriv (J : Fin p → ℕ → ℂ) : ℂ :=
  (Matrix.of fun a c : Fin p => J a (if (c : ℕ) + 1 = p then p else c)).det

/-- The jets of `f - b f'`, if `J` are the jets of `f`. -/
@[expose] public def jetShift (b : ℂ) (J : Fin p → ℕ → ℂ) : Fin p → ℕ → ℂ :=
  fun a c => J a c - b * J a (c + 1)

/-- A Schur complement identity for a bordered determinant. -/
lemma det_add_mul_mul_det {κ : Type*} [Fintype κ] [DecidableEq κ] (G : Matrix (Fin p) κ ℂ)
    (B₀ : Matrix (Fin p) (Fin p) ℂ) (B₁ : Matrix κ (Fin p) ℂ) (R : Matrix κ (Fin p) ℂ)
    (R' : Matrix κ κ ℂ) (h : R * B₀ + R' * B₁ = 0) :
    (B₀ + G * B₁).det * R'.det = (R' - R * G).det * B₀.det := by
  have h1 : fromBlocks 1 G R R' * fromBlocks B₀ 0 B₁ 1 = fromBlocks (B₀ + G * B₁) G 0 R' := by
    rw [fromBlocks_multiply, h]; simp
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, det_fromBlocks_one₁₁, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one,
    mul_one] at h2
  exact h2.symm

/-- Unit lower triangular matrices have determinant `1`. -/
lemma det_band (B : Matrix (Fin p) (Fin p) ℂ) (h1 : ∀ a, B a a = 1)
    (h2 : ∀ a c, a < c → B a c = 0) : B.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (M := B) (fun a c hac => h2 a c hac)]
  simp [h1]

/-- The first `p` columns form the identity matrix. -/
def IsNormalized (J : Fin p → ℕ → ℂ) : Prop :=
  ∀ (a : Fin p) (c : ℕ), c < p → J a c = if (a : ℕ) = c then 1 else 0

lemma sum_shift (r : ℕ → ℂ) (m : ℕ) :
    ∑ a : Fin p, r a * (if (a : ℕ) = m then 1 else 0) = if m < p then r m else 0 := by
  rcases Nat.lt_or_ge m p with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp [h]
    · intro a _ ha
      have : (a : ℕ) ≠ m := fun h' => ha (Fin.ext h')
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro a _
      have : (a : ℕ) ≠ m := by omega
      simp [this]

lemma jetDet_shift (b : ℂ) (J : Fin p → ℕ → ℂ) (hJ : IsNormalized J) :
    jetDet (jetShift b J) = 1 - ∑ c : Fin p, b ^ (p - (c : ℕ)) * J c p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [jetDet]
  have h := det_add_mul_mul_det (p := p) (κ := Unit) (Matrix.of fun a _ => J a p)
    (Matrix.of fun a c : Fin p => (if (a : ℕ) = c then 1 else 0) - b *
      (if (a : ℕ) = c + 1 then 1 else 0))
    (Matrix.of fun _ (c : Fin p) => if (c : ℕ) + 1 = p then -b else 0)
    (Matrix.of fun _ (c : Fin p) => b ^ (p - (c : ℕ))) (Matrix.of fun _ _ => 1) (by
      ext _ c
      simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Matrix.zero_apply, mul_sub,
        Finset.sum_sub_distrib, Finset.univ_unique, Finset.sum_singleton, one_mul]
      have e1 := sum_shift (p := p) (fun a => b ^ (p - a)) c
      have e2 := sum_shift (p := p) (fun a => b ^ (p - a)) (c + 1)
      simp only [c.isLt, ite_true] at e1
      rw [e1]
      have e3 : ∑ a : Fin p, b ^ (p - (a : ℕ)) * (b * if (a : ℕ) = c + 1 then 1 else 0) =
          b * if (c : ℕ) + 1 < p then b ^ (p - (c + 1)) else 0 := by
        rw [← e2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e3]
      rcases Nat.lt_or_ge ((c : ℕ) + 1) p with h | h
      · have h2 : p - (c : ℕ) = (p - (c + 1)) + 1 := by omega
        have h3 : (c : ℕ) + 1 ≠ p := by omega
        rw [ite_eq_left h, ite_eq_right h3, h2, pow_succ]; ring
      · have h3 : (c : ℕ) + 1 = p := by omega
        have h4 : p - (c : ℕ) = 1 := by omega
        rw [ite_eq_right (by omega), ite_eq_left h3, h4]; ring)
  have hB : (Matrix.of fun a c : Fin p => ((if (a : ℕ) = c then 1 else 0) -
      b * (if (a : ℕ) = c + 1 then 1 else 0) : ℂ)).det = 1 := det_band _ (by intro a; simp) (by
    intro a c hac
    have h1 : (a : ℕ) ≠ c := by have := Fin.lt_def.mp hac; omega
    have h2 : (a : ℕ) ≠ c + 1 := by have := Fin.lt_def.mp hac; omega
    simp [h1, h2])
  have hU : ∀ M : Matrix Unit Unit ℂ, M.det = M () () := fun M => Matrix.det_unique M
  rw [hB, mul_one, hU, hU] at h
  simp only [of_apply, mul_one, Matrix.sub_apply, Matrix.mul_apply] at h
  rw [← h, jetDet]
  congr 1
  ext a c
  simp only [of_apply, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
    jetShift]
  rw [hJ a c c.isLt]
  rcases Nat.lt_or_ge ((c : ℕ) + 1) p with h | h
  · rw [hJ a _ h, ite_eq_right (show ¬ ((c : ℕ) + 1 = p) by omega)]; ring
  · have h3 : (c : ℕ) + 1 = p := by omega
    have h5 : (a : ℕ) ≠ p := a.isLt.ne
    simp only [h3, h5, ite_true, ite_false]; ring

/-- The value of `jetDet + b * jetDetDeriv` at the shifted jets, for normalized jets. -/
lemma jetDetDeriv_shift (b : ℂ) (hp : 0 < p) (J : Fin p → ℕ → ℂ) (hJ : IsNormalized J) :
    jetDet (jetShift b J) + b * jetDetDeriv (jetShift b J) =
      1 - ∑ c : Fin p, b ^ (p + 1 - (c : ℕ)) * J c (p + 1) := by
  have h := det_add_mul_mul_det (p := p) (κ := Unit) (Matrix.of fun a _ => J a (p + 1))
    (Matrix.of fun a c : Fin p => (if (a : ℕ) = c then 1 else 0) - b *
      (if (a : ℕ) = c + 1 then 1 else 0))
    (Matrix.of fun _ (c : Fin p) => if (c : ℕ) + 1 = p then -b ^ 2 else 0)
    (Matrix.of fun _ (c : Fin p) => b ^ (p + 1 - (c : ℕ))) (Matrix.of fun _ _ => 1) (by
      ext _ c
      simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Matrix.zero_apply, mul_sub,
        Finset.sum_sub_distrib, Finset.univ_unique, Finset.sum_singleton, one_mul]
      have e1 := sum_shift (p := p) (fun a => b ^ (p + 1 - a)) c
      have e2 := sum_shift (p := p) (fun a => b ^ (p + 1 - a)) (c + 1)
      simp only [c.isLt, ite_true] at e1
      rw [e1]
      have e3 : ∑ a : Fin p, b ^ (p + 1 - (a : ℕ)) * (b * if (a : ℕ) = c + 1 then 1 else 0) =
          b * if (c : ℕ) + 1 < p then b ^ (p + 1 - (c + 1)) else 0 := by
        rw [← e2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e3]
      rcases Nat.lt_or_ge ((c : ℕ) + 1) p with h | h
      · have h2 : p + 1 - (c : ℕ) = (p + 1 - (c + 1)) + 1 := by omega
        have h3 : (c : ℕ) + 1 ≠ p := by omega
        rw [ite_eq_left h, ite_eq_right h3, h2, pow_succ]; ring
      · have h3 : (c : ℕ) + 1 = p := by omega
        have h4 : p + 1 - (c : ℕ) = 2 := by omega
        rw [ite_eq_right (by omega), ite_eq_left h3, h4]; ring)
  have hB : (Matrix.of fun a c : Fin p => ((if (a : ℕ) = c then 1 else 0) -
      b * (if (a : ℕ) = c + 1 then 1 else 0) : ℂ)).det = 1 := det_band _ (by intro a; simp) (by
    intro a c hac
    have h1 : (a : ℕ) ≠ c := by have := Fin.lt_def.mp hac; omega
    have h2 : (a : ℕ) ≠ c + 1 := by have := Fin.lt_def.mp hac; omega
    simp [h1, h2])
  have hU : ∀ M : Matrix Unit Unit ℂ, M.det = M () () := fun M => Matrix.det_unique M
  rw [hB, mul_one, hU, hU] at h
  simp only [of_apply, mul_one, Matrix.sub_apply, Matrix.mul_apply] at h
  rw [← h, jetDet, jetDetDeriv]
  let l : Fin p := ⟨p - 1, by omega⟩
  have hl : ∀ c : Fin p, c ≠ l → (c : ℕ) + 1 ≠ p ∧ (c : ℕ) + 1 < p := by
    intro c hc
    have : (c : ℕ) ≠ p - 1 := fun h => hc (Fin.ext h)
    have := c.isLt
    omega
  have h1 : (Matrix.of fun a c : Fin p => jetShift b J a c) =
      (Matrix.of fun a c : Fin p => jetShift b J a c).updateCol l (fun a =>
        jetShift b J a (p - 1)) := by
    ext a c
    rw [Matrix.updateCol_apply]
    split_ifs with hc
    · subst hc; rfl
    · rfl
  have h2 : (Matrix.of fun a c : Fin p => jetShift b J a (if (c : ℕ) + 1 = p then p else c)) =
      (Matrix.of fun a c : Fin p => jetShift b J a c).updateCol l (fun a => jetShift b J a p) := by
    ext a c
    rw [Matrix.updateCol_apply]
    split_ifs with hc
    · subst hc
      have : (p - 1 : ℕ) + 1 = p := by omega
      simp [l, this]
    · simp [(hl c hc).1]
  rw [h1, h2, ← Matrix.det_updateCol_smul, ← Matrix.det_updateCol_add]
  congr 1
  ext a c
  rw [Matrix.updateCol_apply]
  simp only [of_apply, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne c l with rfl | hc
  · have h3 : ((l : Fin p) : ℕ) + 1 = p := by simp [l]; omega
    have h5 : (a : ℕ) ≠ p := a.isLt.ne
    have h6 : p - 1 + 1 = p := by omega
    simp only [jetShift, h3, h5, h6, ite_true, ite_false]
    rw [hJ a (p - 1) (by omega)]
    simp only [l]; ring
  · obtain ⟨h3, h4⟩ := hl c hc
    simp only [jetShift, hc, h3, ite_false]
    rw [hJ a c c.isLt, hJ a _ h4]; ring

/-- The determinant of twice shifted normalized jets. -/
lemma jetDet_shift_shift (b₁ b₂ : ℂ) (J : Fin p → ℕ → ℂ) (hJ : IsNormalized J) :
    (b₁ - b₂) * jetDet (jetShift b₁ (jetShift b₂ J)) =
      (b₁ - ∑ c : Fin p, b₁ ^ (p + 1 - (c : ℕ)) * J c p) *
          (1 - ∑ c : Fin p, b₂ ^ (p + 1 - (c : ℕ)) * J c (p + 1)) -
        (b₂ - ∑ c : Fin p, b₂ ^ (p + 1 - (c : ℕ)) * J c p) *
          (1 - ∑ c : Fin p, b₁ ^ (p + 1 - (c : ℕ)) * J c (p + 1)) := by
  have h := det_add_mul_mul_det (p := p) (κ := Fin 2) (Matrix.of fun a i => J a (p + i))
    (Matrix.of fun a c : Fin p => (if (a : ℕ) = c then 1 else 0)
      - (b₁ + b₂) * (if (a : ℕ) = c + 1 then 1 else 0) + b₁ * b₂ *
        (if (a : ℕ) = c + 2 then 1 else 0))
    (Matrix.of fun i (c : Fin p) => -(b₁ + b₂) * (if p + (i : ℕ) = c + 1 then 1 else 0) +
      b₁ * b₂ * (if p + (i : ℕ) = c + 2 then 1 else 0))
    (Matrix.of fun i (c : Fin p) => (![b₁, b₂] i) ^ (p + 1 - (c : ℕ)))
    (Matrix.of fun i j => (![b₁, b₂] i) ^ (1 - (j : ℕ))) (by
      ext i c
      have hb : (![b₁, b₂] i) ^ 2 - (b₁ + b₂) * (![b₁, b₂] i) + b₁ * b₂ = 0 := by
        fin_cases i <;> simp <;> ring
      set b := ![b₁, b₂] i with hbdef
      have e := fun m => sum_shift (p := p) (fun a => b ^ (p + 1 - a)) m
      have e2 : ∑ a : Fin p, b ^ (p + 1 - (a : ℕ)) * ((if (a : ℕ) = c then 1 else 0)
          - (b₁ + b₂) * (if (a : ℕ) = c + 1 then 1 else 0)
          + b₁ * b₂ * (if (a : ℕ) = c + 2 then 1 else 0)) =
          (if (c : ℕ) < p then b ^ (p + 1 - c) else 0)
          - (b₁ + b₂) * (if (c : ℕ) + 1 < p then b ^ (p + 1 - (c + 1)) else 0)
          + b₁ * b₂ * (if (c : ℕ) + 2 < p then b ^ (p + 1 - (c + 2)) else 0) := by
        rw [← e, ← e, ← e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Matrix.zero_apply, Fin.sum_univ_two,
        ← hbdef, Fin.val_zero, Fin.val_one, add_zero, Fin.isValue, tsub_zero, pow_one, tsub_self,
        pow_zero, one_mul]
      rw [e2]
      have hc := c.isLt
      rcases Nat.lt_or_ge ((c : ℕ) + 2) p with h | h
      · have h1 : p + 1 - (c : ℕ) = (p + 1 - (c + 2)) + 2 := by omega
        have h2 : p + 1 - ((c : ℕ) + 1) = (p + 1 - (c + 2)) + 1 := by omega
        have h3 : p ≠ (c : ℕ) + 1 := by omega
        have h4 : p ≠ (c : ℕ) + 2 := by omega
        have h5 : p + 1 ≠ (c : ℕ) + 1 := by omega
        have h6 : p + 1 ≠ (c : ℕ) + 2 := by omega
        have h7 : (c : ℕ) + 1 < p := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, hc, h, ite_true, ite_false, pow_add, pow_one]
        linear_combination b ^ (p + 1 - ((c : ℕ) + 2)) * hb
      · rcases Nat.lt_or_ge ((c : ℕ) + 1) p with h' | h'
        · have h1 : p + 1 - (c : ℕ) = 3 := by omega
          have h2 : p + 1 - ((c : ℕ) + 1) = 2 := by omega
          have h3 : p ≠ (c : ℕ) + 1 := by omega
          have h4 : p = (c : ℕ) + 2 := by omega
          have h5 : p + 1 ≠ (c : ℕ) + 1 := by omega
          have h6 : p + 1 ≠ (c : ℕ) + 2 := by omega
          have h7 : ¬ (c : ℕ) + 2 < p := by omega
          rw [ite_eq_left hc, ite_eq_left h', ite_eq_right h7, ite_eq_right h3, ite_eq_left h4,
            ite_eq_right h5, ite_eq_right h6, h1, h2]
          linear_combination b * hb
        · have h1 : p + 1 - (c : ℕ) = 2 := by omega
          have h3 : p = (c : ℕ) + 1 := by omega
          have h4 : p ≠ (c : ℕ) + 2 := by omega
          have h5 : p + 1 ≠ (c : ℕ) + 1 := by omega
          have h6 : p + 1 = (c : ℕ) + 2 := by omega
          have h7 : ¬ (c : ℕ) + 2 < p := by omega
          have h8 : ¬ (c : ℕ) + 1 < p := by omega
          rw [ite_eq_left hc, ite_eq_right h8, ite_eq_right h7, ite_eq_left h3, ite_eq_right h4,
            ite_eq_right h5, ite_eq_left h6, h1]
          linear_combination hb)
  have hB : (Matrix.of fun a c : Fin p => ((if (a : ℕ) = c then 1 else 0)
      - (b₁ + b₂) * (if (a : ℕ) = c + 1 then 1 else 0) +
        b₁ * b₂ * (if (a : ℕ) = c + 2 then 1 else 0) : ℂ)).det = 1 :=
    det_band _ (by intro a; simp) (by
      intro a c hac
      have h1 : (a : ℕ) ≠ c := by have := Fin.lt_def.mp hac; omega
      have h2 : (a : ℕ) ≠ c + 1 := by have := Fin.lt_def.mp hac; omega
      have h3 : (a : ℕ) ≠ c + 2 := by have := Fin.lt_def.mp hac; omega
      simp [h1, h2, h3])
  rw [hB, mul_one, Matrix.det_fin_two, Matrix.det_fin_two] at h
  simp only [of_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.isValue, cons_val_zero, cons_val_one,
    Fin.val_zero, Fin.val_one, tsub_zero, tsub_self, pow_one, pow_zero, mul_one, one_mul,
    add_zero] at h
  rw [mul_comm] at h
  rw [show jetDet (jetShift b₁ (jetShift b₂ J)) = _ from ?_]
  · rw [h]; ring
  rw [jetDet]
  congr 1
  ext a c
  simp only [of_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, jetShift, Fin.isValue,
    Fin.val_zero, Fin.val_one, add_zero]
  have hc := c.isLt
  have ha := a.isLt
  rw [hJ a c c.isLt]
  rcases Nat.lt_or_ge ((c : ℕ) + 2) p with h | h
  · have h3 : p ≠ (c : ℕ) + 1 := by omega
    have h4 : p ≠ (c : ℕ) + 2 := by omega
    have h5 : p + 1 ≠ (c : ℕ) + 1 := by omega
    have h6 : p + 1 ≠ (c : ℕ) + 2 := by omega
    rw [hJ a (c + 1) (by omega), show (c : ℕ) + 1 + 1 = c + 2 from rfl, hJ a (c + 2) h,
      ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
    ring
  · rcases Nat.lt_or_ge ((c : ℕ) + 1) p with h' | h'
    · have h3 : p ≠ (c : ℕ) + 1 := by omega
      have h4 : p = (c : ℕ) + 2 := by omega
      have h5 : p + 1 ≠ (c : ℕ) + 1 := by omega
      have h6 : p + 1 ≠ (c : ℕ) + 2 := by omega
      have h7 : (a : ℕ) ≠ c + 2 := by omega
      rw [hJ a (c + 1) h', ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6,
        ite_eq_right h7, show (c : ℕ) + 1 + 1 = p by omega]
      ring
    · have h3 : p = (c : ℕ) + 1 := by omega
      have h4 : p ≠ (c : ℕ) + 2 := by omega
      have h5 : p + 1 ≠ (c : ℕ) + 1 := by omega
      have h6 : p + 1 = (c : ℕ) + 2 := by omega
      have h7 : (a : ℕ) ≠ c + 2 := by omega
      have h8 : (a : ℕ) ≠ c + 1 := by omega
      rw [ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, ite_eq_right h7,
        ite_eq_right h8, show (c : ℕ) + 1 = p by omega]
      ring

/-- The jets of a linear change of the functions. -/
def jetMul (P : Matrix (Fin p) (Fin p) ℂ) (J : Fin p → ℕ → ℂ) : Fin p → ℕ → ℂ :=
  fun a c => ∑ d, P a d * J d c

lemma jetDet_mul (P : Matrix (Fin p) (Fin p) ℂ) (J : Fin p → ℕ → ℂ) :
    jetDet (jetMul P J) = P.det * jetDet J := by
  rw [jetDet, jetDet, ← Matrix.det_mul]; rfl

lemma jetDetDeriv_mul (P : Matrix (Fin p) (Fin p) ℂ) (J : Fin p → ℕ → ℂ) :
    jetDetDeriv (jetMul P J) = P.det * jetDetDeriv J := by
  rw [jetDetDeriv, jetDetDeriv, ← Matrix.det_mul]; rfl

lemma jetShift_mul (b : ℂ) (P : Matrix (Fin p) (Fin p) ℂ) (J : Fin p → ℕ → ℂ) :
    jetShift b (jetMul P J) = jetMul P (jetShift b J) := by
  ext a c
  simp only [jetShift, jetMul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma jetDet_jacobi_of_isNormalized (hp : 0 < p) (b₁ b₂ : ℂ) (J : Fin p → ℕ → ℂ)
    (hJ : IsNormalized J) :
    (b₁ - b₂) * jetDet (jetShift b₁ (jetShift b₂ J)) =
      b₁ * jetDet (jetShift b₁ J) *
          (jetDet (jetShift b₂ J) + b₂ * jetDetDeriv (jetShift b₂ J)) -
        b₂ * jetDet (jetShift b₂ J) *
          (jetDet (jetShift b₁ J) + b₁ * jetDetDeriv (jetShift b₁ J)) := by
  have h : ∀ b : ℂ, b * jetDet (jetShift b J) = b - ∑ c : Fin p, b ^ (p + 1 - (c : ℕ)) * J c p := by
    intro b
    rw [jetDet_shift b J hJ, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show p + 1 - (c : ℕ) = (p - c) + 1 by have := c.isLt; omega, pow_succ]; ring
  rw [jetDet_shift_shift b₁ b₂ J hJ, h, h, jetDetDeriv_shift b₁ hp J hJ,
    jetDetDeriv_shift b₂ hp J hJ]

/-- If `p > 0` and `jetDet J ≠ 0`, a quadratic identity between determinants of shifts of `J`. -/
public lemma jetDet_jacobi (hp : 0 < p) (b₁ b₂ : ℂ) (J : Fin p → ℕ → ℂ) (hJ : jetDet J ≠ 0) :
    (b₁ - b₂) * jetDet (jetShift b₁ (jetShift b₂ J)) * jetDet J =
      b₁ * jetDet (jetShift b₁ J) *
          (jetDet (jetShift b₂ J) + b₂ * jetDetDeriv (jetShift b₂ J)) -
        b₂ * jetDet (jetShift b₂ J) *
          (jetDet (jetShift b₁ J) + b₁ * jetDetDeriv (jetShift b₁ J)) := by
  set F : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun a c : Fin p => J a c with hF
  have hu : IsUnit F.det := isUnit_iff_ne_zero.mpr hJ
  set K := jetMul F⁻¹ J with hK
  have hKN : IsNormalized K := by
    intro a c hc
    have : (F⁻¹ * F) a ⟨c, hc⟩ = (1 : Matrix (Fin p) (Fin p) ℂ) a ⟨c, hc⟩ := by
      rw [Matrix.nonsing_inv_mul _ hu]
    rw [Matrix.one_apply] at this
    simpa [Matrix.mul_apply, hK, jetMul, hF, Fin.ext_iff] using this
  have hJK : J = jetMul F K := by
    ext a c
    have : ∀ d, (F * F⁻¹) a d = (1 : Matrix (Fin p) (Fin p) ℂ) a d := fun d => by
      rw [Matrix.mul_nonsing_inv _ hu]
    simp only [jetMul, hK, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.mul_apply, this, Matrix.one_apply]
    simp
  have h1 := jetDet_jacobi_of_isNormalized hp b₁ b₂ K hKN
  have h2 : jetDet J = F.det := rfl
  rw [h2, hJK]
  simp only [jetShift_mul, jetDet_mul, jetDetDeriv_mul]
  linear_combination F.det ^ 2 * h1

lemma jetDet_shift_add (b : ℂ) (hp : 0 < p) (J : Fin p → ℕ → ℂ) :
    jetDet (jetShift b J) + b * jetDetDeriv (jetShift b J) =
      ((Matrix.of fun a c : Fin p => jetShift b J a c).updateCol ⟨p - 1, by omega⟩
        fun a => J a (p - 1) - b ^ 2 * J a (p + 1)).det := by
  set l : Fin p := ⟨p - 1, by omega⟩ with hl0
  have hl : ∀ c : Fin p, c ≠ l → (c : ℕ) + 1 ≠ p := by
    intro c hc
    have : (c : ℕ) ≠ p - 1 := fun h => hc (Fin.ext h)
    have := c.isLt
    omega
  have h1 : (Matrix.of fun a c : Fin p => jetShift b J a c) =
      (Matrix.of fun a c : Fin p => jetShift b J a c).updateCol l (fun a =>
        jetShift b J a (p - 1)) := by
    ext a c
    rw [Matrix.updateCol_apply]
    split_ifs with hc
    · subst hc; rfl
    · rfl
  have h2 : (Matrix.of fun a c : Fin p => jetShift b J a (if (c : ℕ) + 1 = p then p else c)) =
      (Matrix.of fun a c : Fin p => jetShift b J a c).updateCol l (fun a => jetShift b J a p) := by
    ext a c
    rw [Matrix.updateCol_apply]
    split_ifs with hc
    · subst hc
      have : (p - 1 : ℕ) + 1 = p := by omega
      simp [l, this]
    · simp [(hl c hc)]
  rw [jetDet, jetDetDeriv, h2]
  conv_lhs => rw [h1]
  rw [← Matrix.det_updateCol_smul, Matrix.updateCol_idem, ← Matrix.det_updateCol_add]
  congr 2
  ext a
  have h6 : p - 1 + 1 = p := by omega
  simp only [jetShift, h6, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The determinant of a matrix whose row `a₀` vanishes outside the column `l` depends only on the
entry of the column `l` in this row. -/
lemma det_row_single (B : Matrix (Fin p) (Fin p) ℂ) (a₀ l : Fin p) (v₁ v₂ : Fin p → ℂ)
    (hB : ∀ c, c ≠ l → B a₀ c = 0) (h : v₁ a₀ = v₂ a₀) :
    (B.updateCol l v₁).det = (B.updateCol l v₂).det := by
  have h1 : v₁ = v₂ + (v₁ - v₂) := by abel
  rw [h1, Matrix.det_updateCol_add, add_eq_left]
  apply Matrix.det_eq_zero_of_row_eq_zero a₀
  intro c
  rw [Matrix.updateCol_apply]
  split_ifs with hc
  · simp [h]
  · exact hB c hc

lemma exists_jetDetDeriv_of_row_eq_zero (hp : 0 < p) (K : Fin p → ℕ → ℂ) (a₀ : Fin p)
    (hK : ∀ c, c < p → K a₀ c = 0) (h' : jetDetDeriv K ≠ 0) :
    ∃ μ : ℂ, ∀ b, jetDet (jetShift b K) + b * jetDetDeriv (jetShift b K) =
      b * μ * jetDet (jetShift b K) := by
  set l : Fin p := ⟨p - 1, by omega⟩ with hl0
  have hl : ∀ c : Fin p, c ≠ l → (c : ℕ) + 1 < p := by
    intro c hc
    have : (c : ℕ) ≠ p - 1 := fun h => hc (Fin.ext h)
    have := c.isLt
    omega
  have h6 : p - 1 + 1 = p := by omega
  have hα : K a₀ p ≠ 0 := by
    intro h0
    apply h'
    apply Matrix.det_eq_zero_of_row_eq_zero a₀
    intro c
    rw [of_apply]
    split_ifs
    · exact h0
    · exact hK c c.isLt
  refine ⟨K a₀ (p + 1) / K a₀ p, fun b => ?_⟩
  set A : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun a c : Fin p => jetShift b K a c with hA
  have hrow : ∀ c, c ≠ l → A a₀ c = 0 := by
    intro c hc
    simp only [hA, of_apply, jetShift]
    rw [hK c c.isLt, hK _ (hl c hc)]; simp
  have hA1 : A = A.updateCol l (fun a => A a l) := by
    ext a c
    rw [Matrix.updateCol_apply]
    split_ifs with hc
    · rw [hc]
    · rfl
  have hl1 : A a₀ l = -b * K a₀ p := by
    simp only [hA, of_apply, jetShift, l, h6]
    rw [hK _ (by omega)]; ring
  rw [jetDet_shift_add b hp]
  change (A.updateCol l _).det = b * (K a₀ (p + 1) / K a₀ p) * A.det
  conv_rhs => rw [hA1]
  rw [← Matrix.det_updateCol_smul]
  apply det_row_single A a₀ l _ _ hrow
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hl1, hK _ (by omega)]
  field_simp
  ring

/-- The case `jetDet J = 0`, `jetDetDeriv J ≠ 0` of the module docstring, for `p > 0`. -/
public lemma exists_jetDetDeriv_of_jetDet_eq_zero (hp : 0 < p) (J : Fin p → ℕ → ℂ)
    (h0 : jetDet J = 0) (h' : jetDetDeriv J ≠ 0) :
    ∃ μ : ℂ, ∀ b, jetDet (jetShift b J) + b * jetDetDeriv (jetShift b J) =
      b * μ * jetDet (jetShift b J) := by
  obtain ⟨ℓ, hℓ, hℓF⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hℓ
  set P : Matrix (Fin p) (Fin p) ℂ := (1 : Matrix (Fin p) (Fin p) ℂ).updateRow a₀ ℓ with hP
  have hdet : P.det = ℓ a₀ := by
    rw [hP, ← Matrix.det_transpose, ← Matrix.updateCol_transpose, Matrix.transpose_one,
      ← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  have hdet0 : P.det ≠ 0 := by rw [hdet]; exact ha₀
  have hK : ∀ c, c < p → jetMul P J a₀ c = 0 := by
    intro c hc
    have := congrFun hℓF ⟨c, hc⟩
    simpa [Matrix.vecMul, dotProduct, jetMul, hP] using this
  obtain ⟨μ, hμ⟩ := exists_jetDetDeriv_of_row_eq_zero hp (jetMul P J) a₀ hK (by
    rw [jetDetDeriv_mul]; exact mul_ne_zero hdet0 h')
  refine ⟨μ, fun b => ?_⟩
  have := hμ b
  simp only [jetShift_mul, jetDet_mul, jetDetDeriv_mul] at this
  apply mul_left_cancel₀ hdet0
  linear_combination this

end SecantConjecture
